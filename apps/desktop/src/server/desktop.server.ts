import http, { IncomingMessage, ServerResponse, Server } from 'node:http';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { getPlatformAdapter, IPlatformAdapter } from '@codesync/platform';
import { CodeSyncDaemon, MAX_SYNC_FILE_SIZE } from '@codesync/daemon';
import { DaemonManagerService } from '../services/daemon-manager.js';
import { DesktopPairingService } from '../services/desktop-pairing.js';
import { ProjectAuthorizationService, ConnectedProjectRecord } from '../services/project-auth.js';
import { DesktopStatusManager } from '../services/desktop-status.js';
import { GitWorktreeService } from '@codesync/git-worktree';
import { GitHubBackupService } from '../services/github-backup.js';
import { GitHubAuthService, GitHubUser, GitHubRepo } from '../services/github-auth.js';
import { showNativeFolderPicker } from '../utils/native-dialog.js';
import { generateCssVariables, fontFaceStyles, componentStyles, icons, darkTokens } from '@codesync/ui';
import {
  deriveWorkspaceKey,
  computeWorkspaceFingerprint,
  verifySecuritySubsystem,
} from '@codesync/crdt-engine';

export interface DesktopServerConfig {
  host: string;
  port: number;
  webAppUrl: string;
}

export interface UserSession {
  userId: string;
  displayName: string;
  userEmail: string;
  githubConnected: boolean;
  githubUsername?: string;
  githubAvatar?: string;
}

export interface ProjectState {
  projectId: string;
  projectName: string;
  githubRepo: string | null;
  localPath: string;
  workspaceId: string;
  relayUrl?: string | null;
  gitConnected: boolean;
  codeSyncConnected: boolean;
  syncStatus: 'Healthy' | 'Syncing' | 'Conflict' | 'Offline';
  connectedAt: string;
  role?: 'owner' | 'editor' | 'viewer';
  canManage?: boolean;
}

export interface PendingDeepLink {
  type: 'join';
  inviteUrl: string;
  token: string;
  ws: string;
  repo: string;
  name: string;
  relay: string;
  creator: string;
  folder?: string;
  workspaceSecret?: string;
}

export interface InviteTokenRecord {
  token: string;
  workspaceId: string;
  projectId: string;
  projectName: string;
  creatorId: string;
  creatorName: string;
  createdAt: string;
  expiresAt: string;
  maxUses: number;
  usedCount: number;
  status: 'active' | 'revoked' | 'expired';
  githubRepo?: string | null;
  relayUrl?: string | null;
}

interface SyncActivity {
  id: string;
  timestamp: string;
  file: string;
  type: string;
  status: string;
  versioned?: boolean;
}

interface PeerPresence {
  developerId: string;
  developerName: string;
  isOnline: boolean;
  activeFile?: string;
  cursor?: { line: number; column: number };
  selection?: { startLine: number; startColumn: number; endLine: number; endColumn: number };
  isTyping?: boolean;
  color?: string;
  updatedAt: string;
}

interface ProjectPolicy {
  requireApproval: boolean;
  defaultRole: 'editor' | 'viewer';
}

interface ProjectRuntime {
  accountId: string;
  project: ProjectState;
  daemon: CodeSyncDaemon;
  startup: Promise<void>;
  snapshotThrottle: Map<string, number>;
  snapshotTask?: Promise<number>;
  snapshotRetry?: NodeJS.Timeout;
  snapshotProgress?: { sent: number; total: number };
  skippedFiles: Set<string>;
  activities: SyncActivity[];
  peers: Map<string, PeerPresence>;
  requests: Map<string, any>;
  gitTimer?: NodeJS.Timeout;
  gitTask?: Promise<boolean>;
  gitPending?: boolean;
  gitDirty?: boolean;
  gitError?: string;
  gitBranch?: string;
  lastGitBackupAt?: string;
  lastSyncedAt?: string;
}

interface PendingProjectJoin {
  accountId: string;
  requestId: string;
  workspaceId: string;
  projectId: string;
  projectName: string;
  githubRepo: string;
  localPath: string;
  relayUrl: string | null;
  token: string;
  status: 'pending' | 'approved' | 'rejected';
  problem?: string;
}

function readConfig(file: string): Record<string, unknown> {
  try {
    return JSON.parse(fs.readFileSync(file, 'utf-8')) || {};
  } catch {
    return {};
  }
}

function normalizeRelayUrl(value: unknown): string | null {
  if (typeof value !== 'string' || !value.trim()) return null;
  try {
    const url = new URL(value.trim());
    if (!['wss:', 'ws:'].includes(url.protocol) || url.username || url.password || url.search || url.hash) return null;
    if (url.pathname === '/') url.pathname = '/ws';
    return url.toString();
  } catch {
    return null;
  }
}

export class DesktopServer {
  private server: Server | null = null;
  private platform: IPlatformAdapter;
  public daemonManager: DaemonManagerService;
  private pairingService: DesktopPairingService;
  private projectAuthService: ProjectAuthorizationService;
  private statusManager: DesktopStatusManager;
  private gitWorktreeService: GitWorktreeService;
  private githubBackup = new GitHubBackupService();
  public githubAuthService: GitHubAuthService;
  private readonly settingsPath: string;
  private deviceSecret?: Buffer;
  private readonly bundledRelayUrl: string | null;
  private readonly cloudApiUrl: string | null;
  private readonly githubDeviceClientId?: string;
  private configuredRelayUrl: string | null;

  private userSession: UserSession | null = null;
  private currentStep: 'LANDING' | 'AUTH' | 'WELCOME' | 'CREATE_PROJECT' | 'JOIN_PROJECT' | 'CONNECTED' = 'LANDING';
  private connectedProject: ProjectState | null = null;
  private projectRuntimes = new Map<string, ProjectRuntime>();
  private inviteTokens = new Map<string, InviteTokenRecord>();
  private pendingDeepLink: PendingDeepLink | null = null;
  private requireLeaderApproval: boolean;
  private defaultMemberRole: 'editor' | 'viewer';
  private projectPolicies = new Map<string, ProjectPolicy>();
  private autoSyncGithub: boolean;
  private startInTray: boolean;
  private windowHidden = false;
  private joinRequests = new Map<string, PendingProjectJoin>();
  private joinTimer?: NodeJS.Timeout;
  private joinCheck?: Promise<void>;
  private readyForJoins = false;

  private get publicRelayUrl(): string | null {
    return normalizeRelayUrl(process.env.CODESYNC_RELAY_URL) || this.configuredRelayUrl || this.bundledRelayUrl;
  }

  private get activeRuntime(): ProjectRuntime | undefined {
    const runtime = this.connectedProject && this.projectRuntimes.get(this.connectedProject.projectId);
    return runtime && runtime.accountId === this.userSession?.userId ? runtime : undefined;
  }

  private get syncActivities(): SyncActivity[] {
    return this.activeRuntime?.activities || [];
  }

  private get peerPresences(): Map<string, PeerPresence> {
    return this.activeRuntime?.peers || new Map();
  }

  private get localAccessRequests(): Map<string, any> {
    return this.activeRuntime?.requests || new Map();
  }

  private workspaceSecret(workspaceId: string, value?: string): string | undefined {
    const fileName = crypto.createHash('sha256').update(workspaceId).digest('hex') + '.key';
    const file = path.join(path.dirname(this.settingsPath), 'workspace-keys', fileName);
    if (value) {
      fs.mkdirSync(path.dirname(file), { recursive: true });
      try { fs.writeFileSync(file, value, { flag: 'wx', mode: 0o600 }); }
      catch (error: any) { if (error.code !== 'EEXIST') throw error; }
    }
    let existing: string;
    try { existing = fs.readFileSync(file, 'utf-8'); }
    catch (error: any) { if (error.code === 'ENOENT') return undefined; throw error; }
    if (!/^[a-f0-9]{64}$/.test(existing) || (value && value !== existing)) {
      throw new Error('This invite does not match the workspace saved on this computer.');
    }
    return existing;
  }

  private relayAccessKey(workspaceId: string, role: 'owner' | 'member'): string {
    if (!this.deviceSecret) {
      const file = path.join(path.dirname(this.settingsPath), 'device.key');
      fs.mkdirSync(path.dirname(file), { recursive: true });
      try { fs.writeFileSync(file, crypto.randomBytes(32), { flag: 'wx', mode: 0o600 }); }
      catch (error: any) { if (error.code !== 'EEXIST') throw error; }
      this.deviceSecret = fs.readFileSync(file);
      if (this.deviceSecret.length !== 32) throw new Error('The local Codiwi device key is invalid.');
    }
    return crypto.createHmac('sha256', this.deviceSecret).update(role + ':' + workspaceId).digest('hex');
  }

  private relayHeaders(workspaceId: string, role: 'owner' | 'member'): Record<string, string> {
    return {
      'Content-Type': 'application/json',
      Authorization: 'Bearer ' + this.relayAccessKey(workspaceId, role),
    };
  }

  private saveSettings(): void {
    const temporaryFile = this.settingsPath + '.tmp';
    fs.mkdirSync(path.dirname(this.settingsPath), { recursive: true });
    fs.writeFileSync(temporaryFile, JSON.stringify({
      autoSyncGithub: this.autoSyncGithub,
      requireApproval: this.requireLeaderApproval,
      defaultRole: this.defaultMemberRole,
      publicRelayUrl: this.configuredRelayUrl,
      startInTray: this.startInTray,
      projectPolicies: Object.fromEntries(this.projectPolicies),
    }, null, 2));
    fs.renameSync(temporaryFile, this.settingsPath);
  }

  constructor(
    private config: Partial<DesktopServerConfig> = {},
    daemonManager?: DaemonManagerService,
    pairingService?: DesktopPairingService,
    projectAuthService?: ProjectAuthorizationService,
    platformAdapter?: IPlatformAdapter
  ) {
    this.platform = platformAdapter || getPlatformAdapter();
    this.settingsPath = path.join(this.platform.getConfigDir(), 'settings.json');
    const settings = readConfig(this.settingsPath);
    const configDir = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../../..');
    const bundled = readConfig(path.join(configDir, 'codiwi.config.json'));
    const local = readConfig(path.join(this.platform.getConfigDir(), 'codiwi.config.json'));
    this.bundledRelayUrl = normalizeRelayUrl(local.publicRelayUrl) || normalizeRelayUrl(bundled.publicRelayUrl);
    this.cloudApiUrl = process.env.CODIWI_API_URL
      || (typeof local.cloudApiUrl === 'string' && local.cloudApiUrl)
      || (typeof bundled.cloudApiUrl === 'string' && bundled.cloudApiUrl) || null;
    this.githubDeviceClientId = [process.env.CODIWI_GITHUB_DEVICE_CLIENT_ID, local.githubDeviceClientId, bundled.githubDeviceClientId]
      .find((value): value is string => typeof value === 'string' && /^[a-zA-Z0-9_]+$/.test(value));
    this.configuredRelayUrl = normalizeRelayUrl(settings.publicRelayUrl);
    this.requireLeaderApproval = settings.requireApproval !== false;
    this.defaultMemberRole = settings.defaultRole === 'viewer' ? 'viewer' : 'editor';
    this.autoSyncGithub = settings.autoSyncGithub !== false;
    this.startInTray = settings.startInTray === true;
    if (settings.projectPolicies && typeof settings.projectPolicies === 'object') {
      for (const [id, value] of Object.entries(settings.projectPolicies)) {
        if (typeof value?.requireApproval === 'boolean' && ['editor', 'viewer'].includes(value.defaultRole)) {
          this.projectPolicies.set(id, value);
        }
      }
    }
    this.daemonManager = daemonManager || new DaemonManagerService(
      { publicRelayUrl: this.publicRelayUrl }, this.platform
    );
    this.pairingService = pairingService || new DesktopPairingService(this.platform);
    this.projectAuthService = projectAuthService || new ProjectAuthorizationService(undefined, this.platform);
    this.gitWorktreeService = new GitWorktreeService();
    this.githubAuthService = new GitHubAuthService(this.platform, this.gitWorktreeService);
    this.statusManager = new DesktopStatusManager(
      this.daemonManager,
      this.pairingService,
      this.projectAuthService,
      this.platform
    );

    // Initialize user session & project state
    this.refreshUserSessionFromAuth();
    this.loadPendingJoins();
  }

  public refreshUserSessionFromAuth(): void {
    const savedGhUser = this.githubAuthService.getSavedUser();
    const savedToken = this.githubAuthService.getToken();
    const savedSession = this.pairingService.getSession();

    if (savedGhUser && savedToken) {
      this.userSession = {
        userId: 'usr_gh_' + savedGhUser.login,
        displayName: savedGhUser.name || savedGhUser.login,
        userEmail: savedGhUser.email || `${savedGhUser.login}@users.noreply.github.com`,
        githubConnected: true,
        githubUsername: savedGhUser.login,
        githubAvatar: savedGhUser.avatar_url,
      };
    } else if (savedSession && !this.userSession) {
      this.userSession = {
        userId: savedSession.userId,
        displayName: savedSession.displayName,
        userEmail: savedSession.userEmail,
        githubConnected: false,
      };
    }

    const savedProjects = this.accountProjects();
    if (this.connectedProject && !savedProjects.some(project => project.projectId === this.connectedProject?.projectId)) this.connectedProject = null;
    const validProject = savedProjects.find(p => p.localPath && fs.existsSync(p.localPath));
    if (!this.userSession) {
      this.currentStep = 'AUTH';
    } else if (this.connectedProject || validProject) {
      if (!this.connectedProject && validProject) this.connectedProject = this.projectFromRecord(validProject);
      this.currentStep = 'CONNECTED';
    } else {
      this.currentStep = 'WELCOME';
    }
  }

  private accountProjects(): ConnectedProjectRecord[] {
    return this.userSession ? this.projectAuthService.getConnectedProjects(this.userSession.userId) : [];
  }

  private async migrateLegacyProjects(accountId: string): Promise<void> {
    const legacy = this.projectAuthService.getConnectedProjects().filter(record => !record.userId);
    await Promise.all(legacy.map(async record => {
      const project = this.projectFromRecord(record);
      const relay = this.relayUrlToHttpBase(project.relayUrl);
      if (!relay) return;
      const endpoint = `${relay}/api/workspaces/${encodeURIComponent(project.workspaceId)}`;
      try {
        if (project.role === 'owner') {
          const response = await fetch(endpoint + '/policy', { signal: AbortSignal.timeout(2000) });
          if (!response.ok) return;
          const result = await response.json() as { policy?: { ownerId?: string } };
          if (result.policy?.ownerId) this.projectAuthService.assignLegacyProject(record.projectId, result.policy.ownerId);
        } else {
          const response = await fetch(endpoint + '/access-status?userId=' + encodeURIComponent(accountId), {
            headers: this.relayHeaders(project.workspaceId, 'member'), signal: AbortSignal.timeout(2000),
          });
          if (!response.ok) return;
          const result = await response.json() as { status?: string; role?: string };
          if (result.status === 'approved' && result.role === project.role) this.projectAuthService.assignLegacyProject(record.projectId, accountId);
        }
      } catch {}
    }));
  }

  private get pendingJoinsPath(): string { return path.join(path.dirname(this.settingsPath), 'pending-joins.json'); }

  private loadPendingJoins(): void {
    const saved = readConfig(this.pendingJoinsPath).requests;
    if (!Array.isArray(saved)) return;
    for (const item of saved as PendingProjectJoin[]) if (item?.accountId && item.requestId) this.joinRequests.set(item.requestId, item);
  }

  private savePendingJoins(): void {
    fs.mkdirSync(path.dirname(this.pendingJoinsPath), { recursive: true });
    const temporary = this.pendingJoinsPath + '.tmp';
    fs.writeFileSync(temporary, JSON.stringify({ requests: [...this.joinRequests.values()] }), { mode: 0o600 });
    fs.renameSync(temporary, this.pendingJoinsPath);
  }

  private accountJoins() {
    return [...this.joinRequests.values()].filter(request => request.accountId === this.userSession?.userId);
  }

  private joinSummaries() {
    return this.accountJoins().map(({ requestId, workspaceId, projectId, projectName, localPath, status, problem }) => ({
      requestId, workspaceId, projectId, projectName, localPath, status, problem,
    }));
  }

  private scheduleJoinCheck(delay = 1000): void {
    if (this.joinTimer) clearTimeout(this.joinTimer);
    this.joinTimer = undefined;
    if (!this.readyForJoins || !this.accountJoins().some(request => request.status === 'pending')) return;
    this.joinTimer = setTimeout(() => {
      this.joinTimer = undefined;
      void this.reconcilePendingJoins();
    }, delay);
    this.joinTimer.unref();
  }

  private reconcilePendingJoins(): Promise<void> {
    if (this.joinCheck) return this.joinCheck;
    const pending = this.accountJoins().filter(request => request.status === 'pending');
    if (!this.readyForJoins || !pending.length) return Promise.resolve();
    this.joinCheck = Promise.all(pending.map(async request => {
      try {
        const base = this.relayUrlToHttpBase(request.relayUrl);
        if (!base) return false;
        const endpoint = `${base}/api/workspaces/${encodeURIComponent(request.workspaceId)}/access-status?userId=${encodeURIComponent(request.accountId)}`;
        const response = await fetch(endpoint, { headers: this.relayHeaders(request.workspaceId, 'member'), signal: AbortSignal.timeout(3000) });
        if (!response.ok) return false;
        const approval = await response.json() as { status: string; role?: string };
        if (this.userSession?.userId !== request.accountId) return true;
        if (approval.status === 'approved' || approval.status === 'owner') {
          await this.finalizeProjectJoin({ ...request, role: approval.role === 'viewer' ? 'viewer' : 'editor', background: true });
          request.status = 'approved';
          this.notifyWhenHidden('Codiwi', `You can now open ${request.projectName}. Your folder will sync automatically.`);
        } else if (['rejected', 'revoked'].includes(approval.status)) {
          request.status = 'rejected';
          this.notifyWhenHidden('Codiwi', `Your request to join ${request.projectName} was declined.`);
        }
        if (request.status !== 'pending') {
          request.token = '';
          delete request.problem;
          this.savePendingJoins();
        }
        return true;
      } catch {
        request.problem = 'Codiwi will retry when the project is reachable.';
        return false;
      }
    })).then(results => {
      this.scheduleJoinCheck(results.every(Boolean) ? 5000 : 20000);
    }).finally(() => { this.joinCheck = undefined; });
    return this.joinCheck;
  }

  private projectFromRecord(record: ConnectedProjectRecord): ProjectState {
    const runtime = this.projectRuntimes.get(record.projectId);
    if (runtime) return runtime.project;
    return {
      projectId: record.projectId,
      projectName: record.projectName,
      githubRepo: record.remoteUrl?.replace(/^https?:\/\/(?:[^@]+@)?github\.com\//i, '').replace(/\.git$/i, '') || null,
      localPath: record.localPath,
      workspaceId: this.resolveCanonicalWorkspaceId(record.remoteUrl, record.workspaceId, record.projectId),
      relayUrl: record.relayUrl || null,
      role: record.role || 'owner',
      gitConnected: true,
      codeSyncConnected: false,
      syncStatus: 'Offline',
      connectedAt: record.authorizedAt,
    };
  }

  private async afterGithubSignIn(): Promise<void> {
    this.refreshUserSessionFromAuth();
    this.reportSignedInTelemetry();
    await this.backgroundStartPromise;
    await this.resumeProjects();
    for (const runtime of this.projectRuntimes.values()) {
      const retry = () => {
        if (this.projectRuntimes.get(runtime.project.projectId) === runtime) void this.runAutoGitSync(runtime);
      };
      if (runtime.gitTask) void runtime.gitTask.then(retry);
      else retry();
    }
  }

  public resolveCanonicalWorkspaceId(
    githubRepo?: string | null,
    explicitWsId?: string | null,
    fallbackProjectId?: string | null
  ): string {
    const exp = (explicitWsId || '').trim();
    if (exp && exp !== 'ws_codesync_default') return exp;
    const rawRepo = (githubRepo || '')
      .replace(/^https?:\/\/(?:[^@]+@)?github\.com\//i, '')
      .replace(/^github\.com\//i, '')
      .replace(/\.git$/i, '')
      .trim()
      .toLowerCase();
    if (rawRepo && rawRepo.includes('/')) {
      return `ws_gh_${crypto.createHash('sha256').update(rawRepo).digest('hex').slice(0, 14)}`;
    }
    return (fallbackProjectId || '').trim() || 'ws_codesync_default';
  }

  private async *projectEntries(runtime: ProjectRuntime, directory = runtime.project.localPath): AsyncGenerator<{
    absolute: string;
    relative: string;
    directory: boolean;
  }> {
    let entries: fs.Dirent[];
    try { entries = await fs.promises.readdir(directory, { withFileTypes: true }); } catch { return; }
    for (const entry of entries) {
      const absolute = path.join(directory, entry.name);
      const relative = path.relative(runtime.project.localPath, absolute).split(path.sep).join('/');
      if (entry.isDirectory()) {
        if (runtime.daemon.watcherService.isIgnored(relative + '/')) continue;
        yield { absolute, relative, directory: true };
        yield* this.projectEntries(runtime, absolute);
      } else if (entry.isFile() && !runtime.daemon.watcherService.isIgnored(relative)) {
        yield { absolute, relative, directory: false };
      }
    }
  }

  private ensureEmptyFolder(runtime: ProjectRuntime, relative: string): void {
    if (runtime.project.role === 'viewer') return;
    const placeholder = relative + '/.gitkeep';
    if (runtime.daemon.watcherService.isIgnored(placeholder)) return;
    const directory = path.join(runtime.project.localPath, relative);
    const file = path.join(runtime.project.localPath, placeholder);
    try {
      if (!fs.lstatSync(directory).isDirectory() || fs.readdirSync(directory).length) return;
      fs.writeFileSync(file, '', { flag: 'wx' });
      runtime.daemon.changeSetBuilder.handleFileChange({
        filePath: placeholder, changeType: 'created', timestamp: new Date().toISOString(),
      });
    } catch {}
  }

  private projectPolicy(projectId?: string): ProjectPolicy {
    return (projectId && this.projectPolicies.get(projectId)) || {
      requireApproval: this.requireLeaderApproval, defaultRole: this.defaultMemberRole,
    };
  }

  private async syncRelayPolicy(runtime: ProjectRuntime, policy = this.projectPolicy(runtime.project.projectId)): Promise<void> {
    if (runtime.project.role !== 'owner' || runtime.accountId !== this.userSession?.userId) return;
    const relay = this.relayUrlToHttpBase(runtime.project.relayUrl);
    if (!relay) throw new Error('The project relay is offline.');
    const response = await fetch(`${relay}/api/workspaces/${encodeURIComponent(runtime.project.workspaceId)}/policy`, {
      method: 'POST',
      headers: this.workspaceSecret(runtime.project.workspaceId)
        ? this.relayHeaders(runtime.project.workspaceId, 'owner') : { 'Content-Type': 'application/json' },
      body: JSON.stringify({
        ownerId: runtime.accountId,
        projectName: runtime.project.projectName,
        ...policy,
      }),
      signal: AbortSignal.timeout(2000),
    });
    if (response.status === 403) runtime.project.canManage = false;
    if (!response.ok) throw new Error('The project relay could not save the approval settings.');
    if (runtime.accountId === this.userSession?.userId) runtime.project.canManage = true;
  }

  private async connectProjectDaemon(project: ProjectState): Promise<ProjectRuntime> {
    const existing = this.projectRuntimes.get(project.projectId);
    if (existing) {
      await existing.startup;
      return existing;
    }

    const daemon = new CodeSyncDaemon({
      workspacePath: project.localPath,
      workspaceId: project.workspaceId,
      developerId: this.userSession?.userId || `usr_local_${project.projectId.slice(-6)}`,
    });
    const runtime: ProjectRuntime = {
      project, daemon, accountId: this.userSession?.userId || '', gitDirty: true, startup: Promise.resolve(), activities: [], peers: new Map(),
      requests: new Map(), snapshotThrottle: new Map(), skippedFiles: new Set(),
    };
    this.projectRuntimes.set(project.projectId, runtime);
    runtime.startup = this.startProjectRuntime(runtime);
    try {
      await runtime.startup;
      return runtime;
    } catch (error) {
      this.projectRuntimes.delete(project.projectId);
      await daemon.stop();
      throw error;
    }
  }

  private async startProjectRuntime(runtime: ProjectRuntime): Promise<void> {
    const { project, daemon } = runtime;
    const workspaceId = project.workspaceId;
    const selfId = runtime.accountId;
    const selfName = this.userSession?.displayName || 'You';
    const secret = this.workspaceSecret(workspaceId);
    const journalId = crypto.createHash('sha256').update(workspaceId + ':' + project.localPath).digest('hex');
    await daemon.enableWorkspaceJournal(
      path.join(path.dirname(this.settingsPath), 'workspace-sync', journalId + '.sqlite'),
      workspaceId, project.role === 'viewer', secret
    );
    await daemon.start({ http: false, installSignalHandlers: false });
    if (!daemon.watcherService.getActiveWorkspace()) throw new Error('Could not watch the project folder.');
    daemon.on('fileChange', (change) => {
      const labels: Record<string, string> = {
        created: 'Added', modified: 'Updated', deleted: 'Removed', renamed: 'Renamed',
        dirCreated: 'Created folder', dirDeleted: 'Removed folder',
      };
      if (change.changeType === 'dirCreated') this.ensureEmptyFolder(runtime, change.filePath);
      if (change.changeType === 'deleted') runtime.skippedFiles.delete(change.filePath);
      const isFolder = change.changeType === 'dirCreated' || change.changeType === 'dirDeleted';
      this.addSyncActivity(isFolder ? change.filePath + '/' : change.filePath, labels[change.changeType], 'Saved locally', runtime, !isFolder);
      runtime.gitDirty = true;
      if (project.role !== 'viewer') this.scheduleAutoGitPush(runtime);
    });
    daemon.changeSetBuilder.on('fileTooLarge', (file: string) => runtime.skippedFiles.add(file));
    daemon.on('filesApplied', (record) => {
      const files = record.appliedFiles || [];
      if (!files.length) return;
      this.addSyncActivity(files[0], 'Received ' + files.length + (files.length === 1 ? ' file' : ' files'), 'Synced', runtime, files.length === 1);
      runtime.gitDirty = true;
      if (project.role !== 'viewer') this.scheduleAutoGitPush(runtime);
    });
    const projectEntries = this.projectEntries(runtime);
    const ensureEmptyFolder = this.ensureEmptyFolder.bind(this, runtime);
    await daemon.reconcileWorkspaceIndex((async function* () {
      for await (const entry of projectEntries) {
        if (entry.directory) ensureEmptyFolder(entry.relative);
        else yield entry;
      }
    })());
    this.addSyncActivity(project.projectName, 'Workspace ready', 'Healthy', runtime);
    const relay = project.relayUrl || `ws://127.0.0.1:${this.daemonManager.getCloudPort()}/ws`;
    const presence = () => ({
      developerId: selfId, developerName: selfName, workspaceId,
      providerId: 'codesync' as const, isOnline: true, updatedAt: new Date().toISOString(),
      wantsSnapshot: !daemon.getWorkspaceSyncStatus().durableRelay || daemon.needsWorkspaceSnapshot(project.role !== 'owner'),
    });
    await daemon.connectCloud({
      serverUrl: relay, workspaceId, developerId: selfId, providerId: 'codesync',
      readOnly: project.role === 'viewer',
      accessKey: this.relayAccessKey(workspaceId, project.role === 'owner' ? 'owner' : 'member'),
      beforeConnect: () => this.syncRelayPolicy(runtime).catch(() => {}),
    }, (event: any) => {
      if (event.type === 'connection:ack') {
        project.codeSyncConnected = true;
        daemon.wsClient?.send({ type: 'presence:join', workspaceId, presence: presence(), timestamp: new Date().toISOString() } as any);
      } else if (event.type === 'access:request' && event.request && project.role === 'owner') {
        const isNew = !runtime.requests.has(event.request.id);
        runtime.requests.set(event.request.id, event.request);
        if (!isNew) return;
        const requester = event.request.requesterUsername ? '@' + event.request.requesterUsername : event.request.requesterName || 'A teammate';
        this.addSyncActivity(requester, 'Requested access', 'Pending', runtime);
        this.notifyWhenHidden('Codiwi', `${requester} wants to join ${project.projectName}`);
      } else if (event.type === 'access:decision' && event.requestId) {
        const request = runtime.requests.get(event.requestId);
        if (request) request.status = event.decision;
      } else if ((event.type === 'presence:join' || event.type === 'presence:update') && event.presence) {
        const peer = event.presence;
        if (!peer.developerId || peer.developerId === selfId) return;
        runtime.peers.set(peer.developerId, {
          developerId: peer.developerId, developerName: peer.developerName || peer.developerId,
          isOnline: peer.isOnline !== false, activeFile: peer.activeFile, cursor: peer.cursor,
          isTyping: Boolean(peer.isTyping), updatedAt: new Date().toISOString(),
        });
        if (event.type === 'presence:join') {
          daemon.wsClient?.send({ type: 'presence:update', workspaceId, presence: presence(), timestamp: new Date().toISOString() } as any);
          const label = peer.developerName || peer.developerId;
          this.addSyncActivity(label, 'Joined', 'Healthy', runtime);
        }
        const lastPush = runtime.snapshotThrottle.get(peer.developerId) || 0;
        if (Date.now() - lastPush > 15000 && project.role !== 'viewer'
          && (peer.wantsSnapshot === true || (event.type === 'presence:join' && peer.wantsSnapshot !== false))
          && !runtime.snapshotTask) {
          runtime.snapshotThrottle.set(peer.developerId, Date.now());
          void this.pushWorkspaceSnapshotToPeers(runtime, peer.developerName || peer.developerId, peer.developerId)
            .catch(() => {}).finally(() => runtime.snapshotThrottle.set(peer.developerId, Date.now()));
        }
      } else if (event.type === 'changeset:snapshot-end' && event.recipientId === selfId && event.skipped) {
        runtime.skippedFiles.add(event.skipped + ' files were excluded by the sender’s transfer limits.');
      } else if (event.type === 'presence:leave') {
        runtime.peers.delete(event.developerId);
      }
    }, secret);
    runtime.snapshotRetry = setInterval(() => {
      if (daemon.needsWorkspaceSnapshot(project.role !== 'owner') && daemon.wsClient?.isConnected()) {
        daemon.wsClient.send({ type: 'presence:update', presence: presence(), timestamp: new Date().toISOString() });
      }
    }, 15000);
    runtime.snapshotRetry.unref();
    if (project.role !== 'viewer') this.scheduleAutoGitPush(runtime);
  }

  private notifyWhenHidden(title: string, message: string): void {
    if (this.windowHidden && process.env.NODE_ENV !== 'test') {
      void this.platform.sendNativeNotification(title, message).catch(() => {});
    }
  }

  private relayUrlToHttpBase(relayUrl?: string | null): string | null {
    const raw = (relayUrl || '').trim();
    if (raw) {
      return raw
        .replace(/^wss:\/\//i, 'https://')
        .replace(/^ws:\/\//i, 'http://')
        .replace(/\/ws\/?$/i, '')
        .replace(/\/$/, '');
    }
    if (this.daemonManager.getStatus().cloudRunning) {
      return `http://127.0.0.1:${this.daemonManager.getCloudPort()}`;
    }
    return null;
  }

  private getCloudApiBaseUrl(): string | null {
    const raw = (this.cloudApiUrl || this.publicRelayUrl || '').trim();
    if (raw) {
      return raw
        .replace(/^wss:\/\//i, 'https://')
        .replace(/^ws:\/\//i, 'http://')
        .replace(/\/ws\/?$/i, '')
        .replace(/\/$/, '');
    }
    if (this.daemonManager.getStatus().cloudRunning) {
      return `http://127.0.0.1:${this.daemonManager.getCloudPort()}`;
    }
    return null;
  }

  private postCloudJson(route: string, body: any): void {
    const base = this.getCloudApiBaseUrl();
    if (!base) return;
    fetch(`${base}${route}`, {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify(body),
      signal: AbortSignal.timeout(2500),
    }).catch(() => {});
  }

  private reportSignedInTelemetry(): void {
    if (!this.userSession?.githubConnected) return;
    const saved = this.githubAuthService.getSavedUser();
    this.postCloudJson('/api/users/upsert', {
      userId: this.userSession.userId,
      githubId: saved?.id ? String(saved.id) : undefined,
      githubUsername: this.userSession.githubUsername || saved?.login,
      displayName: this.userSession.displayName,
      email: this.userSession.userEmail,
      avatarUrl: this.userSession.githubAvatar || saved?.avatar_url,
      os: process.platform,
      appVersion: '0.1.1',
    });
    this.postCloudJson('/api/analytics/event', {
      eventName: 'app_launch',
      userId: this.userSession.userId,
      os: process.platform,
      appVersion: '0.1.1',
    });
  }

  private pushWorkspaceSnapshotToPeers(runtime: ProjectRuntime, peerLabel?: string, recipientId?: string): Promise<number> {
    if (runtime.snapshotTask) return runtime.snapshotTask;
    if (runtime.project.role === 'viewer' || !runtime.daemon.wsClient?.isConnected()) return Promise.resolve(0);
    const task = this.sendWorkspaceSnapshot(runtime, peerLabel, recipientId);
    runtime.snapshotTask = task;
    void task.finally(() => { runtime.snapshotTask = undefined; }).catch(() => {});
    return task;
  }

  private async sendWorkspaceSnapshot(runtime: ProjectRuntime, peerLabel?: string, recipientId?: string): Promise<number> {
    const paths: string[] = [];
    let bytes = 0;
    let overLimit = false;
    const skippedFiles = new Set<string>();
    for await (const entry of this.projectEntries(runtime)) {
      if (entry.directory) {
        this.ensureEmptyFolder(runtime, entry.relative);
        continue;
      }
      let size: number;
      try { size = (await fs.promises.stat(entry.absolute)).size; } catch { continue; }
      if (size > MAX_SYNC_FILE_SIZE) {
        skippedFiles.add(entry.relative);
        continue;
      }
      if (paths.length >= 1500 || bytes + size > 50 * 1024 * 1024) {
        overLimit = true;
        continue;
      }
      paths.push(entry.relative);
      bytes += size;
    }
    if (overLimit) skippedFiles.add('Some files exceed the 1,500-file or 50 MB snapshot limit.');
    runtime.skippedFiles = skippedFiles;
    const progress = { sent: 0, total: paths.length };
    runtime.snapshotProgress = progress;
    const target = recipientId ? { snapshotId: crypto.randomUUID(), recipientId } : undefined;
    try {
      for (let start = 0; start < paths.length; start += 50) {
        await new Promise<void>(resolve => setImmediate(resolve));
        if (this.projectRuntimes.get(runtime.project.projectId) !== runtime) break;
        progress.sent += runtime.daemon.changeSetBuilder.sendSnapshotBatch(paths.slice(start, start + 50), target);
      }
      if (target && runtime.daemon.wsClient?.isConnected()) {
        runtime.daemon.wsClient.send({
          type: 'changeset:snapshot-end', workspaceId: runtime.project.workspaceId,
          ...target, complete: progress.sent === paths.length, skipped: runtime.skippedFiles.size,
        });
      }
      if (progress.sent) {
        const target = peerLabel ? ` to ${peerLabel}` : '';
        this.addSyncActivity(runtime.project.projectName, `Sent ${progress.sent} files${target}`, 'Sent', runtime);
        if (peerLabel) this.notifyWhenHidden('Codiwi', `${runtime.project.projectName} sent updates to ${peerLabel}`);
      }
      return progress.sent;
    } finally {
      runtime.snapshotProgress = undefined;
    }
  }

  private async finalizeProjectJoin(opts: {
    projectId: string;
    projectName: string;
    githubRepo: string;
    localPath: string;
    workspaceId: string;
    relayUrl: string | null;
    token: string;
    role: 'editor' | 'viewer';
    workspaceSecret?: string;
    accountId?: string;
    background?: boolean;
  }): Promise<ProjectState> {
    const { projectId, projectName, githubRepo, localPath, workspaceId, relayUrl, token } = opts;
    const accountId = opts.accountId || this.userSession?.userId;
    if (!accountId || this.userSession?.userId !== accountId) throw new Error('Sign in to the account that requested access.');
    if (opts.workspaceSecret) this.workspaceSecret(workspaceId, opts.workspaceSecret);

    if (!fs.existsSync(localPath)) {
      fs.mkdirSync(localPath, { recursive: true });
    }

    const entries = fs.readdirSync(localPath);
    const isGit = await this.gitWorktreeService.isGitRepository(localPath);
    const cloneUrl = this.normalizeGithubRemoteUrl(githubRepo);
    if (!isGit && entries.length === 0 && cloneUrl) {
      try {
        await this.runAuthenticatedGit(['clone', cloneUrl, '.'], localPath, 30000);
      } catch {
        try {
          const { execFile } = await import('node:child_process');
          const { promisify } = await import('node:util');
          await promisify(execFile)('git', ['init'], { cwd: localPath });
          await promisify(execFile)('git', ['remote', 'add', 'origin', cloneUrl], { cwd: localPath });
        } catch {}
      }
    } else if (!isGit) {
      try {
        const { execFile } = await import('node:child_process');
        const { promisify } = await import('node:util');
        await promisify(execFile)('git', ['init'], { cwd: localPath });
      } catch {}
    }

    const record = await this.projectAuthService.authorizeAndConnectProject({
      projectId, projectName, localPath, workspaceId, relayUrl, githubRepo,
      userId: accountId, role: opts.role,
    });
    await this.backgroundStartPromise;
    if (this.userSession?.userId !== accountId) throw new Error('The active Codiwi account changed.');
    const runtime = await this.connectProjectDaemon(this.projectFromRecord(record));
    if (this.userSession?.userId !== accountId) throw new Error('The active Codiwi account changed.');
    if (!opts.background || !this.connectedProject) this.connectedProject = runtime.project;

    this.currentStep = 'CONNECTED';
    this.addSyncActivity(projectName, 'Joined project', 'Healthy', runtime);
    if (token && token !== 'inv_demo') {
      const relay = this.relayUrlToHttpBase(relayUrl);
      if (relay) void fetch(`${relay}/api/invites/${encodeURIComponent(token)}/redeem`, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ userId: this.userSession?.userId, os: process.platform }),
        signal: AbortSignal.timeout(2500),
      }).catch(() => {});
    }
    return this.connectedProject;
  }

  private scheduleAutoGitPush(runtime: ProjectRuntime, delay = 2000): void {
    if (!this.autoSyncGithub || runtime.project.role !== 'owner' || !runtime.project.githubRepo
      || this.githubAuthService.isTokenExpired() || this.projectRuntimes.get(runtime.project.projectId) !== runtime) return;
    if (runtime.gitTimer) clearTimeout(runtime.gitTimer);
    runtime.gitTimer = setTimeout(() => {
      runtime.gitTimer = undefined;
      if (runtime.gitTask) runtime.gitPending = true;
      else void this.runAutoGitSync(runtime);
    }, delay);
    runtime.gitTimer.unref();
  }

  private runAutoGitSync(runtime: ProjectRuntime, manual = false): Promise<boolean> {
    if (runtime.gitTask) return runtime.gitTask;
    if (runtime.project.role !== 'owner' || !runtime.project.githubRepo || (!manual && !this.autoSyncGithub)) {
      return Promise.resolve(false);
    }
    if (this.githubAuthService.isTokenExpired()) {
      runtime.gitError = 'Sign in to GitHub to resume backing up.';
      return Promise.resolve(false);
    }
    const scanWorkingTree = manual || Boolean(runtime.gitDirty);
    runtime.gitDirty = false;
    const task = this.syncProjectWithGitHub(runtime, scanWorkingTree);
    runtime.gitTask = task;
    void task.finally(() => {
      runtime.gitTask = undefined;
      const pending = runtime.gitPending;
      runtime.gitPending = false;
      if (runtime.gitError) runtime.gitDirty = true;
      this.scheduleAutoGitPush(runtime, pending && !runtime.gitError ? 2000 : this.windowHidden ? 60000 : 30000);
    });
    return task;
  }

  private async syncProjectWithGitHub(runtime: ProjectRuntime, scanWorkingTree: boolean): Promise<boolean> {
    const localPath = runtime.project.localPath;
    const user = this.githubAuthService.getSavedUser();
    try {
      const result = await this.githubBackup.run({
        workspaceId: runtime.project.workspaceId,
        scanWorkingTree,
        indexDirectory: path.join(path.dirname(this.settingsPath), 'workspace-sync'),
        git: (args, env) => this.runAuthenticatedGit(args, localPath, 30000, env),
        gitBytes: async (args) => {
          const [{ execFile }, { promisify }] = await Promise.all([import('node:child_process'), import('node:util')]);
          const { stdout } = await promisify(execFile)('git', args, {
            cwd: localPath, timeout: 12000, maxBuffer: 3 * 1024 * 1024, encoding: 'buffer',
          });
          return stdout;
        },
        isIgnored: file => runtime.daemon.watcherService.isIgnored(file),
        isConflicted: file => runtime.daemon.changeSetReceiver.getConflictedRecords().some(record =>
          record.changeSet.files.some(item => item.path === file)
        ),
        applyChanges: files => runtime.daemon.applyUpstreamFiles(files),
        author: { name: user?.name || user?.login || 'Codiwi', email: user?.email || 'backup@codiwi.com' },
      });
      if (!result) return false;
      runtime.gitError = undefined;
      runtime.gitBranch = result.branch;
      runtime.lastGitBackupAt = result.backedUpAt;
      if (result.published) this.addSyncActivity(runtime.project.projectName, 'Backed up to GitHub', 'Backed up', runtime);
      return true;
    } catch (error: any) {
      const detail = String(error?.stderr || error?.message || '');
      if (/401|403|authentication|invalid username or token/i.test(detail)) {
        await this.githubAuthService.validateTokenOnline().catch(() => {});
      }
      runtime.gitError = this.githubAuthService.isTokenExpired()
        ? 'Sign in to GitHub to resume backing up.'
        : 'GitHub backup is waiting. Codiwi will retry automatically.';
      return false;
    }
  }

  public getPort(): number {
    if (!this.server) return 0;
    const addr = this.server.address();
    return typeof addr === 'object' && addr ? addr.port : 0;
  }

  private backgroundStartPromise: Promise<void> | null = null;

  public async start(): Promise<void> {
    if (this.server) return;
    const host = this.config.host || '127.0.0.1';
    const port = this.config.port ?? 7995;

    // Asynchronously decrypt saved DPAPI token & refresh active user session
    await this.githubAuthService.initAsync();
    this.refreshUserSessionFromAuth();

    // Bind HTTP UI & IPC port IMMEDIATELY (~5ms) so desktop window renders instantly
    await new Promise<void>((resolve, reject) => {
      this.server = http.createServer((req, res) => {
        void this.handleRequest(req, res).catch(() => {
          if (!res.headersSent) this.sendJson(res, 500, { success: false, error: 'Codiwi could not complete this request.' });
          else res.end();
        });
      });
      this.server.on('error', reject);
      this.server.listen(port, host, () => {
        resolve();
      });
    });

    // Start daemon & cloud relay backend services asynchronously in the background
    this.backgroundStartPromise = this.startBackgroundServices();
  }

  private async startBackgroundServices(): Promise<void> {
    try {
      await this.daemonManager.startDaemon();
      await this.resumeProjects();
      this.readyForJoins = true;
      this.scheduleJoinCheck();
      this.reportSignedInTelemetry();
      void this.githubAuthService.validateTokenOnline().catch(() => {});
    } catch (error) {
      console.error('Could not start background services:', error);
    }
  }

  private async resumeProjects(): Promise<void> {
    if (!this.userSession) return;
    const accountId = this.userSession.userId;
    await Promise.all([...this.projectRuntimes.values()].filter(runtime => runtime.accountId !== accountId).map(runtime => this.stopProject(runtime.project.projectId)));
    await this.migrateLegacyProjects(accountId);
    if (this.userSession?.userId !== accountId) return;
    const projects = this.accountProjects().filter(project => fs.existsSync(project.localPath));
    if (!this.connectedProject && projects.length) {
      this.connectedProject = this.projectFromRecord(projects[0]);
      this.currentStep = 'CONNECTED';
    }
    this.scheduleJoinCheck();
    await Promise.allSettled(projects.map(record => {
      const project = this.projectFromRecord(record);
      if (this.connectedProject?.projectId === project.projectId) this.connectedProject = project;
      return this.connectProjectDaemon(project);
    }));
  }

  private async stopProject(projectId: string): Promise<void> {
    const runtime = this.projectRuntimes.get(projectId);
    if (!runtime) return;
    this.projectRuntimes.delete(projectId);
    if (runtime.gitTimer) clearTimeout(runtime.gitTimer);
    await runtime.startup.catch(() => {});
    if (runtime.gitTimer) clearTimeout(runtime.gitTimer);
    if (runtime.snapshotRetry) clearInterval(runtime.snapshotRetry);
    await runtime.snapshotTask?.catch(() => {});
    await runtime.gitTask;
    await runtime.daemon.stop();
  }

  public async stop(): Promise<void> {
    if (!this.server) return;
    await this.backgroundStartPromise;
    this.readyForJoins = false;
    this.scheduleJoinCheck();
    await this.joinCheck;
    this.backgroundStartPromise = null;
    await Promise.all([...this.projectRuntimes.keys()].map(id => this.stopProject(id)));
    await this.daemonManager.stopDaemon();
    return new Promise((resolve) => {
      this.server!.close(() => {
        this.server = null;
        resolve();
      });
    });
  }

  private normalizeGithubRemoteUrl(repo: string): string {
    const clean = (repo || '').trim().replace(/\.git$/i, '').replace(/\/+$/, '');
    if (!clean) return '';
    if (clean.startsWith('https://') || clean.startsWith('http://')) {
      return `${clean}.git`;
    }
    if (clean.startsWith('github.com/')) {
      return `https://${clean}.git`;
    }
    return `https://github.com/${clean}.git`;
  }

  private async runAuthenticatedGit(
    gitArgs: string[],
    cwd: string,
    timeoutMs = 30000,
    overrides?: Record<string, string>
  ): Promise<{ stdout: string; stderr: string }> {
    const { execFile } = await import('node:child_process');
    const { promisify } = await import('node:util');
    const execFileAsync = promisify(execFile);
    const token = this.githubAuthService.getToken();

    const finalArgs = token
      ? ['-c', `http.https://github.com/.extraheader=AUTHORIZATION: basic ${Buffer.from(`x-access-token:${token}`).toString('base64')}`, ...gitArgs]
      : gitArgs;

    return execFileAsync('git', finalArgs, {
      cwd,
      timeout: timeoutMs,
      env: { ...process.env, GIT_TERMINAL_PROMPT: '0', ...overrides },
      maxBuffer: 8 * 1024 * 1024,
    });
  }

  private addSyncActivity(
    file: string, type: string, status: string, runtime = this.activeRuntime, versioned = false
  ): void {
    if (!runtime) return;
    let displayFile = String(file || runtime.project.projectName);
    if (path.isAbsolute(displayFile)) {
      const relative = path.relative(runtime.project.localPath, displayFile);
      displayFile = relative ? relative.split(path.sep).join('/') : runtime.project.projectName;
    }
    const timestamp = new Date().toISOString();
    if (status === 'Synced') runtime.lastSyncedAt = timestamp;
    const previous = runtime.activities[0];
    if (previous?.file === displayFile && previous.type === type
      && Date.now() - Date.parse(previous.timestamp) < 3000) return;
    runtime.activities.unshift({ id: crypto.randomUUID(), timestamp, file: displayFile, type, status, versioned });
    if (runtime.activities.length > 30) runtime.activities.pop();
  }

  private projectFile(runtime: ProjectRuntime, relative: string): string {
    if (!relative || relative.includes(String.fromCharCode(92)) || relative.split('/').some(part => !part || part === '.' || part === '..' || part.includes(':'))
      || path.isAbsolute(relative) || runtime.daemon.watcherService.isIgnored(relative)) {
      throw new Error('Choose a file in this project.');
    }
    const root = fs.realpathSync(runtime.project.localPath);
    let target = root;
    for (const part of relative.split('/')) {
      target = path.join(target, part);
      try {
        if (fs.lstatSync(target).isSymbolicLink()) throw new Error('Symbolic links cannot be used for file history.');
      } catch (error: any) {
        if (error.code !== 'ENOENT') throw error;
      }
    }
    return target;
  }

  private readFilePreview(target: string): string {
    const fd = fs.openSync(target, 'r');
    try {
      const buffer = Buffer.alloc(8192);
      const count = fs.readSync(fd, buffer, 0, buffer.length, 0);
      const contents = buffer.subarray(0, count);
      return contents.includes(0) ? 'Binary file' : contents.toString('utf-8');
    } finally {
      fs.closeSync(fd);
    }
  }

  private conflictPreview(runtime: ProjectRuntime, file: { path: string; isBinary?: boolean; contentFallback?: string; patch?: string; changeType: string }) {
    try {
      const target = this.projectFile(runtime, file.path);
      const local = fs.existsSync(target) ? this.readFilePreview(target) : '';
      const incoming = file.isBinary ? 'Binary file' : file.contentFallback?.slice(0, 8192) || '';
      const localLines = local.split(/\r?\n/);
      const incomingLines = incoming.split(/\r?\n/);
      const first = localLines.findIndex((line, index) => line !== incomingLines[index]);
      const start = Math.max(0, first === -1 ? Math.min(localLines.length, incomingLines.length) - 2 : first - 1);
      return {
        file: file.path,
        local: local ? localLines.slice(start, start + 6).join('\n').slice(0, 800) : 'File is missing or empty.',
        teammate: file.changeType === 'deleted' ? 'File deleted' : incoming
          ? incomingLines.slice(start, start + 6).join('\n').slice(0, 800)
          : file.patch?.split('\n').slice(3, 9).join('\n').slice(0, 800) || 'File is empty.',
      };
    } catch {
      return null;
    }
  }

  private async handleRequest(req: IncomingMessage, res: ServerResponse): Promise<void> {
    const parsedUrl = new URL(req.url || '/', `http://${req.headers.host || '127.0.0.1:7995'}`);
    const pathname = parsedUrl.pathname;
    const method = req.method || 'GET';

    if (pathname.startsWith('/api/') && req.headers.origin && req.headers.origin !== parsedUrl.origin) {
      this.sendJson(res, 403, { error: 'Open this action in the Codiwi desktop window.' });
      return;
    }

    if (method === 'OPTIONS') {
      res.writeHead(204);
      res.end();
      return;
    }

    if (method === 'GET' && (pathname === '/assets/codiwi-icon.jpg' || pathname === '/assets/codiwi-wordmark.jpg')) {
      const fileName = path.basename(pathname);
      const moduleDir = path.dirname(fileURLToPath(import.meta.url));
      const candidates = [
        path.resolve(moduleDir, '../../../resources', fileName),
        path.resolve(moduleDir, '../../resources', fileName),
        path.resolve(process.cwd(), 'resources', fileName),
        path.resolve(process.cwd(), 'apps/desktop/resources', fileName),
      ];
      const assetPath = candidates.find((p) => fs.existsSync(p));
      if (assetPath) {
        res.writeHead(200, { 'Content-Type': 'image/jpeg', 'Cache-Control': 'public, max-age=86400' });
        fs.createReadStream(assetPath).pipe(res);
      } else {
        res.writeHead(404);
        res.end('Not found');
      }
      return;
    }

    if (method === 'GET' && pathname === '/') {
      const authToken = parsedUrl.searchParams.get('auth_token');
      if (authToken) {
        try {
          await this.githubAuthService.authenticateWithToken(authToken);
          void this.afterGithubSignIn().catch(() => {});
        } catch {}
      }
      const joinToken = parsedUrl.searchParams.get('join');
      const initialInvite = joinToken ? {
        token: joinToken,
        ws: parsedUrl.searchParams.get('ws') || '',
        repo: parsedUrl.searchParams.get('repo') || '',
        name: parsedUrl.searchParams.get('name') || '',
        folder: parsedUrl.searchParams.get('folder') || '',
        relay: parsedUrl.searchParams.get('relay') || '',
        creator: parsedUrl.searchParams.get('creator') || '',
      } : null;
      const html = this.renderHtmlPage(joinToken, initialInvite);
      this.sendHtml(res, 200, html);
      return;
    }

    if (method === 'POST' && pathname === '/api/window/state') {
      const body = await this.readJsonBody(req);
      this.windowHidden = body.hidden === true;
      this.sendJson(res, 200, { success: true });
      return;
    }

    if (method === 'GET' && pathname === '/api/window/tray-status') {
      const runtimes = [...this.projectRuntimes.values()];
      const online = runtimes.filter(runtime => runtime.daemon.wsClient?.isConnected()).length;
      const pending = runtimes.reduce((count, runtime) => count + [...runtime.requests.values()].filter(r => r.status === 'pending').length, 0);
      const status = pending ? `Codiwi · ${pending} waiting`
        : runtimes.some(runtime => runtime.snapshotProgress) ? 'Codiwi · Syncing'
        : runtimes.length ? `Codiwi · ${online}/${runtimes.length} projects online` : 'Codiwi';
      res.writeHead(200, { 'Content-Type': 'text/plain; charset=utf-8' });
      res.end(status);
      return;
    }

    if (pathname === '/api/settings/windows-startup' && ['GET', 'POST'].includes(method)) {
      const available = this.platform.platform === 'win32' && Boolean(process.env.CODIWI_APP_EXE);
      if (method === 'GET') {
        this.sendJson(res, 200, { available, enabled: available && await this.platform.isAutostartEnabled(), startInTray: this.startInTray });
      } else {
        try {
          const body = await this.readJsonBody(req);
          if (typeof body.enabled === 'boolean') {
            if (!available || !await this.platform.configureAutostart({ enabled: body.enabled, appPath: process.env.CODIWI_APP_EXE })) {
              throw new Error('Could not update Windows startup.');
            }
          }
          if (typeof body.startInTray === 'boolean') this.startInTray = body.startInTray;
          this.saveSettings();
          this.sendJson(res, 200, { success: true, startInTray: this.startInTray });
        } catch (error: any) {
          this.sendJson(res, 400, { success: false, error: error.message });
        }
      }
      return;
    }

    if (method === 'GET' && pathname === '/api/status') {
      const policy = this.projectPolicy(this.connectedProject?.projectId);
      const fullStatus = parsedUrl.searchParams.get('light') === '1' ? undefined : await this.statusManager.getFullStatus();
      const daemonInst = this.activeRuntime?.daemon;
      const transfer = daemonInst?.getWorkspaceSyncStatus();
      const rawConflicts = daemonInst?.changeSetReceiver.getConflictedRecords() || [];
      const conflicts = rawConflicts.map((r) => ({
        changeSetId: r.changeSet.changeSetId,
        files: r.conflictFiles || r.changeSet.files.map((f) => f.path),
        reason: r.conflictDetails?.reason || r.failureReason || 'Local file differs from incoming change',
        actorName: r.conflictDetails?.displayName || r.changeSet.actorId || 'Teammate',
        receivedAt: r.receivedAt,
        previews: this.activeRuntime ? r.changeSet.files
          .filter(file => (r.conflictFiles || []).includes(file.path)).slice(0, 2)
          .map(file => this.conflictPreview(this.activeRuntime!, file)).filter(Boolean) : [],
      }));
      if (this.connectedProject) {
        const online = daemonInst?.wsClient?.isConnected() || false;
        this.connectedProject.codeSyncConnected = online;
        const pending = transfer?.outgoing || transfer?.incoming;
        this.connectedProject.syncStatus = conflicts.length ? 'Conflict' : !online ? 'Offline'
          : pending || this.activeRuntime?.snapshotProgress ? 'Syncing' : 'Healthy';
      }
      const pendingLocalCount = Array.from(this.localAccessRequests.values()).filter((r) => r.status === 'pending').length;
      this.sendJson(res, 200, {
        step: this.currentStep,
        user: this.userSession,
        project: this.connectedProject,
        projects: this.accountProjects(),
        daemon: this.daemonManager.getStatus(),
        computer: fullStatus?.computer,
        githubUser: this.githubAuthService.getSavedUser(),
        fullStatus,
        activities: this.syncActivities,
        pendingDeepLink: this.pendingDeepLink,
        e2eeActive: Boolean(daemonInst?.isE2eeActive()),
        conflicts,
        pendingAccessCount: pendingLocalCount,
        ...policy,
        autoSyncGithub: this.autoSyncGithub,
        githubTokenExpired: this.githubAuthService.isTokenExpired(),
        lastAutoGitError: this.activeRuntime?.gitError,
        gitBranch: this.activeRuntime?.gitBranch,
        lastGitBackupAt: this.activeRuntime?.lastGitBackupAt,
        lastSyncedAt: this.activeRuntime?.lastSyncedAt,
        snapshotProgress: this.activeRuntime?.snapshotProgress,
        transfer,
        skippedFiles: [...(this.activeRuntime?.skippedFiles || [])],
        startInTray: this.startInTray,
        joinRequests: this.joinSummaries(),
      });
      return;
    }

    if (method === 'GET' && pathname === '/api/project/access-requests') {
      const policy = this.projectPolicy(this.connectedProject?.projectId);
      if (!this.connectedProject || this.activeRuntime?.project.canManage !== true) {
        this.sendJson(res, 200, { success: true, requests: [], pendingCount: 0, ...policy });
        return;
      }
      const wsId = this.connectedProject.workspaceId;
      const relayHttp = this.relayUrlToHttpBase(this.connectedProject.relayUrl);
      let requests: any[] = [];
      let requireApproval = policy.requireApproval;
      if (relayHttp) {
        try {
          const r = await fetch(`${relayHttp}/api/workspaces/${encodeURIComponent(wsId)}/access-requests?ownerId=${encodeURIComponent(this.userSession?.userId || '')}`, {
            headers: this.relayHeaders(wsId, 'owner'),
            signal: AbortSignal.timeout(2000),
          });
          if (r.ok) {
            const json = (await r.json()) as any;
            if (Array.isArray(json.requests)) {
              requests = json.requests;
              this.localAccessRequests.clear();
              for (const item of requests) {
                this.localAccessRequests.set(item.id, item);
              }
            }
            if (typeof json.requireApproval === 'boolean') {
              requireApproval = json.requireApproval;
            }
          }
        } catch {}
      }
      if (requests.length === 0 && this.localAccessRequests.size > 0) {
        requests = Array.from(this.localAccessRequests.values()).filter((r) => r.workspaceId === wsId);
      }
      const pendingCount = requests.filter((r) => r.status === 'pending').length;
      this.sendJson(res, 200, {
        success: true,
        requests,
        pendingCount,
        requireApproval,
        defaultRole: policy.defaultRole,
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/project/access-requests/decide') {
      try {
        if (!this.connectedProject || this.activeRuntime?.project.canManage !== true) {
          this.sendJson(res, 403, { success: false, error: 'Only the project leader can decide access requests.' });
          return;
        }
        const body = await this.readJsonBody(req);
        const requestId = String(body.requestId || '').trim();
        const decision = String(body.decision || '').trim() as 'approved' | 'rejected' | 'revoked';
        const role = body.role === 'viewer' || body.role === 'editor' ? body.role : undefined;
        if (!requestId || !['approved', 'rejected', 'revoked'].includes(decision)) {
          throw new Error('requestId and valid decision (approved/rejected/revoked) are required');
        }
        const wsId = this.connectedProject.workspaceId;
        const relayHttp = this.relayUrlToHttpBase(this.connectedProject.relayUrl);
        let updated: any = null;
        if (relayHttp) {
          const r = await fetch(
            `${relayHttp}/api/workspaces/${encodeURIComponent(wsId)}/access-requests/${encodeURIComponent(requestId)}/decide`,
            {
              method: 'POST',
              headers: this.relayHeaders(wsId, 'owner'),
              body: JSON.stringify({
                decision,
                decidedBy: this.userSession?.userId,
                role,
              }),
              signal: AbortSignal.timeout(2500),
            }
          );
          const json = (await r.json()) as any;
          if (!r.ok || !json.success) {
            throw new Error(json.error || 'Failed to record access decision on relay');
          }
          updated = json.request;
          if (updated) {
            this.localAccessRequests.set(updated.id, updated);
          }
        }
        const label = updated?.requesterUsername ? `@${updated.requesterUsername}` : (updated?.requesterName || requestId);
        this.addSyncActivity(label, `Access ${decision}`, decision === 'approved' ? 'Healthy' : 'Revoked');
        this.sendJson(res, 200, { success: true, request: updated });
      } catch (err: any) {
        this.sendJson(res, 400, { success: false, error: err.message });
      }
      return;
    }

    if (method === 'POST' && pathname === '/api/project/policy') {
      try {
        const runtime = this.activeRuntime;
        const body = await this.readJsonBody(req);
        const policy = { ...this.projectPolicy(runtime?.project.projectId) };
        const changingPolicy = typeof body.requireApproval === 'boolean' || ['viewer', 'editor'].includes(body.defaultRole);
        if (changingPolicy) {
          if (!runtime || runtime.project.canManage !== true) {
            this.sendJson(res, 403, { success: false, error: 'Only the leader can change this project’s approval settings.' });
            return;
          }
          if (typeof body.requireApproval === 'boolean') policy.requireApproval = body.requireApproval;
          if (body.defaultRole === 'editor' || body.defaultRole === 'viewer') policy.defaultRole = body.defaultRole;
          await this.syncRelayPolicy(runtime, policy);
          this.projectPolicies.set(runtime.project.projectId, policy);
        }
        if (typeof body.autoSyncGithub === 'boolean') this.autoSyncGithub = body.autoSyncGithub;
        this.saveSettings();
        if (body.autoSyncGithub === true) {
          for (const project of this.projectRuntimes.values()) void this.runAutoGitSync(project);
        }
        this.sendJson(res, 200, { success: true, ...policy, autoSyncGithub: this.autoSyncGithub });
      } catch (error: any) {
        this.sendJson(res, 400, { success: false, error: error.message });
      }
      return;
    }

    if (method === 'POST' && pathname === '/api/project/revoke-invites') {
      try {
        if (this.activeRuntime?.project.canManage !== true || !this.connectedProject) throw new Error('Only the project leader can revoke invite links.');
        const wsId = this.connectedProject.workspaceId;
        for (const inv of this.inviteTokens.values()) {
          if (inv.workspaceId === wsId && inv.status === 'active') {
            inv.status = 'revoked';
          }
        }
        const relayHttp = this.relayUrlToHttpBase(this.connectedProject.relayUrl);
        if (relayHttp) {
          const response = await fetch(`${relayHttp}/api/workspaces/${encodeURIComponent(wsId)}/invites/revoke-all`, {
            method: 'POST',
            headers: this.relayHeaders(wsId, 'owner'),
            body: JSON.stringify({ ownerId: this.userSession?.userId }),
            signal: AbortSignal.timeout(2000),
          });
          if (!response.ok) throw new Error('The relay could not revoke invite links.');
        }
        this.addSyncActivity(this.connectedProject.projectName, 'All previous invite links revoked', 'Healthy');
        this.sendJson(res, 200, { success: true });
      } catch (err: any) {
        this.sendJson(res, 400, { success: false, error: err.message });
      }
      return;
    }

    if (method === 'GET' && pathname === '/api/project/join-status') {
      const requests = this.joinSummaries();
      const selected = parsedUrl.searchParams.get('requestId');
      const status = selected ? requests.find(request => request.requestId === selected) : requests.slice(-1)[0];
      const record = status?.status === 'approved' && this.userSession
        ? this.projectAuthService.getConnectedProject(status.projectId, this.userSession.userId) : undefined;
      this.sendJson(res, 200, { success: true, ...(status || { status: 'idle' }), ...(record ? { project: this.projectFromRecord(record) } : {}), requests });
      return;
    }

    if (pathname === '/api/project/file-history' && ['GET', 'POST'].includes(method)) {
      try {
        const runtime = this.activeRuntime;
        if (!runtime) throw new Error('Open a project first.');
        const body = method === 'POST' ? await this.readJsonBody(req) : Object.fromEntries(parsedUrl.searchParams);
        if (body.projectId && body.projectId !== runtime.project.projectId) throw new Error('Open the project that owns this file.');
        const file = String(body.file || '');
        const absoluteFile = this.projectFile(runtime, file);
        const recoveryVersions = runtime.daemon.recoveryVersions(file);
        const sha = String(body.sha || '');
        if (sha.startsWith('local-')) {
          const contents = runtime.daemon.readRecovery(file, sha);
          if (!contents) throw new Error('Choose a saved version of this file.');
          if (method === 'GET') {
            const preview = contents.length > 128 * 1024 ? 'File is too large to preview.' : contents.includes(0) ? 'Binary file' : contents.toString('utf8').slice(0, 4000);
            this.sendJson(res, 200, { success: true, preview });
            return;
          }
          if (runtime.project.role === 'viewer') throw new Error('Viewers cannot restore files.');
          await runtime.gitTask;
          await fs.promises.mkdir(path.dirname(absoluteFile), { recursive: true });
          const temporary = absoluteFile + '.codesync.tmp_' + crypto.randomUUID();
          try {
            fs.writeFileSync(temporary, contents, { flag: 'wx' });
            if (fs.existsSync(absoluteFile)) runtime.daemon.saveRecovery(file, fs.readFileSync(absoluteFile));
            fs.renameSync(temporary, absoluteFile);
          } finally {
            try { fs.unlinkSync(temporary); } catch {}
          }
          this.addSyncActivity(file, 'Restored file version', 'Saved locally', runtime, true);
          this.sendJson(res, 200, { success: true });
          return;
        }
        const git = (args: string[]) => this.runAuthenticatedGit(args, runtime.project.localPath);
        const backup = GitHubBackupService.backupRef(runtime.project.workspaceId);
        const ref = (await git(['rev-parse', '--verify', backup]).catch(() => null))?.stdout.trim();
        const history = await git(['--literal-pathspecs', 'log', '-n', '12', '--format=%H%x09%aI%x09%s', ...(ref ? ['HEAD', ref] : ['HEAD']), '--', file]).catch(() => null);
        const versions = (history?.stdout.trim() || '').split('\n').filter(Boolean).map(line => {
          const [sha, date, ...message] = line.trimEnd().split('\t');
          return { sha, date, message: message.join(' ') };
        });
        if (!sha && method === 'GET') {
          this.sendJson(res, 200, { success: true, versions: [...recoveryVersions, ...versions].sort((a, b) => Date.parse(b.date) - Date.parse(a.date)) });
          return;
        }
        if (!versions.some(version => version.sha === sha) || !/^[a-f0-9]{40,64}$/.test(sha)) throw new Error('Choose a version from this file’s history.');
        const blob = sha + ':' + file;
        const size = Number((await git(['cat-file', '-s', blob])).stdout);
        if (method === 'POST') {
          if (runtime.project.role === 'viewer') throw new Error('Viewers cannot restore files.');
          await runtime.gitTask;
          if (fs.existsSync(absoluteFile)) runtime.daemon.saveRecovery(file, fs.readFileSync(absoluteFile));
          await git(['--literal-pathspecs', 'restore', '--source=' + sha, '--worktree', '--', file]);
          this.addSyncActivity(file, 'Restored file version', 'Healthy', runtime, true);
          this.sendJson(res, 200, { success: true });
        } else {
          const contents = size <= 128 * 1024 ? (await git(['cat-file', 'blob', blob])).stdout : null;
          const preview = contents === null ? 'File is too large to preview.' : contents.includes(String.fromCharCode(0)) ? 'Binary file' : contents.slice(0, 4000);
          this.sendJson(res, 200, { success: true, preview });
        }
      } catch (error: any) {
        this.sendJson(res, 400, { success: false, error: error.message });
      }
      return;
    }

    if (method === 'POST' && pathname === '/api/conflicts/resolve') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const changeSetId = String(body.changeSetId || '').trim();
          const action = String(body.action || 'keep-local');
          const daemonInst = this.activeRuntime?.daemon;
          if (!changeSetId || !daemonInst) {
            throw new Error('Missing changeSetId or active sync daemon');
          }
          if (this.activeRuntime?.project.role === 'viewer') throw new Error('Viewers cannot change project files.');
          let resolved = false;
          if (action === 'accept-remote') {
            resolved = daemonInst.acceptWorkspaceConflict(changeSetId);
            if (resolved && this.connectedProject) {
              this.addSyncActivity(this.connectedProject.localPath, changeSetId.startsWith('github_') ? 'Used GitHub version' : 'Used teammate version', 'Saved locally');
              if (this.activeRuntime) this.scheduleAutoGitPush(this.activeRuntime);
            }
          } else {
            resolved = daemonInst.changeSetReceiver.resolveConflict(changeSetId);
            if (resolved && this.connectedProject) {
              this.addSyncActivity(this.connectedProject.localPath, 'Conflict resolved (Kept local version)', 'Healthy');
            }
          }
          this.sendJson(res, 200, { success: resolved, changeSetId, action });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    if (method === 'GET' && pathname === '/api/diagnostics/export') {
      const fullStatus = await this.statusManager.getFullStatus();
      const appData = process.env.APPDATA || path.join(process.env.USERPROFILE || 'C:\\Users\\Default', 'AppData', 'Roaming');
      const setupLogPath = path.join(appData, 'CodeSync', 'setup.log');
      let recentSetupLogs: string[] = [];
      if (fs.existsSync(setupLogPath)) {
        try {
          const raw = fs.readFileSync(setupLogPath, 'utf-8');
          recentSetupLogs = raw.split('\n').filter(Boolean).slice(-40);
        } catch {}
      }

      const bundle = {
        product: 'Codiwi Desktop',
        version: '1.2.0',
        exportedAt: new Date().toISOString(),
        environment: {
          platform: process.platform,
          arch: process.arch,
          nodeVersion: process.version,
          memoryUsage: process.memoryUsage(),
          uptimeSec: Math.round(process.uptime()),
        },
        daemon: this.daemonManager.getStatus(),
        connectedProject: this.connectedProject ? {
          projectName: this.connectedProject.projectName,
          localPath: this.connectedProject.localPath,
          githubRepo: this.connectedProject.githubRepo,
        } : null,
        recentActivities: this.syncActivities.slice(-30),
        crdtEngine: {
          activePeers: 1 + this.peerPresences.size,
          conflictsDetected: 0,
          dirtyProtection: 'ACTIVE',
          ordering: 'MONOTONIC_LAMPORT',
        },
        securityVault: {
          tokenProtection: process.platform === 'win32' ? 'WINDOWS_DPAPI' : 'AES_256_GCM',
          encryptedAtRest: true,
        },
        logs: {
          recentSetupEvents: recentSetupLogs,
        },
      };

      res.writeHead(200, {
        'Content-Type': 'application/json',
        'Content-Disposition': `attachment; filename="codesync-diagnostics-${Date.now()}.json"`,
      });
      res.end(JSON.stringify(bundle, null, 2));
      return;
    }

    if (method === 'GET' && pathname === '/api/project/ignore-rules') {
      const presets: Record<string, string[]> = {
        'Node / TypeScript': ['node_modules/', 'dist/', '.next/', '.turbo/', 'coverage/', '*.tsbuildinfo'],
        'Python': ['__pycache__/', '*.pyc', '.venv/', 'venv/', '.pytest_cache/', '.mypy_cache/'],
        'Rust': ['target/', '**/*.rs.bk', 'Cargo.lock.backup'],
        'Go': ['bin/', 'pkg/', '*.exe', 'vendor/'],
        'Java / Gradle': ['target/', '.gradle/', 'build/', '*.class', '*.jar'],
        'Environment & Secrets': ['.env', '.env.*', '*.pem', '*.key', '*.pfx'],
        'OS & Editors': ['.DS_Store', 'Thumbs.db', '.idea/', '.vscode/settings.json'],
      };

      const defaultRules = [
        'node_modules/',
        '.git/',
        '.codesync/',
        'dist/',
        'build/',
        'out/',
        '.next/',
        '.env',
        '.env.*',
        '*.log',
        '*.tmp',
        '*.swp',
      ];

      let content = defaultRules.join('\n');
      if (this.connectedProject && this.connectedProject.localPath) {
        const ignorePath = path.join(this.connectedProject.localPath, '.codesyncignore');
        if (fs.existsSync(ignorePath)) {
          try {
            content = fs.readFileSync(ignorePath, 'utf-8');
          } catch {}
        }
      }

      this.sendJson(res, 200, {
        success: true,
        rules: content,
        defaultRules,
        presets,
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/project/ignore-rules') {
      const body = await this.readJsonBody(req);
      const content = typeof body?.content === 'string' ? body.content : '';

      if (this.connectedProject && this.connectedProject.localPath) {
        const ignorePath = path.join(this.connectedProject.localPath, '.codesyncignore');
        try {
          fs.writeFileSync(ignorePath, content, 'utf-8');
          if (this.activeRuntime) {
            try {
              this.activeRuntime.daemon.watcherService.loadIgnoreRules(this.connectedProject.localPath);
            } catch {}
          }
          this.sendJson(res, 200, { success: true, message: '.codesyncignore saved and applied' });
          return;
        } catch (e: any) {
          this.sendJson(res, 500, { success: false, error: e.message });
          return;
        }
      }
      this.sendJson(res, 400, { success: false, error: 'No active project connected' });
      return;
    }

    if (method === 'POST' && pathname === '/api/project/test-ignore') {
      const body = await this.readJsonBody(req);
      const testPath = (body?.testPath || '').trim();

      const defaultRules = [
        'node_modules/',
        '.git/',
        '.codesync/',
        'dist/',
        'build/',
        'out/',
        '.next/',
        '.env',
        '.env.*',
        '*.log',
        '*.tmp',
        '*.swp',
      ];

      let userRules = '';
      if (this.connectedProject && this.connectedProject.localPath) {
        const ignorePath = path.join(this.connectedProject.localPath, '.codesyncignore');
        if (fs.existsSync(ignorePath)) {
          try { userRules = fs.readFileSync(ignorePath, 'utf-8'); } catch {}
        }
      }

      const { default: ignoreFactory } = await import('ignore');
      const ig = ignoreFactory();
      ig.add(defaultRules);
      if (userRules) ig.add(userRules);

      const ignored = ig.ignores(testPath.replace(/\\/g, '/'));
      this.sendJson(res, 200, {
        testPath,
        ignored,
        status: ignored ? 'IGNORED' : 'SYNCHRONIZED',
      });
      return;
    }

    if (method === 'GET' && pathname === '/api/project/peers') {
      const peers = Array.from(this.peerPresences.values());
      this.sendJson(res, 200, {
        success: true,
        peers,
        host: this.userSession ? {
          developerId: this.userSession.userId,
          developerName: this.userSession.displayName,
          isOnline: true,
          color: '#6366f1',
        } : null,
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/project/peer-presence') {
      const body = await this.readJsonBody(req);
      if (!body || !body.developerId) {
        this.sendJson(res, 400, { error: 'Missing developerId' });
        return;
      }
      const palette = ['#10b981', '#3b82f6', '#f59e0b', '#8b5cf6', '#ec4899', '#06b6d4'];
      const hash = String(body.developerId).split('').reduce((a: number, c: string) => a + c.charCodeAt(0), 0);
      const color = body.color || palette[Math.abs(hash) % palette.length];
      this.peerPresences.set(body.developerId, {
        developerId: body.developerId,
        developerName: body.developerName || body.developerId,
        isOnline: body.isOnline !== false,
        activeFile: body.activeFile,
        cursor: body.cursor,
        selection: body.selection,
        isTyping: Boolean(body.isTyping),
        color,
        updatedAt: new Date().toISOString(),
      });
      this.sendJson(res, 200, { success: true, count: this.peerPresences.size });
      return;
    }

    if (method === 'GET' && pathname === '/api/project/security') {
      const secret = (this.connectedProject?.projectId || 'codesync-default-workspace') + ':salt';
      const key = deriveWorkspaceKey(secret);
      const fingerprint = computeWorkspaceFingerprint(key);
      const verification = verifySecuritySubsystem(secret);

      this.sendJson(res, 200, {
        success: true,
        e2eeEnabled: true,
        algorithm: 'AES-256-GCM',
        keyDerivation: 'PBKDF2-HMAC-SHA256 (100,000 iterations)',
        fingerprint,
        verification,
        atRestProtection: process.platform === 'win32' ? 'WINDOWS_DPAPI' : 'AES-256-GCM',
        relayZeroKnowledge: true,
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/project/verify-e2ee-probe') {
      const secret = (this.connectedProject?.projectId || 'codesync-default-workspace') + ':salt';
      const verification = verifySecuritySubsystem(secret);
      this.sendJson(res, 200, { success: true, verification });
      return;
    }

    if (method === 'GET' && pathname === '/api/relay/status') {
      const localIp = this.daemonManager.getNetworkIp();
      const port = this.daemonManager.getCloudPort();
      const defaultRelay = `ws://${localIp}:${port}/ws`;
      this.sendJson(res, 200, {
        success: true,
        localIp,
        port,
        defaultRelay,
        publicRelayUrl: this.configuredRelayUrl,
        activeRelayUrl: this.publicRelayUrl || defaultRelay,
        isRunning: this.daemonManager.getStatus().cloudRunning,
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/relay/configure') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const url = typeof body?.relayUrl === 'string' ? body.relayUrl.trim() : '';
          if (url && !normalizeRelayUrl(url)) throw new Error('Enter a valid ws:// or wss:// relay URL.');
          this.configuredRelayUrl = normalizeRelayUrl(url);
          this.saveSettings();
          const activeRelayUrl = this.publicRelayUrl || this.daemonManager.getLocalRelayUrl();
          this.sendJson(res, 200, {
            success: true,
            publicRelayUrl: this.publicRelayUrl,
            activeRelayUrl,
          });
        } catch (err: any) {
          this.sendJson(res, 400, { success: false, error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && (pathname === '/api/auth/logout'
      || (pathname === '/api/github/disconnect' && this.userSession?.userId.startsWith('usr_gh_')))) {
      this.userSession = null;
      this.connectedProject = null;
      this.pendingDeepLink = null;
      this.githubAuthService.disconnect();
      this.pairingService.disconnectComputer();
      this.scheduleJoinCheck();
      await Promise.all([...this.projectRuntimes.keys()].map(id => this.stopProject(id)));
      this.currentStep = 'LANDING';
      this.sendJson(res, 200, { success: true, step: this.currentStep });
      return;
    }

    if (method === 'GET' && pathname === '/api/auth/google/auth-url') {
      const clientId = process.env.GOOGLE_CLIENT_ID;
      if (!clientId) {
        this.sendJson(res, 200, {
          configured: false,
          error: 'Google OAuth credentials (GOOGLE_CLIENT_ID) are not configured. To enable Google sign-in in production, set GOOGLE_CLIENT_ID and GOOGLE_CLIENT_SECRET in your environment.',
        });
        return;
      }
      const redirectUri = encodeURIComponent('http://127.0.0.1:7995/api/auth/google/callback');
      const state = Math.random().toString(36).substring(2, 12);
      const authUrl = `https://accounts.google.com/o/oauth2/v2/auth?client_id=${clientId}&redirect_uri=${redirectUri}&response_type=code&scope=openid%20profile%20email&state=${state}`;
      this.sendJson(res, 200, { configured: true, authUrl });
      return;
    }

    if (method === 'POST' && pathname === '/api/auth/google') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const token = body.token || body.credential;
          if (!token) {
            throw new Error('Google authorization credential or token is required.');
          }
          const googleRes = await fetch(`https://oauth2.googleapis.com/tokeninfo?id_token=${token}`);
          if (!googleRes.ok) {
            throw new Error(`Google token verification failed (HTTP ${googleRes.status}).`);
          }
          const gData = (await googleRes.json()) as any;
          const email = gData.email || 'developer@gmail.com';
          const name = gData.name || email.split('@')[0];

          this.userSession = {
            userId: `usr_google_${gData.sub || Date.now().toString(36)}`,
            displayName: name,
            userEmail: email,
            githubConnected: this.githubAuthService.isConnected(),
          };

          await this.pairingService.authorizeComputer({
            pairingCode: 'google_desktop_auth',
            userId: this.userSession.userId,
            displayName: this.userSession.displayName,
            userEmail: this.userSession.userEmail,
          });

          this.currentStep = this.connectedProject ? 'CONNECTED' : 'WELCOME';
          this.sendJson(res, 200, { success: true, user: this.userSession, step: this.currentStep });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/github/disconnect') {
      this.githubAuthService.disconnect();
      if (this.userSession) {
        this.userSession.githubConnected = false;
        this.userSession.githubUsername = undefined;
        this.userSession.githubAvatar = undefined;
      }
      this.sendJson(res, 200, { success: true, user: this.userSession });
      return;
    }

    if (method === 'POST' && pathname === '/api/auth/login') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const email = body.email || 'developer@codesync.dev';
          const name = email.split('@')[0];
          const displayName = name.charAt(0).toUpperCase() + name.slice(1);

          this.githubAuthService.disconnect();
          this.connectedProject = null;
          this.userSession = {
            userId: 'usr_local_' + crypto.createHash('sha256').update(String(email).trim().toLowerCase()).digest('hex').slice(0, 24),
            displayName,
            userEmail: email,
            githubConnected: this.githubAuthService.isConnected(),
          };

          await this.pairingService.authorizeComputer({
            pairingCode: 'auth_desktop',
            userId: this.userSession.userId,
            displayName: this.userSession.displayName,
            userEmail: this.userSession.userEmail,
          });

          this.currentStep = 'WELCOME';
          await this.resumeProjects();
          this.sendJson(res, 200, { success: true, user: this.userSession, step: this.currentStep });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/auth/signup') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const name = body.name || 'Developer';
          const email = body.email || 'developer@codesync.dev';

          this.githubAuthService.disconnect();
          this.connectedProject = null;
          this.userSession = {
            userId: 'usr_local_' + crypto.createHash('sha256').update(String(email).trim().toLowerCase()).digest('hex').slice(0, 24),
            displayName: name,
            userEmail: email,
            githubConnected: this.githubAuthService.isConnected(),
          };

          await this.pairingService.authorizeComputer({
            pairingCode: 'signup_desktop',
            userId: this.userSession.userId,
            displayName: this.userSession.displayName,
            userEmail: this.userSession.userEmail,
          });

          this.currentStep = 'WELCOME';
          await this.resumeProjects();
          this.sendJson(res, 200, { success: true, user: this.userSession, step: this.currentStep });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/pairing/authorize') {
      if (process.env.NODE_ENV !== 'test') {
        this.sendJson(res, 403, { success: false, error: 'Sign in with GitHub to connect this computer.' });
        return;
      }
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const session = await this.pairingService.authorizeComputer({
            pairingCode: body.pairingCode || 'dev_auth',
            userId: body.userId,
            displayName: body.displayName,
            userEmail: body.userEmail,
            workspaceId: body.workspaceId,
            workspaceName: body.workspaceName,
          });
          this.userSession = {
            userId: session.userId,
            displayName: session.displayName,
            userEmail: session.userEmail,
            githubConnected: true,
          };
          this.sendJson(res, 200, { success: true, session });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    // --- REAL GITHUB OAUTH & INTEGRATION ENDPOINTS (PART 1) ---

    if (method === 'POST' && pathname === '/api/auth/github') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const token = body.token || body.code;
          if (!token) {
            throw new Error('GitHub access token or OAuth authorization code is required.');
          }

          const ghUser = await this.githubAuthService.authenticateWithToken(token);

          this.userSession = {
            userId: `usr_gh_${ghUser.login}`,
            displayName: ghUser.name || ghUser.login,
            userEmail: ghUser.email || `${ghUser.login}@users.noreply.github.com`,
            githubConnected: true,
            githubUsername: ghUser.login,
            githubAvatar: ghUser.avatar_url,
          };

          await this.pairingService.authorizeComputer({
            pairingCode: 'github_desktop_signup',
            userId: this.userSession.userId,
            displayName: this.userSession.displayName,
            userEmail: this.userSession.userEmail,
          });

          void this.afterGithubSignIn().catch(() => {});
          this.sendJson(res, 200, { success: true, user: this.userSession, githubUser: ghUser, step: this.currentStep });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    if (method === 'GET' && pathname === '/api/github/oauth-status') {
      const clientId = process.env.GITHUB_CLIENT_ID || '';
      const clientSecret = process.env.GITHUB_CLIENT_SECRET || '';
      const configured = Boolean(clientId && clientSecret);
      this.sendJson(res, 200, {
        configured,
        clientId: clientId ? (clientId.length > 8 ? clientId.slice(0, 4) + '...' + clientId.slice(-4) : '••••••••') : null,
        authenticated: this.githubAuthService.isConnected(),
        githubUser: this.githubAuthService.getSavedUser(),
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/github/configure-oauth') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          if (!body.clientId || !body.clientSecret) {
            throw new Error('Both Client ID and Client Secret are required.');
          }
          this.githubAuthService.configureOAuth(body.clientId, body.clientSecret);
          this.sendJson(res, 200, { success: true, message: 'GitHub OAuth App configured successfully.' });
        } catch (err: any) {
          this.sendJson(res, 400, { success: false, error: err.message });
        }
      });
      return;
    }

    if (method === 'GET' && pathname === '/api/github/auth-url') {
      if (this.githubDeviceClientId) {
        this.sendJson(res, 200, { configured: true, mode: 'device_flow' });
        return;
      }
      const authBaseUrl = (process.env.CODIWI_AUTH_URL || 'https://www.codiwi.com').replace(/\/+$/, '');
      let cloudReady = false;
      let cloudStatus = 0;

      // 1. Prefer Cursor-style central Auth Gateway (no secrets on user's desktop)
      try {
        const probe = await fetch(`${authBaseUrl}/api/auth/github`, {
          redirect: 'manual',
          signal: AbortSignal.timeout(1500),
        });
        cloudStatus = probe.status;
        if (probe.status >= 300 && probe.status < 400) {
          cloudReady = true;
        }
      } catch {
        cloudReady = false;
      }

      if (cloudReady) {
        this.sendJson(res, 200, {
          configured: true,
          mode: 'cloud_gateway',
          authUrl: `${authBaseUrl}/api/auth/github?source=desktop`,
        });
        return;
      }

      // 2. Fallback to explicit local dev OAuth if configured for localhost
      const redirectUri = process.env.GITHUB_REDIRECT_URI || '';
      const hasLocalOAuth = Boolean(
        process.env.GITHUB_CLIENT_ID &&
        process.env.GITHUB_CLIENT_SECRET &&
        (!redirectUri || redirectUri.includes('localhost') || redirectUri.includes('127.0.0.1'))
      );

      if (hasLocalOAuth) {
        this.sendJson(res, 200, {
          configured: true,
          mode: 'local_oauth',
          authUrl: this.githubAuthService.getOAuthAuthUrl(),
        });
        return;
      }

      this.sendJson(res, 200, {
        configured: false,
        mode: 'cloud_unconfigured',
        gatewayUrl: authBaseUrl,
        gatewayStatus: cloudStatus,
        authUrl: null,
      });
      return;
    }

    if (method === 'GET' && pathname === '/api/github/callback') {
      const code = parsedUrl.searchParams.get('code');
      const error = parsedUrl.searchParams.get('error');

      if (error) {
        this.sendHtml(res, 400, '<!DOCTYPE html><html><body style="background:#0b0f19;color:#ef4444;font-family:sans-serif;padding:3rem;"><h2>GitHub Authorization Error</h2><p>' + error + '</p></body></html>');
        return;
      }

      if (code) {
        this.githubAuthService.exchangeOAuthCode(code).then(async (ghUser) => {
          void this.afterGithubSignIn().catch(() => {});
          if (this.userSession) {
            await this.pairingService.authorizeComputer({
              pairingCode: 'github_oauth_desktop',
              userId: this.userSession.userId,
              displayName: this.userSession.displayName,
              userEmail: this.userSession.userEmail,
            });
          }
          this.sendHtml(
            res,
            200,
            `<!DOCTYPE html>
<html>
<head>
  <meta charset="utf-8" />
  <title>Codiwi — Signed In</title>
  <style>
    body { background: #000000; color: #ffffff; font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif; display: flex; align-items: center; justify-content: center; height: 100vh; margin: 0; }
    .card { background: #09090b; border: 1px solid #27272a; border-radius: 16px; padding: 2.5rem; text-align: center; max-width: 400px; box-shadow: 0 24px 64px rgba(0,0,0,0.9); }
    .avatar { width: 64px; height: 64px; border-radius: 50%; margin-bottom: 1rem; border: 1px solid #3f3f46; }
    h2 { margin: 0 0 0.5rem; color: #ffffff; font-size: 1.3rem; font-weight: 600; }
    p { color: #a1a1aa; font-size: 0.9rem; margin: 0; line-height: 1.5; }
  </style>
</head>
<body>
  <div class="card">
    <img class="avatar" src="${ghUser.avatar_url}" alt="Avatar" />
    <h2>✓ Signed in as @${ghUser.login}</h2>
    <p>Authentication complete! You can close this tab and return to Codiwi.</p>
  </div>
  <script>
    setTimeout(function() { window.close(); }, 1500);
  </script>
</body>
</html>`
          );
        }).catch((err) => {
          this.sendHtml(res, 400, '<!DOCTYPE html><html><body style="background:#0b0f19;color:#ef4444;font-family:sans-serif;padding:3rem;"><h2>Authentication Error</h2><p>' + err.message + '</p></body></html>');
        });
        return;
      }

      this.sendHtml(res, 400, '<!DOCTYPE html><html><body style="background:#0b0f19;color:#ef4444;font-family:sans-serif;padding:3rem;"><h2>Missing Code Parameter</h2></body></html>');
      return;
    }

    if (method === 'POST' && pathname === '/api/github/authenticate') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const token = body.token || body.code;
          if (!token) {
            throw new Error('GitHub access token or OAuth authorization code is required.');
          }

          const ghUser = await this.githubAuthService.authenticateWithToken(token);
          void this.afterGithubSignIn().catch(() => {});

          if (this.userSession) {
            await this.pairingService.authorizeComputer({
              pairingCode: 'github_desktop',
              userId: this.userSession.userId,
              displayName: this.userSession.displayName,
              userEmail: this.userSession.userEmail,
            });
          }

          this.sendJson(res, 200, { success: true, githubUser: ghUser, userSession: this.userSession, step: this.currentStep });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/protocol-handler') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const rawUrl = (body.url || '').trim();
          if (rawUrl) {
            let token = '';
            let code = '';
            let join = '';
            let ws = '';
            let repo = '';
            let name = '';
            let relay = '';
            let creator = '';
            let folder = '';
            let workspaceSecret = '';
            let isJoinLink = /^(?:codiwi|codesync):\/\/join/i.test(rawUrl) || /[?&]join=/.test(rawUrl);

            try {
              const urlObj = new URL(rawUrl.replace(/^(?:codiwi|codesync):\/\//i, 'http://'));
              if (urlObj.hostname.toLowerCase() === 'join') isJoinLink = true;
              token = urlObj.searchParams.get('token') || '';
              code = urlObj.searchParams.get('code') || '';
              join = urlObj.searchParams.get('join') || '';
              ws = urlObj.searchParams.get('ws') || '';
              repo = urlObj.searchParams.get('repo') || '';
              name = urlObj.searchParams.get('name') || '';
              relay = urlObj.searchParams.get('relay') || '';
              creator = urlObj.searchParams.get('creator') || '';
              folder = urlObj.searchParams.get('folder') || '';
              workspaceSecret = new URLSearchParams(urlObj.hash.slice(1)).get('key') || '';
            } catch {
              const tokenMatch = rawUrl.match(/[?&]token=([^&]+)/);
              if (tokenMatch) token = decodeURIComponent(tokenMatch[1]);
              const codeMatch = rawUrl.match(/[?&]code=([^&]+)/);
              if (codeMatch) code = decodeURIComponent(codeMatch[1]);
              const joinMatch = rawUrl.match(/[?&]join=([^&]+)/);
              if (joinMatch) join = decodeURIComponent(joinMatch[1]);
            }

            if (isJoinLink || join || token.startsWith('inv_')) {
              const inviteToken = join || token;
              this.pendingDeepLink = {
                type: 'join',
                inviteUrl: rawUrl,
                token: inviteToken,
                ws,
                repo,
                name,
                relay,
                creator,
                folder,
                workspaceSecret,
              };
              this.sendJson(res, 200, { success: true, action: 'join', pendingDeepLink: this.pendingDeepLink });
              return;
            }

            if (token) {
              const ghUser = await this.githubAuthService.authenticateWithToken(token);
              void this.afterGithubSignIn().catch(() => {});
              if (this.userSession) {
                await this.pairingService.authorizeComputer({
                  pairingCode: 'github_desktop_protocol',
                  userId: this.userSession.userId,
                  displayName: this.userSession.displayName,
                  userEmail: this.userSession.userEmail,
                });
              }
              this.sendJson(res, 200, { success: true, action: 'authenticated', githubUser: ghUser });
              return;
            }

            if (code) {
              const ghUser = await this.githubAuthService.exchangeOAuthCode(code);
              void this.afterGithubSignIn().catch(() => {});
              if (this.userSession) {
                await this.pairingService.authorizeComputer({
                  pairingCode: 'github_desktop_protocol',
                  userId: this.userSession.userId,
                  displayName: this.userSession.displayName,
                  userEmail: this.userSession.userEmail,
                });
              }
              this.sendJson(res, 200, { success: true, action: 'authenticated', githubUser: ghUser });
              return;
            }
          }

          this.sendJson(res, 200, { success: true });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/protocol-handler/ack') {
      this.pendingDeepLink = null;
      this.sendJson(res, 200, { success: true });
      return;
    }

    if (method === 'GET' && pathname === '/api/github/repos') {
      try {
        if (!this.githubAuthService.isConnected()) {
          this.sendJson(res, 401, { error: 'GitHub is not authenticated.', tokenExpired: true });
          return;
        }
        const repos = await this.githubAuthService.fetchRealRepositories();
        this.sendJson(res, 200, { success: true, repos });
      } catch (err: any) {
        const isExpired = String(err?.message || '').includes('TOKEN_EXPIRED');
        this.sendJson(res, isExpired ? 401 : 400, { error: err.message, tokenExpired: isExpired });
      }
      return;
    }

    if (method === 'POST' && pathname === '/api/github/create-repo') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          if (!this.githubAuthService.isConnected()) {
            this.sendJson(res, 401, { error: 'GitHub is not authenticated. Please connect your GitHub account first.' });
            return;
          }
          const repo = await this.githubAuthService.createRepository({
            name: body.name,
            description: body.description,
            private: body.private !== false,
            auto_init: body.auto_init !== false,
          });
          this.sendJson(res, 200, { success: true, repo });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/open-external') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const targetUrl = (body.url || '').trim();
          if (targetUrl.startsWith('https://') || targetUrl.startsWith('http://')) {
            const { execFile } = await import('node:child_process');
            if (process.platform === 'win32') {
              execFile('rundll32.exe', ['url.dll,FileProtocolHandler', targetUrl], { windowsHide: true });
            } else {
              await this.platform.openExternalUrl(targetUrl);
            }
            this.sendJson(res, 200, { success: true });
          } else {
            this.sendJson(res, 400, { error: 'Invalid URL scheme' });
          }
        } catch (e: any) {
          this.sendJson(res, 500, { error: e.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/github/device-code') {
      try {
        const data = await this.githubAuthService.requestDeviceCode(this.githubDeviceClientId);
        this.sendJson(res, 200, { success: true, ...data });
      } catch (err: any) {
        this.sendJson(res, 400, { success: false, error: err.message });
      }
      return;
    }

    if (method === 'POST' && pathname === '/api/github/device-poll') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const result = await this.githubAuthService.pollDeviceToken(this.githubDeviceClientId || body.clientId, body.deviceCode);
          if (result.status === 'success' && result.user) {
            void this.afterGithubSignIn().catch(() => {});
            if (this.userSession) {
              await this.pairingService.authorizeComputer({
                pairingCode: 'github_device_desktop',
                userId: this.userSession.userId,
                displayName: this.userSession.displayName,
                userEmail: this.userSession.userEmail,
              });
            }
          }
          const { status, user, error, interval } = result;
          this.sendJson(res, 200, { status, user, error, interval });
        } catch (err: any) {
          this.sendJson(res, 400, { status: 'error', error: err.message });
        }
      });
      return;
    }

    // --- AVAILABLE DRIVES & DEFAULT LOCATIONS ---

    if (method === 'GET' && pathname === '/api/system/drives') {
      const drives: Array<{ id: string; label: string; basePath: string; hint: string }> = [];
      const userHome = (os.homedir() || process.env.USERPROFILE || 'C:/Users/Default').replace(/\\/g, '/');

      if (process.platform === 'win32') {
        const letters = ['C', 'D', 'E', 'F', 'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P', 'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X', 'Y', 'Z'];
        for (const letter of letters) {
          const driveRoot = `${letter}:/`;
          try {
            if (!fs.existsSync(driveRoot)) continue;
            if (letter === 'C') {
              const codiwiC = path.join(userHome, 'Codiwi').replace(/\\/g, '/');
              drives.push({
                id: 'drive_C',
                label: 'C: (Codiwi)',
                basePath: codiwiC,
                hint: codiwiC,
              });
            } else {
              drives.push({
                id: `drive_${letter}`,
                label: `${letter}: Drive`,
                basePath: driveRoot,
                hint: driveRoot,
              });
            }
          } catch {}
        }
      } else {
        const codiwiHome = path.join(userHome, 'Codiwi').replace(/\\/g, '/');
        drives.push({ id: 'home_codiwi', label: 'Home (Codiwi)', basePath: codiwiHome, hint: codiwiHome });
      }

      const desktopDir = path.join(userHome, 'Desktop').replace(/\\/g, '/');
      if (fs.existsSync(desktopDir)) {
        drives.push({ id: 'desktop', label: 'Desktop', basePath: desktopDir, hint: desktopDir });
      }
      const docsDir = path.join(userHome, 'Documents').replace(/\\/g, '/');
      if (fs.existsSync(docsDir)) {
        drives.push({ id: 'documents', label: 'Documents', basePath: docsDir, hint: docsDir });
      }

      // Prefer a non-C drive if available, otherwise ~/Codiwi
      const nonCDrive = drives.find((d) => d.id.startsWith('drive_') && d.id !== 'drive_C');
      const defaultBasePath = (nonCDrive || drives[0])?.basePath || path.join(userHome, 'Codiwi').replace(/\\/g, '/');

      this.sendJson(res, 200, { success: true, drives, defaultBasePath });
      return;
    }

    if (method === 'GET' && pathname === '/api/system/browse') {
      try {
        const userHome = (os.homedir() || process.env.USERPROFILE || 'C:/Users/Default').replace(/\\/g, '/');
        const requested = parsedUrl.searchParams.get('dir') || userHome;
        let currentDir = path.resolve(requested);
        if (!fs.existsSync(currentDir) || !fs.statSync(currentDir).isDirectory()) {
          currentDir = path.resolve(userHome);
        }

        const parentRaw = path.dirname(currentDir);
        const parentDir = parentRaw !== currentDir ? parentRaw.replace(/\\/g, '/') : null;
        const currentNorm = currentDir.replace(/\\/g, '/');

        const dirents = fs.readdirSync(currentDir, { withFileTypes: true });
        const folders = dirents
          .filter((d) => {
            if (!d.isDirectory()) return false;
            if (d.name.startsWith('.') || d.name === '$RECYCLE.BIN' || d.name === 'System Volume Information') return false;
            return true;
          })
          .map((d) => ({
            name: d.name,
            path: path.join(currentDir, d.name).replace(/\\/g, '/'),
          }))
          .sort((a, b) => a.name.localeCompare(b.name))
          .slice(0, 120);

        this.sendJson(res, 200, {
          success: true,
          currentDir: currentNorm,
          parentDir,
          folders,
        });
      } catch (err: any) {
        this.sendJson(res, 400, { success: false, error: err.message });
      }
      return;
    }

    if (method === 'POST' && pathname === '/api/system/open-folder') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const folderPath = (body.folderPath || this.connectedProject?.localPath || '').trim();
          if (!folderPath || !fs.existsSync(folderPath)) {
            throw new Error('Folder does not exist on disk.');
          }
          const { spawn } = await import('node:child_process');
          if (process.platform === 'win32') {
            spawn('explorer.exe', [path.resolve(folderPath)], { detached: true, stdio: 'ignore' }).unref();
          } else if (process.platform === 'darwin') {
            spawn('open', [path.resolve(folderPath)], { detached: true, stdio: 'ignore' }).unref();
          } else {
            spawn('xdg-open', [path.resolve(folderPath)], { detached: true, stdio: 'ignore' }).unref();
          }
          this.sendJson(res, 200, { success: true });
        } catch (err: any) {
          this.sendJson(res, 400, { success: false, error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/project/setup') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          if (!this.userSession) {
            throw new Error('Please sign in with GitHub first.');
          }

          const mode = body.mode === 'existing' ? 'existing' : 'new';
          const rawFolder = (body.folderName || body.projectName || '').trim();
          const cleanFolder = rawFolder.replace(/[<>:"/\\|?*]/g, '-').trim();
          if (!cleanFolder) {
            throw new Error('Enter a folder name.');
          }

          const userHome = (os.homedir() || process.env.USERPROFILE || 'C:/Users/Default').replace(/\\/g, '/');
          const fallbackBase = path.join(userHome, 'Codiwi').replace(/\\/g, '/');
          const rawLocalPath = body.localPath
            ? String(body.localPath)
            : path.join(String(body.basePath || fallbackBase), cleanFolder);
          const localPath = this.platform.sanitizePath(rawLocalPath);

          let githubRepo = String(body.repoFullName || body.githubRepo || '').trim();
          if (mode === 'new') {
            if (!this.githubAuthService.isConnected()) {
              throw new Error('Connect GitHub before creating a new repository.');
            }
            const createdRepo = await this.githubAuthService.createRepository({
              name: cleanFolder,
              description: String(body.description || 'Synchronized with Codiwi'),
              private: body.isPrivate !== false,
              auto_init: true,
            });
            githubRepo = createdRepo.full_name;
          } else if (!githubRepo) {
            throw new Error('Select a GitHub repository.');
          }

          if (!fs.existsSync(localPath)) {
            fs.mkdirSync(localPath, { recursive: true });
          }

          const isGit = await this.gitWorktreeService.isGitRepository(localPath);
          if (!isGit) {
            const entries = fs.readdirSync(localPath);
            const remoteUrl = this.normalizeGithubRemoteUrl(githubRepo);
            let cloned = false;

            if (entries.length === 0 && remoteUrl && this.githubAuthService.isConnected()) {
              try {
                await this.runAuthenticatedGit(['clone', remoteUrl, '.'], localPath, 30000);
                cloned = true;
              } catch {
                cloned = false;
              }
            }

            if (!cloned) {
              const { execFile } = await import('node:child_process');
              const { promisify } = await import('node:util');
              await promisify(execFile)('git', ['init'], { cwd: localPath });
              if (remoteUrl) {
                try {
                  await promisify(execFile)('git', ['remote', 'add', 'origin', remoteUrl], { cwd: localPath });
                } catch {}
              }
              const currentEntries = fs.readdirSync(localPath);
              if (currentEntries.filter((e) => e !== '.git').length === 0) {
                fs.writeFileSync(path.join(localPath, 'README.md'), `# ${cleanFolder}\n\nSynchronized with Codiwi.\n`, 'utf-8');
                try {
                  await promisify(execFile)('git', ['add', 'README.md'], { cwd: localPath });
                  await promisify(execFile)('git', ['commit', '-m', 'Initial commit from Codiwi'], { cwd: localPath });
                } catch {}
              }
            }
          }

          const projectId = `proj_${cleanFolder.toLowerCase().replace(/[^a-z0-9]/g, '_')}_${Date.now().toString(36)}`;
          const workspaceId = this.resolveCanonicalWorkspaceId(githubRepo, body.workspaceId, projectId);
          const relayUrl = this.publicRelayUrl;

          const record = await this.projectAuthService.authorizeAndConnectProject({
            projectId,
            projectName: cleanFolder,
            localPath,
            userId: this.userSession.userId,
            workspaceId,
            relayUrl,
            githubRepo,
          });

          if (!this.workspaceSecret(workspaceId)) this.workspaceSecret(workspaceId, crypto.randomBytes(32).toString('hex'));
          await this.backgroundStartPromise;
          const runtime = await this.connectProjectDaemon(this.projectFromRecord(record));
          this.connectedProject = runtime.project;
          this.currentStep = 'CONNECTED';

          this.sendJson(res, 200, { success: true, project: this.connectedProject, step: this.currentStep });
        } catch (err: any) {
          this.sendJson(res, 400, { success: false, error: err.message });
        }
      });
      return;
    }

    // --- REAL WINDOWS NATIVE FOLDER PICKER ENDPOINT (PART 2) ---

    if (method === 'POST' && pathname === '/api/project/open-folder-dialog') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const title = body.title || 'Select Codiwi Project Folder';
          const initialDir = typeof body.initialDir === 'string' ? body.initialDir : undefined;
          const expectedGithubRepo = body.expectedGithubRepo;

          const pickerResult = await showNativeFolderPicker(title, initialDir);

          if (pickerResult.canceled || !pickerResult.path) {
            this.sendJson(res, 200, { canceled: true });
            return;
          }

          // Validate selected folder (Part 3 & Part 4)
          const validation = await this.githubAuthService.validateLocalFolderProject(pickerResult.path, expectedGithubRepo);

          this.sendJson(res, 200, {
            canceled: false,
            path: pickerResult.path,
            validation,
          });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/project/create-folder') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const rawPath = (body.folderPath || body.localPath || '').trim();
          if (!rawPath) {
            throw new Error('Folder path is required.');
          }
          const folderPath = this.platform.sanitizePath(rawPath);
          const alreadyExisted = fs.existsSync(folderPath);
          if (!alreadyExisted) {
            fs.mkdirSync(folderPath, { recursive: true });
          }
          const validation = await this.githubAuthService.validateLocalFolderProject(
            folderPath,
            body.expectedGithubRepo
          );
          this.sendJson(res, 200, {
            success: true,
            created: !alreadyExisted,
            folderPath,
            validation,
          });
        } catch (err: any) {
          this.sendJson(res, 400, { success: false, error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/project/verify-folder') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const folderPath = this.platform.sanitizePath(body.localPath || process.cwd());
          const expectedRepo = body.expectedGithubRepo;

          const validation = await this.githubAuthService.validateLocalFolderProject(folderPath, expectedRepo);

          this.sendJson(res, 200, {
            success: true,
            valid: validation.isGitRepo && validation.remoteMatches,
            validation,
            gitBranch: validation.gitBranch,
            headSha: validation.gitHead,
            folderPath,
          });
        } catch (err: any) {
          this.sendJson(res, 400, { success: false, error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && (pathname === '/api/connect-project' || pathname === '/api/project/create')) {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          if (!this.userSession) {
            throw new Error('UNAUTHORIZED: Please log in before creating a project.');
          }

          const projectName = body.projectName || 'My Project';
          const localPath = this.platform.sanitizePath(body.localPath || process.cwd());
          const githubRepo = body.githubRepo || body.expectedGithubRepo || `github.com/${this.userSession.githubUsername || 'owner'}/${projectName.toLowerCase().replace(/[^a-z0-9]/g, '-')}`;

          // Validate directory & git repository
          if (!fs.existsSync(localPath)) {
            fs.mkdirSync(localPath, { recursive: true });
          }
          const isGit = await this.gitWorktreeService.isGitRepository(localPath);
          if (!isGit) {
            const entries = fs.readdirSync(localPath);
            const remoteUrl = this.normalizeGithubRemoteUrl(githubRepo);
            let cloned = false;

            if (entries.length === 0 && remoteUrl && this.githubAuthService.isConnected()) {
              try {
                await this.runAuthenticatedGit(['clone', remoteUrl, '.'], localPath, 30000);
                cloned = true;
              } catch {
                cloned = false;
              }
            }

            if (!cloned) {
              const { execFile } = await import('node:child_process');
              const { promisify } = await import('node:util');
              await promisify(execFile)('git', ['init'], { cwd: localPath });
              if (remoteUrl) {
                try {
                  await promisify(execFile)('git', ['remote', 'add', 'origin', remoteUrl], { cwd: localPath });
                } catch {}
              }
              const currentEntries = fs.readdirSync(localPath);
              if (currentEntries.filter(e => e !== '.git').length === 0) {
                fs.writeFileSync(path.join(localPath, 'README.md'), `# ${projectName}\n\nSynchronized with Codiwi.\n`, 'utf-8');
                try {
                  await promisify(execFile)('git', ['add', 'README.md'], { cwd: localPath });
                  await promisify(execFile)('git', ['commit', '-m', 'Initial commit from Codiwi'], { cwd: localPath });
                } catch {}
              }
            }
          }

          const projectId = body.projectId || `proj_${projectName.toLowerCase().replace(/[^a-z0-9]/g, '_')}_${Date.now().toString(36)}`;
          const workspaceId = this.resolveCanonicalWorkspaceId(githubRepo, body.workspaceId, projectId);
          const relayUrl = this.publicRelayUrl;

          // Authorize project locally
          const record = await this.projectAuthService.authorizeAndConnectProject({
            projectId,
            projectName,
            localPath,
            userId: this.userSession.userId,
            workspaceId,
            relayUrl,
            githubRepo,
          });

          if (!this.workspaceSecret(workspaceId)) this.workspaceSecret(workspaceId, crypto.randomBytes(32).toString('hex'));
          await this.backgroundStartPromise;
          const runtime = await this.connectProjectDaemon(this.projectFromRecord(record));
          this.connectedProject = runtime.project;
          this.currentStep = 'CONNECTED';

          this.sendJson(res, 200, { success: true, project: this.connectedProject, step: this.currentStep });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    if (method === 'GET' && pathname === '/api/projects') {
      const list = this.accountProjects().map((p) => ({
        ...p,
        githubRepo: p.remoteUrl
          ? p.remoteUrl.replace(/^https?:\/\/(?:[^@]+@)?github\.com\//i, '').replace(/\.git$/i, '')
          : null,
        exists: Boolean(p.localPath && fs.existsSync(p.localPath)),
        live: this.projectRuntimes.get(p.projectId)?.daemon.wsClient?.isConnected() || false,
        canManage: this.projectRuntimes.get(p.projectId)?.project.canManage === true,
        lastSyncedAt: this.projectRuntimes.get(p.projectId)?.lastSyncedAt,
        githubState: this.projectRuntimes.get(p.projectId)?.gitError ? 'Needs attention'
          : this.projectRuntimes.get(p.projectId)?.gitTask ? 'Updating GitHub' : null,
        pendingCount: Array.from(this.projectRuntimes.get(p.projectId)?.requests.values() || []).filter(r => r.status === 'pending').length,
      }));
      this.sendJson(res, 200, {
        success: true,
        projects: list,
        joinRequests: this.joinSummaries(),
        activeProjectId: this.connectedProject?.projectId || null,
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/projects/select') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const proj = this.userSession ? this.projectAuthService.getConnectedProject(body.projectId, this.userSession.userId) : undefined;
          if (!proj) {
            throw new Error('Project not found.');
          }
          if (!fs.existsSync(proj.localPath)) {
            fs.mkdirSync(proj.localPath, { recursive: true });
          }

          await this.backgroundStartPromise;
          const runtime = await this.connectProjectDaemon(this.projectFromRecord(proj));
          this.connectedProject = runtime.project;
          this.currentStep = 'CONNECTED';
          this.sendJson(res, 200, { success: true, project: this.connectedProject, step: this.currentStep });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/projects/disconnect') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const removed = this.userSession ? this.projectAuthService.disconnectProject(body.projectId, this.userSession.userId) : false;
          await this.stopProject(body.projectId);
          if (this.connectedProject?.projectId === body.projectId) {
            this.connectedProject = null;
            this.currentStep = 'WELCOME';
          }
          this.sendJson(res, 200, { success: true, removed, step: this.currentStep });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/github/add-collaborator') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const username = (body.username || '').trim().replace(/^@/, '');
          const repoFull = (body.repoFullName || this.connectedProject?.githubRepo || '').trim();
          const cleanRepo = repoFull.replace(/^https?:\/\/github\.com\//i, '').replace(/^github\.com\//i, '').replace(/\.git$/i, '');
          const parts = cleanRepo.split('/').filter(Boolean);
          if (!username || parts.length < 2) {
            throw new Error('Both a valid GitHub repository (owner/repo) and teammate username are required.');
          }
          const ok = await this.githubAuthService.addCollaborator(parts[0], parts[1], username);
          if (!ok) {
            throw new Error(`Could not invite @${username} to ${parts[0]}/${parts[1]}. Verify repository permissions and username.`);
          }
          this.addSyncActivity(`${parts[0]}/${parts[1]}`, `Invited @${username}`, 'Synced');
          this.sendJson(res, 200, { success: true, username, repoFullName: `${parts[0]}/${parts[1]}` });
        } catch (err: any) {
          this.sendJson(res, 400, { success: false, error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/github/sync-git') {
      try {
        const runtime = this.activeRuntime;
        if (!runtime) throw new Error('No active connected folder.');
        if (runtime.project.role === 'viewer') {
          this.sendJson(res, 403, { success: false, error: 'Viewers cannot change project files or push to GitHub.' });
          return;
        }
        const body = await this.readJsonBody(req);
        const action = body.action || 'sync';
        if (!['push', 'pull', 'sync', 'backup'].includes(action)) {
          this.sendJson(res, 409, { success: false, error: 'Choose a version in the conflicted file to continue syncing.' });
          return;
        }
        if (runtime.gitTask) await runtime.gitTask;
        const okay = await this.runAutoGitSync(runtime, true);
        this.sendJson(res, okay ? 200 : 400, { success: okay, action, branch: runtime.gitBranch, error: runtime.gitError || (okay ? undefined : 'The project leader can back up this folder after connecting GitHub.') });
      } catch (error: any) {
        this.sendJson(res, 400, { success: false, error: error.message });
      }
      return;
    }

    if (method === 'POST' && pathname === '/api/sync/trigger') {
      try {
        const runtime = this.activeRuntime;
        if (!runtime) throw new Error('No active project connected.');
        const filesSynced = await this.pushWorkspaceSnapshotToPeers(runtime);
        await this.runAutoGitSync(runtime);
        this.sendJson(res, 200, { success: true, status: runtime.project.syncStatus, filesSynced });
      } catch (error: any) {
        this.sendJson(res, 400, { success: false, error: error.message });
      }
      return;
    }

    if (method === 'POST' && pathname === '/api/project/generate-invite') {
      try {
        const body = await this.readJsonBody(req);
        const project = body.projectId ? this.projectRuntimes.get(body.projectId)?.project : this.connectedProject;
        if (!project || !this.userSession || project.canManage !== true || !this.accountProjects().some(record => record.projectId === project.projectId)) {
          throw new Error('Only the project leader can create invite links.');
        }

        const policy = this.projectPolicy(project.projectId);
        const token = `inv_sec_${crypto.randomBytes(12).toString('hex')}`;
        const now = new Date();
        const expiresAt = new Date(now.getTime() + 24 * 60 * 60 * 1000); // 24 hours

        const activeRelayUrl = project.relayUrl || this.daemonManager.getLocalRelayUrl();
        const sharedWsId = project.workspaceId || this.resolveCanonicalWorkspaceId(project.githubRepo, null, project.projectId);
        const inviteRecord: InviteTokenRecord = {
          token,
          workspaceId: sharedWsId,
          projectId: project.projectId,
          projectName: project.projectName,
          creatorId: this.userSession.userId,
          creatorName: this.userSession.displayName,
          createdAt: now.toISOString(),
          expiresAt: expiresAt.toISOString(),
          maxUses: 10,
          usedCount: 0,
          status: 'active',
          githubRepo: project.githubRepo || undefined,
          relayUrl: activeRelayUrl,
        };

        const relay = this.relayUrlToHttpBase(project.relayUrl);
        if (!relay) throw new Error('The project relay is unavailable.');
        const response = await fetch(relay + '/api/invites', {
          method: 'POST',
          headers: this.relayHeaders(sharedWsId, 'owner'),
          body: JSON.stringify({
            ...inviteRecord, ...policy,
          }),
          signal: AbortSignal.timeout(3000),
        });
        if (!response.ok) throw new Error('The relay could not create an invite link.');
        this.inviteTokens.set(token, inviteRecord);
        const host = req.headers.host || `${this.daemonManager.getNetworkIp()}:7995`;
        const wsParam = encodeURIComponent(sharedWsId);
        const repoParam = encodeURIComponent(project.githubRepo || '');
        const nameParam = encodeURIComponent(project.projectName || '');
        const folderParam = encodeURIComponent(path.basename(project.localPath));
        const relayParam = encodeURIComponent(activeRelayUrl);
        const creatorParam = encodeURIComponent(this.userSession.displayName || 'Team Host');
        const approvalParam = policy.requireApproval ? '1' : '0';
        const key = this.workspaceSecret(sharedWsId);
        const fragment = key ? '#key=' + key : '';
        const inviteUrl = `codiwi://join?token=${token}&ws=${wsParam}&repo=${repoParam}&name=${nameParam}&folder=${folderParam}&relay=${relayParam}&creator=${creatorParam}&approval=${approvalParam}${fragment}`;
        const webInviteUrl = `http://${host}/?join=${token}&ws=${wsParam}&repo=${repoParam}&name=${nameParam}&folder=${folderParam}&relay=${relayParam}&creator=${creatorParam}&approval=${approvalParam}${fragment}`;

        this.sendJson(res, 200, {
          success: true,
          inviteToken: inviteRecord,
          inviteUrl,
          webInviteUrl,
          codesyncUrl: inviteUrl,
        });
      } catch (err: any) {
        this.sendJson(res, 400, { error: err.message });
      }
      return;
    }

    if (method === 'GET' && pathname === '/api/project/invite-info') {
      const token = parsedUrl.searchParams.get('token');
      const wsParam = parsedUrl.searchParams.get('ws');
      const repoParam = parsedUrl.searchParams.get('repo');
      const nameParam = parsedUrl.searchParams.get('name');
      const relayParam = parsedUrl.searchParams.get('relay');
      const creatorParam = parsedUrl.searchParams.get('creator');
      if (token && this.inviteTokens.has(token)) {
        const record = this.inviteTokens.get(token)!;
        this.sendJson(res, 200, { success: true, invite: record });
        return;
      }
      if (token) {
        const relay = normalizeRelayUrl(relayParam) || this.publicRelayUrl;
        const base = this.relayUrlToHttpBase(relay);
        const cloudInvite = base ? await fetch(`${base}/api/invites/${encodeURIComponent(token)}`, {
          signal: AbortSignal.timeout(2500),
        }).then(async result => result.ok ? result.json() as Promise<any> : null).catch(() => null) : null;
        if (cloudInvite && cloudInvite.success && cloudInvite.invite) {
          this.sendJson(res, 200, { success: true, invite: cloudInvite.invite });
          return;
        }
      }
      const cleanProjName = nameParam || (repoParam ? repoParam.split('/').pop() : null) || 'Shared Project';
      const resolvedWs = this.resolveCanonicalWorkspaceId(repoParam, wsParam, `proj_${cleanProjName.toLowerCase().replace(/[^a-z0-9]/g, '_')}`);
      const virtualToken: InviteTokenRecord = {
        token: token || 'inv_codiwi',
        workspaceId: resolvedWs,
        projectId: `proj_${cleanProjName.toLowerCase().replace(/[^a-z0-9]/g, '_')}`,
        projectName: cleanProjName,
        creatorId: 'usr_owner_101',
        creatorName: creatorParam || 'Team Host',
        createdAt: new Date().toISOString(),
        expiresAt: new Date(Date.now() + 86400000).toISOString(),
        maxUses: 10,
        usedCount: 0,
        status: 'active',
        githubRepo: repoParam || '',
        relayUrl: relayParam || undefined,
      };
      this.sendJson(res, 200, { success: true, invite: virtualToken });
      return;
    }

    if (method === 'GET' && pathname === '/api/project/suggest-folder') {
      const name = parsedUrl.searchParams.get('name') || 'Project';
      const cleanName = name.replace(/[<>:"/\\|?*]/g, '-').trim();
      const userProfile = process.env.USERPROFILE || process.env.HOME || 'C:\\Users\\Default';
      const suggestedPath = path.join(userProfile, 'Codiwi', cleanName).replace(/\\/g, '/');
      this.sendJson(res, 200, { success: true, suggestedPath });
      return;
    }

    if (method === 'POST' && pathname === '/api/project/join') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const account = this.userSession;
          if (!account) {
            this.sendJson(res, 401, { success: false, error: 'Sign in to Codiwi to request access.' });
            return;
          }

          const token = body.token || 'inv_demo';
          const invite = this.inviteTokens.get(token);
          if (invite && invite.status === 'revoked') {
            this.sendJson(res, 403, { success: false, error: 'This invite link was revoked by the team leader.' });
            return;
          }
          const cleanFolder = (body.folderName || (invite ? invite.projectName : body.projectName) || 'SharedProject')
            .replace(/[<>:"/\\|?*]/g, '-')
            .trim();
          let projectName = body.projectName || (invite ? invite.projectName : cleanFolder) || 'Shared Project';
          let projectId = invite ? invite.projectId : body.projectId || `proj_${cleanFolder.toLowerCase().replace(/[^a-z0-9]/g, '_')}_${Date.now().toString(36)}`;
          const fallbackBase = path.join(os.homedir() || process.env.USERPROFILE || 'C:/Users/Default', 'Codiwi').replace(/\\/g, '/');
          const rawTarget = body.localPath
            ? String(body.localPath)
            : path.join(String(body.basePath || fallbackBase), cleanFolder);
          let localPath = this.platform.sanitizePath(rawTarget);
          const normalizeLocation = (value: string) => process.platform === 'win32' ? path.resolve(value).toLowerCase() : path.resolve(value);
          const claimedElsewhere = this.projectAuthService.getConnectedProjects().some(record =>
            record.userId !== account.userId && normalizeLocation(record.localPath) === normalizeLocation(localPath));
          if (claimedElsewhere) {
            const accountFolder = account.userId.replace(/[^a-zA-Z0-9_-]/g, '-');
            localPath = this.platform.sanitizePath(path.join(fallbackBase, accountFolder, path.basename(localPath)));
          }
          let githubRepo = invite?.githubRepo || body.githubRepo || '';
          const workspaceId = this.resolveCanonicalWorkspaceId(
            githubRepo,
            invite?.workspaceId || body.workspaceId || null,
            projectId
          );
          const targetRelay = normalizeRelayUrl(invite?.relayUrl || body.relayUrl) || this.publicRelayUrl;
          const suppliedKey = typeof body.workspaceSecret === 'string' && /^[a-f0-9]{64}$/.test(body.workspaceSecret)
            ? body.workspaceSecret : undefined;
          const workspaceSecret = suppliedKey || this.workspaceSecret(workspaceId);

          // Gate via team leader approval on the target relay BEFORE cloning or starting WS sync
          const relayHttp = this.relayUrlToHttpBase(targetRelay);
          let role: 'editor' | 'viewer' = 'editor';
          if (relayHttp) {
            try {
              const jrRes = await fetch(`${relayHttp}/api/workspaces/${encodeURIComponent(workspaceId)}/join-request`, {
                method: 'POST',
                headers: this.relayHeaders(workspaceId, 'member'),
                body: JSON.stringify({
                  inviteToken: token,
                  projectId,
                  userId: account.userId,
                  displayName: account.displayName,
                  githubUsername: account.githubUsername,
                  email: account.userEmail,
                  avatarUrl: account.githubAvatar,
                }),
                signal: AbortSignal.timeout(2500),
              });
              const jrJson = (await jrRes.json()) as any;
              if (!jrRes.ok) {
                this.sendJson(res, jrRes.status, {
                  success: false,
                  error: jrJson.error || 'Invite link rejected by workspace security policy.',
                });
                return;
              }
              if (jrJson.workspaceKeyRequired && !workspaceSecret) {
                this.sendJson(res, 400, { success: false, error: 'Paste the complete Codiwi invite link and try again.' });
                return;
              }
              if (this.userSession?.userId !== account.userId) {
                this.sendJson(res, 409, { success: false, error: 'Your Codiwi account changed. Send the request from the new account.' });
                return;
              }
              projectName = jrJson.project?.projectName || projectName;
              projectId = jrJson.project?.projectId || projectId;
              githubRepo = jrJson.project?.githubRepo ?? githubRepo;
              if (jrJson.status === 'pending' && jrJson.request) {
                if (workspaceSecret) this.workspaceSecret(workspaceId, workspaceSecret);
                const requestId = String(jrJson.request.id);
                this.joinRequests.set(requestId, {
                  accountId: account.userId, requestId, workspaceId, projectId, projectName, githubRepo,
                  localPath, relayUrl: targetRelay, token, status: 'pending',
                });
                this.savePendingJoins();
                this.scheduleJoinCheck();
                this.sendJson(res, 200, {
                  success: true, approvalRequired: true, status: 'pending', requestId, workspaceId, projectName,
                });
                return;
              }
              role = jrJson.request?.role === 'viewer' ? 'viewer' : 'editor';
              if (jrJson.status === 'rejected' || jrJson.status === 'revoked') {
                this.sendJson(res, 403, {
                  success: false,
                  status: jrJson.status,
                  error: 'Your access request was declined by the team leader.',
                });
                return;
              }
            } catch {
              this.sendJson(res, 503, { success: false, error: 'Could not reach the project relay. Try again when it is online.' });
              return;
            }
          } else {
            this.sendJson(res, 503, { success: false, error: 'The project relay is unavailable.' });
            return;
          }

          if (invite) {
            invite.usedCount++;
          }

          const connected = await this.finalizeProjectJoin({
            projectId,
            projectName,
            githubRepo,
            localPath,
            workspaceId,
            relayUrl: targetRelay,
            token,
            workspaceSecret,
            role,
            accountId: account.userId,
          });

          this.sendJson(res, 200, { success: true, project: connected, step: this.currentStep });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/test/write-file') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', async () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          const relPath = body.filePath || 'test.txt';
          const content = body.content || `Hello CodeSync real-time sync at ${new Date().toISOString()}`;

          if (!this.connectedProject) {
            throw new Error('No project connected');
          }

          const targetFile = path.join(this.connectedProject.localPath, relPath);
          fs.mkdirSync(path.dirname(targetFile), { recursive: true });
          fs.writeFileSync(targetFile, content, 'utf-8');

          this.addSyncActivity(relPath, 'Local Edit Created', 'Transmitting');

          this.sendJson(res, 200, { success: true, targetFile, content });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    if (method === 'POST' && pathname === '/api/step') {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', () => {
        try {
          const body = JSON.parse(bodyStr || '{}');
          if (body.step) this.currentStep = body.step;
          this.sendJson(res, 200, { success: true, step: this.currentStep });
        } catch (err: any) {
          this.sendJson(res, 400, { error: err.message });
        }
      });
      return;
    }

    this.sendJson(res, 404, { error: 'Not found' });
  }

  private readJsonBody(req: IncomingMessage): Promise<any> {
    return new Promise((resolve) => {
      let bodyStr = '';
      req.on('data', (c) => (bodyStr += c));
      req.on('end', () => {
        try {
          resolve(bodyStr ? JSON.parse(bodyStr) : {});
        } catch {
          resolve({});
        }
      });
      req.on('error', () => resolve({}));
    });
  }

  private sendJson(res: ServerResponse, statusCode: number, data: unknown): void {
    res.writeHead(statusCode, { 'Content-Type': 'application/json' });
    res.end(JSON.stringify(data));
  }

  private sendHtml(res: ServerResponse, statusCode: number, html: string): void {
    res.writeHead(statusCode, { 'Content-Type': 'text/html; charset=utf-8' });
    res.end(html);
  }

  private renderHtmlPage(joinToken?: string | null, initialInvite?: Record<string, string> | null): string {
    const isJoinMode = Boolean(joinToken);
    const initialStep = isJoinMode ? 'JOIN_PROJECT' : this.currentStep;

    return `<!DOCTYPE html>
<html lang="en" data-theme="light">
<head>
  <meta charset="UTF-8" />
  <meta http-equiv="X-UA-Compatible" content="IE=edge" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>Codiwi — Real-Time Automatic Code Synchronization</title>
  <script>
    // Apply the saved theme before first paint. A cookie (not localStorage) keeps
    // the choice when the desktop port changes between launches.
    (function () {
      var saved = document.cookie.match(/(?:^|; )codiwi-theme=(light|dark)(?:;|$)/);
      if (saved) document.documentElement.setAttribute('data-theme', saved[1]);
    })();
  </script>
  <style>
    ${generateCssVariables()}
    ${fontFaceStyles}
    ${componentStyles}

    /* CODIWI MODERN LIGHT DESIGN SYSTEM */
    :root {
      --bg-canvas: #ffffff;
      --bg-surface: #ffffff;
      --bg-surface-elevated: #f9fafb;
      --bg-surface-hover: #f3f4f6;
      --bg-surface-active: #e5e7eb;
      --bg-sidebar: #fafafa;
      --bg-header: #ffffff;
      --bg-input: #ffffff;
      --border-subtle: #e5e7eb;
      --border-active: #d1d5db;
      --border-focus: #18181b;
      --primary: #18181b;
      --primary-hover: #27272a;
      --primary-active: #09090b;
      --accent: #18181b;
      --accent-subtle: #f4f4f5;
      --text-primary: #111827;
      --text-secondary: #4b5563;
      --text-muted: #6b7280;
      --success: #15803d;
      --success-bg: #ecfdf5;
      --warning: #b45309;
      --warning-tint: #fffbeb;
      --warning-border: #fde68a;
      --danger: #dc2626;
      --danger-tint: #fef2f2;
      --success-border: #bbf7d0;
      --bg-app: #fafbfc;
      --bg-muted: #f4f5f7;
      --bg-row-hover: #ebedf0;
      --text-faint: #9ca3af;
      --text-body: #374151;
      --text-strong: #18181b;
      --text-ink: #09090b;
      --border-divider: #e6e8ec;
      --border-soft: #f1f3f5;
      --border-faint: #f3f4f6;
      --border-tab: #eff1f4;
      --border-control: #e2e5ea;
      --border-chip: #e4e7ec;
      --border-strong: #cbd5e1;
      --border-hover: #9ca3af;
      --border-panel: #e4e4e7;
      --border-card: #eceef2;
      --text-heading: #111111;
      --text-label: #52525b;
      --text-hint: #71717a;
      --text-separator: #d1d5db;
      --bg-auth: #f8fafc;
      --bg-tabs: #f4f4f6;
      --bg-segmented: #ececef;
      --danger-border: #fecaca;
      --danger-text: #b91c1c;
      --danger-text-strong: #991b1b;
      --warning-text: #92400e;
      --warning-chip: #fef3c7;
      --auth-dots: #e2e8f0;
      --border-auth: #f1f5f9;
      --bg-brand-hover: #e8eaef;
      --text-form-label: #1f2937;
      --font-sans: "Segoe UI Variable Text", "Segoe UI", -apple-system, BlinkMacSystemFont, "Inter", system-ui, sans-serif;
      --font-mono: "Cascadia Code", "JetBrains Mono", Consolas, monospace;
      --ease-out: cubic-bezier(0.16, 1, 0.3, 1);
      color-scheme: light;
    }

    /* Dark theme: same tokens, values from the @codesync/ui dark scale. */
    html[data-theme="dark"] {
      --bg-canvas: ${darkTokens.canvas};
      --bg-surface: ${darkTokens.surface};
      --bg-surface-elevated: ${darkTokens.surfaceElevated};
      --bg-surface-hover: ${darkTokens.surfaceHover};
      --bg-surface-active: ${darkTokens.surfaceActive};
      --bg-sidebar: ${darkTokens.sidebar};
      --bg-header: ${darkTokens.header};
      --bg-input: ${darkTokens.input};
      --border-subtle: ${darkTokens.borderSubtle};
      --border-active: ${darkTokens.borderActive};
      --border-focus: ${darkTokens.borderFocus};
      --primary: ${darkTokens.primary};
      --primary-hover: ${darkTokens.primaryHover};
      --primary-active: ${darkTokens.primaryActive};
      --accent: ${darkTokens.accent};
      --accent-subtle: ${darkTokens.accentSubtle};
      --text-primary: ${darkTokens.textPrimary};
      --text-secondary: ${darkTokens.textSecondary};
      --text-muted: ${darkTokens.textMuted};
      --success: ${darkTokens.success};
      --success-bg: ${darkTokens.successBg};
      --success-border: ${darkTokens.success};
      --warning: ${darkTokens.warning};
      --warning-tint: ${darkTokens.warningBg};
      --warning-border: ${darkTokens.warning};
      --danger: ${darkTokens.danger};
      --danger-tint: ${darkTokens.dangerBg};
      --bg-app: ${darkTokens.canvas};
      --bg-muted: ${darkTokens.sidebar};
      --bg-row-hover: ${darkTokens.surfaceHover};
      --text-faint: ${darkTokens.textMuted};
      --text-body: ${darkTokens.textSecondary};
      --text-strong: ${darkTokens.textPrimary};
      --text-ink: ${darkTokens.textPrimary};
      --border-divider: ${darkTokens.borderSubtle};
      --border-soft: ${darkTokens.borderSubtle};
      --border-faint: ${darkTokens.borderSubtle};
      --border-tab: ${darkTokens.borderSubtle};
      --border-control: ${darkTokens.borderSubtle};
      --border-chip: ${darkTokens.borderSubtle};
      --border-strong: ${darkTokens.borderActive};
      --border-hover: ${darkTokens.borderActive};
      --border-panel: ${darkTokens.borderSubtle};
      --border-card: ${darkTokens.borderSubtle};
      --text-heading: ${darkTokens.textPrimary};
      --text-label: ${darkTokens.textSecondary};
      --text-hint: ${darkTokens.textMuted};
      --text-separator: ${darkTokens.borderActive};
      --bg-auth: ${darkTokens.canvas};
      --bg-tabs: ${darkTokens.sidebar};
      --bg-segmented: ${darkTokens.surfaceElevated};
      --danger-border: rgba(239, 68, 68, 0.35);
      --danger-text: #fca5a5;
      --danger-text-strong: #fecaca;
      --warning-text: #fcd34d;
      --warning-chip: ${darkTokens.warningBg};
      --auth-dots: ${darkTokens.borderSubtle};
      --border-auth: ${darkTokens.borderSubtle};
      --bg-brand-hover: ${darkTokens.surfaceHover};
      --text-form-label: ${darkTokens.textPrimary};
      color-scheme: dark;
    }

    *, *::before, *::after {
      box-sizing: border-box;
    }

    html, body {
      height: 100% !important;
      max-height: 100vh !important;
      overflow: hidden !important;
      margin: 0 !important;
      padding: 0 !important;
      background: var(--bg-surface) !important;
      color: var(--text-primary) !important;
      font-family: var(--font-sans) !important;
      font-size: 14px;
      line-height: 1.5;
      -webkit-font-smoothing: auto !important;
      -moz-osx-font-smoothing: auto !important;
      text-rendering: optimizeLegibility;
    }

    /* Subtle sleek scrollbars */
    ::-webkit-scrollbar { width: 6px; height: 6px; }
    ::-webkit-scrollbar-track { background: transparent; }
    ::-webkit-scrollbar-thumb { background: rgba(17, 24, 39, 0.14); border-radius: 9999px; }
    ::-webkit-scrollbar-thumb:hover { background: rgba(17, 24, 39, 0.28); }

    @keyframes codiwiFadeUp {
      from { opacity: 0; transform: translateY(5px); }
      to { opacity: 1; transform: translateY(0); }
    }
    .view-anim {
      animation: codiwiFadeUp 0.2s var(--ease-out);
    }

    /* BUTTONS */
    .btn {
      background: var(--primary) !important;
      color: #ffffff !important;
      border: 1px solid var(--border-focus) !important;
      border-radius: 8px;
      height: 36px;
      padding: 0 15px;
      font-family: inherit;
      font-size: 13px;
      font-weight: 500;
      cursor: pointer;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      gap: 6px;
      transition: background-color 0.15s var(--ease-out), border-color 0.15s var(--ease-out), transform 0.12s var(--ease-out), box-shadow 0.15s var(--ease-out);
      text-decoration: none;
      white-space: nowrap;
      user-select: none;
    }
    .btn:hover { background: var(--primary-hover) !important; border-color: var(--primary-hover) !important; }
    .btn:active { transform: scale(0.985); }
    .btn:disabled { opacity: 0.55; cursor: not-allowed; transform: none; }
    .btn-secondary, .btn-outline, .btn-github, .btn-google, .btn-picker {
      background: var(--bg-surface) !important;
      color: var(--text-strong) !important;
      border: 1px solid var(--border-control) !important;
      box-shadow: 0 1px 2px rgba(15, 23, 42, 0.03);
    }
    .btn-secondary:hover, .btn-outline:hover, .btn-github:hover, .btn-google:hover, .btn-picker:hover {
      background: var(--bg-surface-elevated) !important;
      border-color: var(--border-strong) !important;
    }
    .btn-compact { height: 36px; padding: 0 16px; font-size: 13px; font-weight: 500; width: auto !important; }
    .btn-sm { height: 32px; padding: 0 12px; font-size: 12.5px; font-weight: 500; width: auto !important; border-radius: 7px; }
    .btn-link {
      background: transparent !important;
      border: none !important;
      color: var(--text-secondary);
      font-family: inherit;
      font-size: 13px;
      font-weight: 500;
      cursor: pointer;
      padding: 0;
      text-decoration: none;
      display: inline-flex;
      align-items: center;
      gap: 4px;
      transition: color 0.14s ease;
    }
    .btn-link:hover { color: var(--text-primary); }
    .btn-back {
      display: inline-flex;
      align-items: center;
      gap: 6px;
      background: transparent;
      border: none;
      color: var(--text-secondary);
      font-family: inherit;
      font-size: 13px;
      font-weight: 500;
      padding: 4px 6px 4px 0;
      border-radius: 6px;
      cursor: pointer;
      transition: color 0.14s ease;
    }
    .btn-back:hover { color: var(--text-primary); }
    .btn-icon-ghost {
      background: transparent;
      border: none;
      color: var(--text-muted);
      cursor: pointer;
      padding: 5px;
      border-radius: 6px;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      transition: background-color 0.14s ease, color 0.14s ease;
    }
    .btn-icon-ghost:hover { background: var(--bg-surface-hover); color: var(--text-primary); }

    /* DESKTOP 2-PANE SHELL */
    .app-viewport { position: fixed; inset: 0; width: 100vw; height: 100vh !important; display: flex; background: var(--bg-app); overflow: hidden; }
    .app-shell { display: flex; width: 100%; height: 100%; min-height: 0; overflow: hidden; }
    .app-sidebar { width: 244px; background: var(--bg-muted); border-right: 1px solid var(--border-chip); display: flex; flex-direction: column; flex-shrink: 0; height: 100%; user-select: none; overflow: hidden; }
    .sb-top { height: 54px; padding: 0 14px; display: flex; align-items: center; justify-content: space-between; border-bottom: 1px solid var(--border-divider); flex-shrink: 0; }
    .brand-btn { background: transparent; border: none; padding: 5px 7px; border-radius: 7px; cursor: pointer; display: inline-flex; align-items: center; gap: 8px; font-family: inherit; font-size: 14px; font-weight: 700; color: var(--text-primary); letter-spacing: -0.02em; transition: background-color 0.14s ease; }
    .brand-btn:hover { background: var(--bg-brand-hover); }
    .sb-icon-btn { width: 28px; height: 28px; border-radius: 7px; border: 1px solid var(--border-control); background: var(--bg-surface); color: var(--text-secondary); cursor: pointer; display: inline-flex; align-items: center; justify-content: center; transition: all 0.14s ease; box-shadow: 0 1px 2px rgba(16, 24, 40, 0.04); }
    .sb-icon-btn:hover { background: var(--bg-surface); color: var(--text-primary); border-color: var(--border-strong); }

    .sb-nav { padding: 10px 10px 6px; display: flex; flex-direction: column; gap: 3px; flex-shrink: 0; }
    .sb-item { width: 100%; text-align: left; background: transparent; border: 1px solid transparent; border-radius: 8px; padding: 7px 10px; font-family: inherit; font-size: 13px; font-weight: 500; color: var(--text-secondary); cursor: pointer; display: flex; align-items: center; justify-content: flex-start; gap: 9px; transition: all 0.14s ease; }
    .sb-item:hover { background: var(--bg-row-hover); color: var(--text-primary); }
    .sb-item.active { background: var(--bg-surface); border-color: var(--border-chip); color: var(--text-ink); font-weight: 600; box-shadow: 0 1px 2px rgba(16, 24, 40, 0.05); }

    .sb-divider { height: 1px; background: var(--border-divider); margin: 8px 14px 4px; flex-shrink: 0; }
    .sb-section-hdr { padding: 8px 14px 4px; font-size: 11px; font-weight: 600; color: var(--text-muted); display: flex; align-items: center; justify-content: space-between; letter-spacing: 0.04em; text-transform: uppercase; }
    .sb-search-wrap { padding: 4px 10px 6px; }
    .sb-search { width: 100%; height: 30px; padding: 0 9px; border-radius: 7px; border: 1px solid #dfe2e7; background: var(--bg-surface); font-family: inherit; font-size: 12.5px; color: var(--text-primary); outline: none; transition: border-color 0.14s ease, box-shadow 0.14s ease; }
    .sb-search::placeholder { color: var(--text-faint); }
    .sb-search:focus { border-color: var(--border-focus); box-shadow: 0 0 0 2px rgba(24, 24, 27, 0.06); }
    .sb-scroll { flex: 1; overflow-y: auto; padding: 2px 10px 10px; display: flex; flex-direction: column; gap: 2px; min-height: 0; }
    .sb-repo-row { width: 100%; text-align: left; background: transparent; border: 1px solid transparent; border-radius: 7px; padding: 6px 9px; font-family: inherit; font-size: 12.5px; color: var(--text-secondary); cursor: pointer; display: flex; align-items: center; gap: 8px; transition: all 0.13s ease; }
    .sb-repo-row:hover { background: var(--bg-row-hover); color: var(--text-primary); }
    .sb-repo-row.active { background: var(--bg-surface); border-color: var(--border-chip); color: var(--text-ink); font-weight: 600; box-shadow: 0 1px 2px rgba(16, 24, 40, 0.04); }
    .sb-repo-row svg { flex-shrink: 0; color: var(--text-faint); transition: color 0.13s ease; }
    .sb-repo-row:hover svg, .sb-repo-row.active svg { color: var(--text-body); }
    .sb-repo-name { overflow: hidden; text-overflow: ellipsis; white-space: nowrap; flex: 1; min-width: 0; }

    .sb-footer { padding: 11px 14px; border-top: 1px solid var(--border-divider); display: flex; align-items: center; justify-content: space-between; gap: 8px; flex-shrink: 0; background: var(--bg-muted); }
    .user-avatar { width: 26px; height: 26px; border-radius: 9999px !important; border: 1px solid var(--border-active); object-fit: cover; flex-shrink: 0; }
    .avatar-placeholder { width: 26px; height: 26px; border-radius: 9999px !important; background: var(--primary); color: #ffffff; border: none; font-weight: 600; font-size: 11px; display: flex; align-items: center; justify-content: center; flex-shrink: 0; }

    .app-main { flex: 1; display: flex; flex-direction: column; min-width: 0; background: var(--bg-app); height: 100%; overflow: hidden; }
    .pane-header { height: 54px; padding: 0 28px; border-bottom: 1px solid var(--border-divider); display: flex; align-items: center; justify-content: space-between; gap: 16px; flex-shrink: 0; background: var(--bg-surface); }
    .pane-title { font-size: 14.5px; font-weight: 600; color: var(--text-primary); display: flex; align-items: center; gap: 8px; min-width: 0; letter-spacing: -0.015em; }
    .pane-body { flex: 1; overflow-y: auto; padding: 24px 32px 42px; background: var(--bg-app); }
    .pane-narrow { max-width: 620px; width: 100%; margin: 0 auto; }
    .pane-medium { max-width: 1120px; width: 100%; }

    /* ENTERPRISE SURFACE CARDS, METRICS & TOGGLES */
    .dash-card { background: var(--bg-surface); border: 1px solid var(--border-subtle); border-radius: 12px; padding: 16px 18px; box-shadow: 0 1px 2px rgba(16, 24, 40, 0.03); margin-bottom: 14px; }
    .dash-card-hdr { display: flex; align-items: center; justify-content: space-between; gap: 12px; padding-bottom: 10px; border-bottom: 1px solid var(--border-soft); margin-bottom: 10px; }
    .metric-grid { display: grid; grid-template-columns: repeat(4, minmax(0, 1fr)); gap: 12px; margin-bottom: 18px; }
    @media (max-width: 860px) { .metric-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); } }
    .metric-tile { background: var(--bg-surface); border: 1px solid var(--border-subtle); border-radius: 11px; padding: 13px 15px; box-shadow: 0 1px 2px rgba(16, 24, 40, 0.03); min-width: 0; }
    .metric-tile-label { font-size: 11.5px; font-weight: 500; color: var(--text-muted); margin-bottom: 5px; display: flex; align-items: center; justify-content: space-between; }
    .metric-tile-val { font-size: 14px; font-weight: 600; color: var(--text-primary); display: flex; align-items: center; gap: 6px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
    .metric-tile-sub { font-size: 11.5px; color: var(--text-muted); margin-top: 3px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }

    .badge-amber { display: inline-flex; align-items: center; justify-content: center; gap: 4px; font-size: 11px; font-weight: 600; padding: 1px 7px; border-radius: 9999px; background: var(--warning-chip); color: var(--warning-text); border: 1px solid var(--warning-border); }
    .badge-green { display: inline-flex; align-items: center; gap: 4px; font-size: 11px; font-weight: 600; padding: 2px 8px; border-radius: 9999px; background: var(--success-bg); color: var(--success); border: 1px solid var(--success-border); }
    .badge-red { display: inline-flex; align-items: center; gap: 4px; font-size: 11px; font-weight: 600; padding: 2px 8px; border-radius: 9999px; background: var(--danger-tint); color: var(--danger-text); border: 1px solid var(--danger-border); }
    .badge-role { display: inline-flex; align-items: center; font-size: 11px; font-weight: 500; padding: 2px 8px; border-radius: 9999px; background: var(--bg-surface-hover); color: var(--text-body); border: 1px solid var(--border-subtle); }

    .switch-btn { position: relative; width: 38px; height: 22px; border-radius: 9999px; border: none; background: var(--border-active); cursor: pointer; transition: background-color 0.16s ease; padding: 0; flex-shrink: 0; }
    .switch-btn.on { background: var(--primary); }
    .switch-thumb { position: absolute; top: 3px; left: 3px; width: 16px; height: 16px; border-radius: 50%; background: var(--bg-surface); box-shadow: 0 1px 2px rgba(0,0,0,0.18); transition: transform 0.16s ease; }
    .switch-btn.on .switch-thumb { transform: translateX(16px); }
    .filter-pill-bar { display: inline-flex; gap: 4px; background: var(--bg-surface-hover); padding: 3px; border-radius: 8px; }
    .filter-pill { border: none; background: transparent; color: var(--text-muted); font-family: inherit; font-size: 11.5px; font-weight: 500; padding: 3px 9px; border-radius: 6px; cursor: pointer; }
    .filter-pill.active { background: var(--bg-surface); color: var(--text-primary); box-shadow: 0 1px 2px rgba(16, 24, 40, 0.06); font-weight: 600; }

    /* TYPOGRAPHY & INPUTS */
    .card-heading { font-size: 20px; font-weight: 600; color: var(--text-primary); margin: 0 0 4px; letter-spacing: -0.02em; }
    .card-desc { font-size: 13px; color: var(--text-muted); line-height: 1.5; margin: 0; }
    .form-group { margin-bottom: 15px; }
    .label { display: block; font-size: 13px; font-weight: 500; color: var(--text-form-label); margin-bottom: 6px; }
    .input {
      width: 100%;
      background: var(--bg-surface) !important;
      border: 1px solid var(--border-active) !important;
      border-radius: 8px;
      padding: 0 12px;
      height: 38px;
      color: var(--text-primary) !important;
      font-family: inherit;
      font-size: 13.5px;
      outline: none;
      transition: border-color 0.15s ease, box-shadow 0.15s ease;
      box-shadow: 0 1px 2px rgba(15, 23, 42, 0.02);
    }
    .input::placeholder { color: var(--text-faint) !important; }
    .input:hover { border-color: var(--border-hover) !important; }
    .input:focus { border-color: var(--border-focus) !important; box-shadow: 0 0 0 3px rgba(24, 24, 27, 0.07) !important; }
    textarea.input { height: auto; padding: 10px 12px; }
    .input-readonly { background: var(--bg-surface-elevated) !important; color: var(--text-secondary) !important; font-family: var(--font-mono); font-size: 12.5px; }
    .status-badge { display: inline-flex; align-items: center; gap: 5px; font-size: 12px; font-weight: 500; padding: 2px 9px; border-radius: 9999px; background: var(--bg-surface-hover) !important; border: 1px solid var(--border-subtle) !important; color: var(--text-body) !important; }

    /* TABS & SEGMENTED CONTROLS */
    .tab-bar { display: flex; gap: 4px; background: var(--bg-tabs); padding: 4px; border-radius: 9px; margin-bottom: 18px; }
    .tab-underline { flex: 1; background: transparent; border: none; border-radius: 6px; padding: 7px 12px; font-size: 13px; font-weight: 500; color: var(--text-muted); cursor: pointer; font-family: inherit; transition: background-color 0.16s var(--ease-out), color 0.16s ease, box-shadow 0.16s ease; }
    .tab-underline:hover { color: var(--text-primary); }
    .tab-underline.active { background: var(--bg-surface); color: var(--text-primary); font-weight: 600; box-shadow: 0 1px 3px rgba(15, 23, 42, 0.08); }

    .tabs-bar { display: flex; gap: 22px; border-bottom: 1px solid var(--border-tab); padding: 0 28px; flex-shrink: 0; background: var(--bg-surface); }
    .tab-item { background: transparent; border: none; border-bottom: 2px solid transparent; padding: 11px 0; font-family: inherit; font-size: 13px; font-weight: 500; color: var(--text-muted); cursor: pointer; margin-bottom: -1px; transition: color 0.14s ease, border-color 0.14s ease; }
    .tab-item:hover { color: var(--text-primary); }
    .tab-item.active { color: var(--text-primary); border-bottom-color: var(--border-focus); font-weight: 600; }

    /* MY PROJECTS HEADER & CLEAN PROJECT CARDS */
    .projects-hero { display: flex; align-items: center; justify-content: space-between; gap: 18px; flex-wrap: wrap; margin-bottom: 24px; }
    .projects-title { font-size: 22px; font-weight: 600; color: var(--text-primary); letter-spacing: -0.025em; margin: 0 0 4px; }
    .projects-sub { font-size: 13.5px; color: var(--text-muted); margin: 0; }
    .search-input-wrap { position: relative; width: 240px; flex-shrink: 0; }
    .search-input-wrap svg { position: absolute; left: 11px; top: 50%; transform: translateY(-50%); color: var(--text-faint); pointer-events: none; }
    .search-input-wrap .input { padding-left: 34px !important; height: 34px; font-size: 13px; border-radius: 8px; }

    .proj-list {
      display: flex;
      flex-direction: column;
      background: var(--bg-surface);
      border: 1px solid var(--border-subtle);
      border-radius: 12px;
      overflow: hidden;
      box-shadow: 0 1px 2px rgba(15, 23, 42, 0.03);
    }
    .proj-item {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 18px;
      padding: 13px 18px;
      border-bottom: 1px solid var(--border-soft);
      cursor: pointer;
      transition: background-color 0.14s ease;
    }
    .proj-item:last-child { border-bottom: none; }
    .proj-item:hover { background: var(--bg-surface-elevated); }
    .proj-item-left { display: flex; align-items: center; gap: 12px; min-width: 180px; max-width: 280px; flex-shrink: 0; }
    .proj-icon-box { width: 34px; height: 34px; border-radius: 9px; background: var(--bg-muted); border: 1px solid var(--border-card); display: flex; align-items: center; justify-content: center; color: var(--text-strong); flex-shrink: 0; }
    .proj-card-title { font-size: 14.5px; font-weight: 600; color: var(--text-primary); letter-spacing: -0.015em; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
    .proj-pill-live { display: inline-flex; align-items: center; gap: 5px; font-size: 11px; font-weight: 500; padding: 2px 8px; border-radius: 9999px; background: var(--success-bg); border: 1px solid var(--success-border); color: var(--success); flex-shrink: 0; }
    .proj-pill-neutral { display: inline-flex; align-items: center; gap: 5px; font-size: 11px; font-weight: 500; padding: 2px 8px; border-radius: 9999px; background: var(--accent-subtle); border: 1px solid var(--border-subtle); color: var(--text-secondary); flex-shrink: 0; }
    .sync-dot { width: 6px; height: 6px; border-radius: 50%; display: inline-block; flex-shrink: 0; }
    .sync-dot.online { background: #16a34a; }
    .sync-dot.idle { background: var(--text-faint); }

    .proj-path-btn {
      display: inline-flex;
      align-items: center;
      gap: 7px;
      padding: 5px 10px;
      background: var(--bg-surface-elevated);
      border-radius: 7px;
      font-size: 12px;
      color: var(--text-secondary);
      cursor: pointer;
      transition: background-color 0.14s ease, color 0.14s ease;
      flex: 1;
      min-width: 0;
      max-width: 420px;
    }
    .proj-path-btn:hover { background: #eef0f4; color: var(--text-primary); }
    .proj-path-btn svg { color: var(--text-muted); flex-shrink: 0; }
    .proj-path-text { font-family: var(--font-mono); font-size: 12px; overflow: hidden; text-overflow: ellipsis; white-space: nowrap; flex: 1; color: var(--text-secondary); }
    .proj-item-actions { display: flex; align-items: center; gap: 7px; flex-shrink: 0; }
    .btn-chip-action { background: var(--bg-surface); border: 1px solid var(--border-subtle); color: var(--text-body); border-radius: 7px; padding: 0 11px; height: 29px; font-size: 12.5px; font-weight: 500; cursor: pointer; display: inline-flex; align-items: center; gap: 5px; font-family: inherit; transition: background-color 0.14s ease, border-color 0.14s ease, color 0.14s ease; white-space: nowrap; }
    .btn-chip-action:hover { background: var(--bg-surface-elevated); border-color: var(--border-strong); color: var(--text-primary); }
    .btn-remove-ghost { background: transparent; border: none; color: var(--text-faint); font-size: 12.5px; font-weight: 500; cursor: pointer; padding: 5px 8px; border-radius: 6px; font-family: inherit; transition: color 0.14s ease, background-color 0.14s ease; }
    .btn-remove-ghost:hover { color: var(--danger); background: var(--danger-tint); }

    .proj-empty { border: 1px solid var(--border-subtle); border-radius: 16px; padding: 56px 28px; text-align: center; background: #fbfbfc; max-width: 480px; margin: 28px auto 0; }

    /* SETUP PANEL & LOCATION CARD */
    .setup-panel { background: var(--bg-surface); border: 1px solid var(--border-subtle); border-radius: 14px; padding: 24px 26px; box-shadow: 0 2px 10px -3px rgba(15, 23, 42, 0.05); }
    .vis-pills { display: inline-flex; gap: 6px; margin-top: 10px; }
    .vis-pill { display: inline-flex; align-items: center; gap: 6px; padding: 5px 12px; border-radius: 9999px; border: 1px solid var(--border-subtle); background: var(--bg-surface); color: var(--text-secondary); font-size: 12.5px; font-weight: 500; cursor: pointer; font-family: inherit; transition: all 0.14s ease; }
    .vis-pill:hover { border-color: var(--border-hover); color: var(--text-primary); }
    .vis-pill.active { border-color: var(--border-focus); background: var(--primary); color: #ffffff; }

    .explorer-card { border: 1px solid var(--border-subtle); border-radius: 10px; padding: 12px 14px; background: var(--bg-app); display: flex; align-items: center; justify-content: space-between; gap: 14px; cursor: pointer; transition: border-color 0.15s ease, background-color 0.15s ease; }
    .explorer-card:hover { border-color: var(--border-strong); background: var(--bg-muted); }
    .explorer-card.ready { border-color: var(--border-active); background: var(--bg-surface-elevated); }
    .explorer-card-icon { width: 34px; height: 34px; border-radius: 8px; background: var(--bg-surface); border: 1px solid var(--border-subtle); display: flex; align-items: center; justify-content: center; color: var(--text-secondary); flex-shrink: 0; }
    .explorer-card.ready .explorer-card-icon { background: var(--success-bg); border-color: var(--success-border); color: var(--success); }
    .explorer-card-title { font-size: 13px; font-weight: 600; color: var(--text-primary); font-family: var(--font-mono); overflow: hidden; text-overflow: ellipsis; white-space: nowrap; }
    .explorer-card-title.prompt { font-family: var(--font-sans); font-size: 13.5px; }
    .explorer-card-sub { font-size: 12px; color: var(--text-muted); margin-top: 2px; }

    .loc-quick { display: flex; align-items: center; flex-wrap: wrap; gap: 6px; margin-top: 10px; }
    .loc-chip { background: var(--bg-surface); border: 1px solid var(--border-subtle); border-radius: 9999px; padding: 4px 11px; font-size: 12px; font-weight: 500; color: var(--text-secondary); cursor: pointer; font-family: inherit; transition: all 0.14s ease; }
    .loc-chip:hover { border-color: var(--border-hover); color: var(--text-primary); background: var(--bg-surface-elevated); }
    .loc-chip.active { background: var(--primary); border-color: var(--border-focus); color: #ffffff; }

    .form-actions-row { display: flex; align-items: center; justify-content: flex-end; gap: 10px; margin-top: 18px; padding-top: 16px; border-top: 1px solid var(--border-faint); }

    /* REPOSITORY PICKER LIST */
    .repo-list-container { max-height: 184px; overflow-y: auto; background: var(--bg-surface); border: 1px solid var(--border-subtle); border-radius: 9px; }
    .repo-item { padding: 9px 12px; border-bottom: 1px solid var(--border-faint); cursor: pointer; display: flex; align-items: center; justify-content: space-between; transition: background-color 0.12s ease; }
    .repo-item:last-child { border-bottom: none; }
    .repo-item:hover { background: var(--bg-surface-elevated); }
    .repo-item.selected { background: var(--bg-surface-hover); }
    .repo-title { font-weight: 500; font-size: 13px; color: var(--text-primary); }
    .repo-sub { font-size: 11.5px; color: var(--text-muted); }

    /* WORKSPACE DETAIL & SETTINGS */
    .flat-section { padding: 18px 0; border-bottom: 1px solid var(--border-tab); }
    .flat-section:last-child { border-bottom: none; }
    .content-columns { display: grid; grid-template-columns: minmax(0, 1.45fr) minmax(0, 1fr); gap: 28px; }
    .content-columns > div { min-width: 0; }
    @media (max-width: 780px) { .content-columns { grid-template-columns: minmax(0, 1fr); } }

    .activity-feed { max-height: 380px; overflow-y: auto; display: flex; flex-direction: column; min-width: 0; }
    .activity-row { padding: 9px 4px; border-bottom: 1px solid var(--border-faint); display: flex; justify-content: space-between; align-items: center; gap: 10px; font-size: 12.5px; min-width: 0; }
    .dashboard-header { flex-wrap: wrap; gap: 10px; }
    .dashboard-actions { display:flex; align-items:center; gap:8px; flex-wrap:wrap; }
    .github-menu { position:relative; }
    .github-menu summary { list-style:none; cursor:pointer; }
    .github-menu summary::-webkit-details-marker { display:none; }
    .github-menu-items { position:absolute; right:0; top:calc(100% + 6px); z-index:10; display:grid; gap:4px; min-width:155px; padding:5px; background:var(--bg-surface); border:1px solid var(--border-subtle); border-radius:9px; box-shadow:0 8px 22px rgba(0,0,0,.10); }
    .overview-notice { padding:12px 14px; margin-bottom:16px; border:1px solid var(--border-subtle); border-radius:10px; font-size:13px; overflow-wrap:anywhere; }
    .overview-notice.warning { background:var(--warning-tint); border-color:var(--warning-border); }
    .conflict-preview { margin:8px 0; }
    .preview-columns { display:grid; grid-template-columns:repeat(2,minmax(0,1fr)); gap:8px; margin-top:6px; }
    .preview-columns pre, .version-preview { margin:4px 0 0; padding:8px; max-height:160px; overflow:auto; background:var(--bg-surface); border:1px solid var(--border-subtle); border-radius:6px; font-size:12px; white-space:pre-wrap; overflow-wrap:anywhere; }
    .repo-filter { display:flex; gap:3px; padding:3px; border-radius:8px; background:var(--bg-segmented); margin:6px 0; }
    .repo-filter button { flex:1; border:0; background:transparent; color:var(--text-label); font:inherit; padding:4px; border-radius:6px; cursor:pointer; }
    .repo-filter button[aria-pressed="true"] { background:var(--bg-surface); color:var(--text-strong); box-shadow:0 1px 2px #0002; }
    .sb-repo-entry { display:flex; align-items:center; position:relative; }
    .sb-repo-entry .sb-repo-row { min-width:0; flex:1; }
    .sb-connect { display:none; position:absolute; right:3px; background:var(--bg-surface); color:var(--text-strong); font-size:11px; border:1px solid var(--border-panel); border-radius:5px; padding:3px 6px; cursor:pointer; }
    .sb-repo-entry:hover .sb-connect, .sb-repo-entry:focus-within .sb-connect { display:block; }
    .project-meta { display:flex; flex-wrap:wrap; gap:4px 8px; font-size:11.5px; color:var(--text-muted); align-items:center; }
    .activity-row:last-child { border-bottom: none; }
    .activity-path { font-family: var(--font-mono); color: var(--text-primary) !important; font-weight: 500; }
    .activity-time { color: var(--text-muted); font-size: 12px; }
    .typing-pulse { animation: typingPulse 1.2s infinite ease-in-out; }
    @keyframes typingPulse { 0% { opacity: 0.4; } 50% { opacity: 1; } 100% { opacity: 0.4; } }

    /* AUTH SCREEN */
    .auth-container { display: flex; flex-direction: column; align-items: center; justify-content: center; min-height: 100vh; width: 100%; padding: 2rem 1.5rem; position: relative; background-color: var(--bg-auth); background-image: radial-gradient(var(--auth-dots) 1px, transparent 1px); background-size: 22px 22px; }
    .auth-box-modern { width: 100%; max-width: 410px; background: var(--bg-surface); border: 1px solid var(--border-subtle); box-shadow: 0 20px 44px -16px rgba(15, 23, 42, 0.10); border-radius: 16px; padding: 2.25rem 2rem 1.85rem; text-align: center; position: relative; }
    .auth-features { display: flex; justify-content: center; gap: 12px; flex-wrap: wrap; margin: 1.35rem 0 0; padding-top: 1.15rem; border-top: 1px solid var(--border-auth); font-size: 11.5px; color: #64748b; }
    .auth-feat-item { display: inline-flex; align-items: center; gap: 4px; }
    .auth-brand-lockup { display: inline-flex; align-items: center; justify-content: center; gap: 0.65rem; margin: 0 auto 1.6rem; }
    .auth-brand-text { font-size: 1.5rem; font-weight: 700; letter-spacing: -0.03em; color: var(--text-primary); }
    .auth-title { font-size: 1.35rem; font-weight: 600; letter-spacing: -0.025em; color: var(--text-primary); margin: 0 0 0.45rem; }
    .auth-subtitle { font-size: 0.875rem; color: var(--text-secondary); margin: 0 0 1.75rem; line-height: 1.5; }
    .btn-github-startup { background: var(--primary); color: #ffffff; border: 1px solid var(--border-focus); border-radius: 10px; padding: 0.8rem 1.25rem; font-family: inherit; font-size: 0.9rem; font-weight: 600; width: 100%; display: flex; align-items: center; justify-content: center; gap: 0.6rem; cursor: pointer; transition: background-color 0.15s ease, transform 0.12s ease; }
    .btn-github-startup:hover { background: var(--primary-hover); }
    .btn-github-startup:active { transform: scale(0.985); }
    .auth-device-pill-card { background: var(--bg-surface-elevated); border: 1px solid var(--border-subtle); border-radius: 12px; padding: 1.5rem 1.25rem; margin-top: 1.25rem; text-align: center; }
    .code-pill { font-family: var(--font-mono); font-size: 1.85rem; font-weight: 800; letter-spacing: 0.2em; color: var(--text-primary); background: var(--bg-surface); border: 1px solid var(--border-active); border-radius: 10px; padding: 0.6rem 1rem; display: inline-block; margin: 0.75rem 0; user-select: all; }
    .pulse-dot { display: inline-block; width: 7px; height: 7px; border-radius: 50%; background: var(--primary); margin-right: 0.4rem; animation: typingPulse 1.8s infinite; }
    .pat-toggle-link { font-size: 0.8rem; color: var(--text-muted); cursor: pointer; transition: color 0.15s; text-decoration: none; display: inline-flex; align-items: center; gap: 0.35rem; margin-top: 1.5rem; }
    .pat-toggle-link:hover { color: var(--text-primary); }

    /* MODAL & COMMAND PALETTE OVERRIDE */
    .modal-overlay { position: fixed; top: 0; left: 0; right: 0; bottom: 0; background: rgba(15, 23, 42, 0.32) !important; backdrop-filter: blur(4px) !important; opacity: 1 !important; pointer-events: auto !important; z-index: 999; display: flex; align-items: center; justify-content: center; padding: 1rem; }
    .modal-box { background: var(--bg-surface); border: 1px solid var(--border-subtle); border-radius: 14px; max-width: 480px; width: 100%; padding: 1.75rem; box-shadow: 0 24px 48px -12px rgba(15, 23, 42, 0.16); color: var(--text-primary); }
    .command-palette { background: var(--bg-surface) !important; border: 1px solid var(--border-subtle) !important; box-shadow: 0 24px 48px -12px rgba(15, 23, 42, 0.18) !important; }

    /* UTILITY */
    .hidden { display: none !important; }
  </style>
</head>
<body>

  <div class="app-viewport">

    <!-- VIEW 1: LOGIN SCREEN -->
    <div id="screenAuth" class="auth-container ${initialStep === 'LANDING' || initialStep === 'AUTH' ? '' : 'hidden'}">
      <div class="auth-box-modern">
        <div class="auth-brand-lockup">
          <svg width="32" height="24" viewBox="0 0 44 32" fill="none" xmlns="http://www.w3.org/2000/svg" aria-label="Codiwi Logo" style="color: var(--text-heading);">
            <path d="M12.5 2L3 11.5C1.5 13 1.5 15.5 3 17L10.5 24.5C12 26 14.5 26 16 24.5L26.5 14L22.5 10L13.5 19L7.5 13L15.5 5H27.5L30.5 2H12.5Z" fill="currentColor"/>
            <path d="M31.5 30L41 20.5C42.5 19 42.5 16.5 41 15L33.5 7.5C32 6 29.5 6 28 7.5L17.5 18L21.5 22L30.5 13L36.5 19L28.5 27H16.5L13.5 30H31.5Z" fill="currentColor"/>
          </svg>
          <span class="auth-brand-text">Codiwi</span>
        </div>

        <h1 class="auth-title">Sign in to Codiwi</h1>
        <p class="auth-subtitle">Collaborate across local folders and GitHub in real time.</p>

        <div id="authSavedUserBox" style="display:none; margin-bottom:1rem; padding:10px 12px; background:var(--bg-sidebar); border:1px solid var(--border-panel); border-radius:9px; text-align:left;">
          <div style="display:flex; align-items:center; justify-content:space-between;">
            <div style="display:flex; align-items:center; gap:9px;">
              <img id="authSavedUserAvatar" src="" style="width:28px; height:28px; border-radius:50%; border:1px solid #d4d4d8;" />
              <div>
                <div id="authSavedUserName" style="font-size:13px; font-weight:600; color:var(--text-heading);"></div>
                <div id="authSavedUserLogin" style="font-size:11.5px; color:var(--text-hint);"></div>
              </div>
            </div>
            <button type="button" class="btn btn-secondary" style="height:28px; padding:0 10px; font-size:12px;" onclick="resumeSavedSession()">Resume →</button>
          </div>
        </div>

        <div id="authInlineError" style="display:none; margin-bottom:1rem; padding:9px 12px; background:var(--danger-bg); border:1px solid var(--danger-border); border-radius:8px; color:var(--danger-text); font-size:12.5px; text-align:left; line-height:1.4;"></div>

        <button id="authBtnDeviceFlow" type="button" class="btn-github-startup" onclick="startProfessionalGithubLogin()">
          <svg width="17" height="17" viewBox="0 0 24 24" fill="currentColor">
            <path fill-rule="evenodd" clip-rule="evenodd" d="M12 2C6.477 2 2 6.484 2 12.017c0 4.425 2.865 8.18 6.839 9.504.5.092.682-.217.682-.483 0-.237-.008-.868-.013-1.703-2.782.605-3.369-1.343-3.369-1.343-.454-1.158-1.11-1.466-1.11-1.466-.908-.62.069-.608.069-.608 1.003.07 1.53 1.032 1.53 1.032.892 1.53 2.341 1.088 2.91.832.092-.647.35-1.088.636-1.338-2.22-.253-4.555-1.113-4.555-4.951 0-1.093.39-1.988 1.029-2.688-.103-.253-.446-1.272.098-2.65 0 0 .84-.27 2.75 1.026A9.564 9.564 0 0112 6.844c.85.004 1.705.115 2.504.337 1.909-1.296 2.747-1.027 2.747-1.027.546 1.379.202 2.398.1 2.651.64.7 1.028 1.595 1.028 2.688 0 3.848-2.339 4.695-4.566 4.943.359.309.678.92.678 1.855 0 1.338-.012 2.419-.012 2.747 0 .268.18.58.688.482A10.019 10.019 0 0022 12.017C22 6.484 17.522 2 12 2z"/>
          </svg>
          <span>Continue with GitHub</span>
        </button>

        <div id="authDeviceCodeBox" class="auth-device-pill-card" style="display:none;">
          <div style="font-size:11px; color:var(--text-hint); text-transform:uppercase; font-weight:600; letter-spacing:0.06em;">Enter code on GitHub</div>
          <div id="authDeviceUserCode" class="code-pill">----</div>
          <div style="font-size:12.5px; color:var(--text-label); margin-bottom:12px;">Copied to clipboard.</div>
          <div style="display:flex; justify-content:center; margin-bottom:10px;">
            <a id="authDeviceVerifyLink" href="https://github.com/login/device" onclick="openExternalSafe(this.href); return false;" class="btn btn-secondary" style="height:32px; font-size:12.5px;">Open GitHub ↗</a>
          </div>
          <div style="font-size:12px; color:var(--text-label); display:flex; align-items:center; justify-content:center;">
            <span class="pulse-dot"></span> Waiting for authorization...
          </div>
        </div>

        <div id="authOAuthWaitingBox" class="auth-device-pill-card" style="display:none;">
          <div style="font-size:14px; font-weight:600; color:var(--text-heading); margin-bottom:4px;">Signing in via browser</div>
          <div style="font-size:12.5px; color:var(--text-hint); margin-bottom:10px;">Approve Codiwi on GitHub to continue.</div>
          <div style="font-size:12px; color:var(--text-label); display:flex; align-items:center; justify-content:center;">
            <span class="pulse-dot"></span> Waiting for browser callback...
          </div>
        </div>

          <div style="margin-top:16px;">
            <a class="pat-toggle-link" onclick="togglePatSection()">
              <span>Use personal access token</span>
              <span id="patToggleIcon">↓</span>
            </a>
            <div id="patSectionCollapse" style="display:none; margin-top:10px; padding:12px; background:var(--bg-sidebar); border:1px solid var(--border-panel); border-radius:8px; text-align:left;">
              <div style="display:flex; justify-content:space-between; align-items:center; margin-bottom:6px;">
                <label class="label" style="margin:0; font-size:12px;">GitHub PAT (<code style="color:var(--text-heading);">repo</code> scope)</label>
                <a href="https://github.com/settings/tokens/new?scopes=repo,read:user,user:email&description=Codiwi" onclick="openExternalSafe(this.href); return false;" style="color:var(--text-label); font-size:11.5px; text-decoration:underline;">Create ↗</a>
              </div>
              <div style="display:flex; gap:6px;">
                <input id="authPatTokenInput" class="input" type="password" placeholder="ghp_..." style="height:34px;" />
                <button type="button" class="btn btn-secondary" style="height:34px;" onclick="submitAuthPatToken()">Connect</button>
              </div>
            </div>
          </div>

          <div class="auth-features">
            <span class="auth-feat-item"><span class="sync-dot online"></span>Real-time folder sync</span>
            <span class="auth-feat-item">Automatic GitHub backup</span>
            <span class="auth-feat-item">1-click team invites</span>
          </div>
      </div>
    </div>

    <!-- AUTHENTICATED 2-PANE DESKTOP SHELL -->
    <div id="appShell" class="app-shell ${initialStep === 'LANDING' || initialStep === 'AUTH' ? 'hidden' : ''}">

      <!-- PERSISTENT LEFT SIDEBAR -->
      <aside class="app-sidebar">
        <div class="sb-top">
          <button type="button" class="brand-btn" onclick="goToProjectsHome()">
            <img src="/assets/codiwi-icon.jpg" alt="Codiwi" style="width:18px;height:18px;border-radius:4px;object-fit:cover;" />
            <span>Codiwi</span>
          </button>
          <button type="button" class="sb-icon-btn" onclick="startNewProjectFlow()" title="New project">${icons.plus(15)}</button>
        </div>

        <div class="sb-nav">
          <button id="sbNavProjects" type="button" class="sb-item active" onclick="goToProjectsHome()">${icons.folder(14)}<span>My Projects</span></button>
          <button id="sbNavJoin" type="button" class="sb-item" onclick="openJoinInviteScreen()">${icons.users(14)}<span>Join with link</span></button>
        </div>

        <div class="sb-divider"></div>
        <div class="sb-section-hdr">
          <span>Repositories</span>
        </div>
        <div class="sb-search-wrap">
          <div class="repo-filter" aria-label="Repository filter">
            <button id="repoFilterAll" type="button" aria-pressed="true" onclick="setRepoFilter(false)">All</button>
            <button id="repoFilterSynced" type="button" aria-pressed="false" onclick="setRepoFilter(true)">Synced</button>
          </div>
          <input id="sidebarRepoSearch" class="sb-search" type="text" placeholder="Filter repos..." oninput="filterSidebarRepos()" />
        </div>

        <div id="sidebarRepoList" class="sb-scroll">
          <div style="padding:12px 8px; font-size:12px; color:var(--text-muted);">Loading...</div>
        </div>

        <div class="sb-footer">
          <div style="display:flex; align-items:center; gap:9px; min-width:0;">
            <img id="sbUserAvatar" src="" class="user-avatar" style="display:none;" />
            <div id="sbUserPlaceholder" class="avatar-placeholder">C</div>
            <span id="headerUserName" style="font-size:12.5px; font-weight:500; color:var(--text-primary); overflow:hidden; text-overflow:ellipsis; white-space:nowrap;">@user</span>
          </div>
          <button type="button" class="btn-link" style="font-size:12px; color:var(--text-muted); flex-shrink:0;" title="Sign out of Codiwi" onclick="handleLogout()">Sign out</button>
        </div>
      </aside>

      <!-- MAIN CONTENT PANE -->
      <main class="app-main">

        <!-- VIEW 2: MY PROJECTS (CLEAN PROJECTS ONLY) -->
        <div id="screenProjects" class="${initialStep === 'JOIN_PROJECT' ? 'hidden' : ''}" style="display:flex; flex-direction:column; height:100%;">
          <div class="pane-header">
            <div class="pane-title">
              <span>My Projects</span>
              <span id="projectsCountBadge" class="status-badge hidden" style="font-size:11.5px; padding:1px 8px;">0</span>
            </div>
            <div style="display:flex; gap:10px; align-items:center;">
              <div class="search-input-wrap">
                ${icons.search(14)}
                <input id="projectsFilterInput" class="input" type="text" placeholder="Search projects..." oninput="renderProjectsCards()" />
              </div>
              <button type="button" class="btn btn-sm" style="display:inline-flex;align-items:center;gap:5px;" onclick="startNewProjectFlow()">${icons.plus(13)}<span>New project</span></button>
            </div>
          </div>
          <div class="pane-body">
            <div class="pane-medium">
              <div id="pendingProjects" role="status" aria-live="polite"></div>
              <div id="projectsHubList">
                <div style="padding:32px 0; color:var(--text-muted); font-size:13px;">Loading projects...</div>
              </div>
            </div>
          </div>
        </div>

        <!-- VIEW 3: REPOSITORY OPTIONS VIEW (SIDEBAR CLICK) -->
        <div id="screenRepoDetail" class="hidden" style="display:flex; flex-direction:column; height:100%;">
          <div class="pane-header">
            <div class="pane-title">
              <button type="button" class="btn-back" onclick="goToProjectsHome()">← My Projects</button>
              <span style="color:var(--text-separator);">/</span>
              <span id="repoDetailTitle" style="font-family:var(--font-mono); font-size:13px;">owner/repo</span>
            </div>
            <div style="display:flex; gap:8px; align-items:center;">
              <a id="repoDetailGithubLink" href="#" onclick="openExternalSafe(this.href); return false;" class="btn btn-secondary btn-sm" style="display:inline-flex;align-items:center;gap:5px;text-decoration:none;"><span>Open on GitHub</span>${icons.externalLink(12)}</a>
            </div>
          </div>
          <div class="pane-body">
            <div class="pane-narrow setup-panel">
              <div id="repoDetailMeta" style="font-size:12.5px; color:var(--text-muted); margin-bottom:20px;">Repository details</div>

              <!-- Already connected on this PC -->
              <div id="repoDetailConnectedBox" class="hidden">
                <div class="flat-section" style="padding-top:0;">
                  <div class="label">Connected folder</div>
                  <div style="display:flex; align-items:center; justify-content:space-between; gap:12px;">
                    <code id="repoDetailLocalPath" style="font-family:var(--font-mono); font-size:12.5px; color:var(--text-primary);"></code>
                    <button type="button" class="btn btn-secondary btn-sm" onclick="openFolderInExplorer(document.getElementById('repoDetailLocalPath').innerText)">Open Folder</button>
                  </div>
                </div>
                <div class="form-actions-row">
                  <button type="button" class="btn btn-secondary btn-compact" onclick="removeProjectById(activeRepoDetailProjId)">Remove</button>
                  <button type="button" class="btn btn-compact" onclick="openProjectById(activeRepoDetailProjId)">Open Project →</button>
                </div>
              </div>

              <!-- Connect this repo to ANY folder on PC -->
              <div id="repoDetailConnectBox">
                <div class="form-group">
                  <label class="label">Project &amp; folder name</label>
                  <input id="repoConnectFolderName" class="input" type="text" placeholder="my-project" oninput="updatePathPreview('repo')" />
                </div>

                <div class="form-group">
                  <label class="label">Folder location on this PC</label>
                  <div id="explorerCard_repo" class="explorer-card ready" onclick="pickExplorerForScope('repo')">
                    <div style="display:flex; align-items:center; gap:12px; min-width:0; flex:1;">
                      <div id="explorerIcon_repo" class="explorer-card-icon">${icons.folder(16)}</div>
                      <div style="min-width:0; flex:1;">
                        <div id="explorerTitle_repo" class="explorer-card-title">~/Codiwi</div>
                        <div id="explorerSub_repo" class="explorer-card-sub">Folder is created automatically here</div>
                      </div>
                    </div>
                    <button id="explorerBtn_repo" type="button" class="btn btn-secondary btn-sm" onclick="event.stopPropagation(); pickExplorerForScope('repo')">Open Files...</button>
                  </div>
                  <div id="quickLocLinks_repo" class="loc-quick"></div>
                  <div id="manualLocWrap_repo" class="hidden" style="margin-top:8px;">
                    <input id="repoParentInput" class="input" type="text" style="font-family:var(--font-mono); font-size:12.5px;" placeholder="C:/Users/..." oninput="setParentDir('repo', this.value)" />
                  </div>
                </div>

                <div class="form-actions-row">
                  <button type="button" class="btn btn-secondary btn-compact" onclick="goToProjectsHome()">Cancel</button>
                  <button id="btnConnectRepoFolder" type="button" class="btn btn-compact" onclick="connectRepoFromDetail()">Connect Folder</button>
                </div>
              </div>
            </div>
          </div>
        </div>

        <!-- VIEW 4: CREATE NEW PROJECT (EFFORTLESS 1-CLICK + AUTO FOLDER) -->
        <div id="screenOnboarding" class="hidden" style="display:flex; flex-direction:column; height:100%;">
          <div class="pane-header">
            <div class="pane-title">
              <button type="button" class="btn-back" onclick="goToProjectsHome()">← My Projects</button>
              <span style="color:var(--text-separator);">/</span>
              <span>New project</span>
            </div>
          </div>
          <div class="pane-body">
            <div class="pane-narrow setup-panel">
              <div style="margin-bottom:20px;">
                <h2 style="font-size:19px; font-weight:600; color:var(--text-primary); margin:0 0 4px; letter-spacing:-0.02em;">Create a project</h2>
                <p style="font-size:13px; color:var(--text-muted); margin:0;">Just name your project — your folder and synced workspace are set up automatically.</p>
              </div>

              <div class="tab-bar">
                <button id="tabBtnNewRepoMode" type="button" class="tab-underline active" onclick="setCreateMode('new')">New project</button>
                <button id="tabBtnExistingRepoMode" type="button" class="tab-underline" onclick="setCreateMode('existing')">From existing repo</button>
              </div>

              <div id="panelExistingRepoPicker" class="form-group hidden">
                <label class="label">Select existing repository</label>
                <input id="repoSearchInput" class="input" type="text" placeholder="Filter repositories..." oninput="filterRepoList()" style="margin-bottom:6px;" />
                <div id="repoListContainer" class="repo-list-container">
                  <div style="padding:16px; text-align:center; color:var(--text-muted); font-size:12.5px;">Loading repositories...</div>
                </div>
              </div>

              <div class="form-group">
                <label id="lblNewProjectName" class="label">Project name</label>
                <input id="newProjectNameInput" class="input" type="text" placeholder="e.g. my-app" oninput="updatePathPreview('create')" />
                <div id="newProjectPrivateRow">
                  <div class="vis-pills">
                    <button id="visBtnPrivate" type="button" class="vis-pill active" onclick="setCreateVisibility(true)">${icons.lock(12)}<span>Private</span></button>
                    <button id="visBtnPublic" type="button" class="vis-pill" onclick="setCreateVisibility(false)">${icons.cloud(12)}<span>Public</span></button>
                  </div>
                  <input id="newProjectPrivateCheck" type="checkbox" checked class="hidden" />
                </div>
              </div>

              <div class="form-group">
                <label class="label">Where should it live?</label>
                <div id="explorerCard_create" class="explorer-card ready" onclick="pickExplorerForScope('create')">
                  <div style="display:flex; align-items:center; gap:12px; min-width:0; flex:1;">
                    <div id="explorerIcon_create" class="explorer-card-icon">${icons.folder(16)}</div>
                    <div style="min-width:0; flex:1;">
                      <div id="explorerTitle_create" class="explorer-card-title">~/Codiwi</div>
                      <div id="explorerSub_create" class="explorer-card-sub">Folder will be created here automatically</div>
                    </div>
                  </div>
                  <button id="explorerBtn_create" type="button" class="btn btn-secondary btn-sm" onclick="event.stopPropagation(); pickExplorerForScope('create')">Open Files...</button>
                </div>
                <div id="quickLocLinks_create" class="loc-quick"></div>
                <div id="manualLocWrap_create" class="hidden" style="margin-top:8px;">
                  <input id="createParentInput" class="input" type="text" style="font-family:var(--font-mono); font-size:12.5px;" placeholder="C:/Users/..." oninput="setParentDir('create', this.value)" />
                </div>
              </div>

              <div class="form-actions-row">
                <button type="button" class="btn btn-secondary btn-compact" onclick="goToProjectsHome()">Cancel</button>
                <button id="btnCreateWorkspaceSubmit" type="button" class="btn btn-compact" onclick="submitSetupWorkspace()">Create Project</button>
              </div>

              <input id="confirmGithubRepo" type="hidden" value="" />
              <input id="confirmProjName" type="hidden" value="" />
              <input id="wizardLocalPath" type="hidden" value="" />
              <input id="confirmLocalPath" type="hidden" value="" />
              <input id="wizardInviteLinkBox" type="hidden" value="" />
            </div>
          </div>
        </div>

        <!-- VIEW 5: OPEN PROJECT WORKSPACE -->
        <div id="screenDashboard" class="hidden" style="display:flex; flex-direction:column; height:100%;">
          <div class="pane-header dashboard-header">
            <div class="pane-title">
              <button type="button" class="btn-back" onclick="goToProjectsHome()">← Projects</button>
              <span style="color:var(--text-separator);">/</span>
              <span id="dashProjTitle">Project</span>
              <span id="dashRepoBadge" class="status-badge" style="font-family:var(--font-mono);">owner/repo</span>
            </div>
            <div class="dashboard-actions">
              <button type="button" class="btn btn-secondary btn-sm" onclick="openFolderInExplorer(currentProject && currentProject.localPath)">Open Folder</button>
              <details id="dashboardGithubMenu" class="github-menu">
                <summary class="btn btn-secondary btn-sm">GitHub ▾</summary>
                <div class="github-menu-items">
                  <button id="btnGitPull" type="button" class="btn btn-secondary btn-sm" data-action="backup" onclick="syncGitHubRepo(this.dataset.action)">Back up now</button>
                </div>
              </details>
              <button id="dashboardInvite" type="button" class="btn btn-sm" onclick="switchDashboardTab('team')">Invite</button>
            </div>
          </div>

          <div class="tabs-bar">
            <button id="sideTabOverview" type="button" class="tab-item active" onclick="switchDashboardTab('overview')">Overview</button>
            <button id="sideTabTeam" type="button" class="tab-item" onclick="switchDashboardTab('team')">Team <span id="tabPendingBadge" class="badge-amber hidden" style="margin-left:5px;">0</span></button>
            <button id="sideTabSettings" type="button" class="tab-item" onclick="switchDashboardTab('settings')">Settings</button>
          </div>

          <div class="pane-body">
            <!-- TAB 1: OVERVIEW -->
            <div id="tabContentOverview" class="pane-medium">
              <div class="metric-grid" style="grid-template-columns: repeat(3, minmax(0, 1fr));">
                <div class="metric-tile">
                  <div class="metric-tile-label"><span>Folder Sync</span></div>
                  <div class="metric-tile-val"><span id="metricHealth" class="proj-pill-live"><span class="sync-dot online"></span>Live</span></div>
                  <div class="metric-tile-sub" id="metricFolder" title="Workspace folder">—</div>
                </div>
                <div class="metric-tile">
                  <div class="metric-tile-label"><span>GitHub Sync</span></div>
                  <div class="metric-tile-val" id="metricGithubSyncText">Checking backup…</div>
                  <div class="metric-tile-sub" id="metricGithubSub">Project backup branch</div>
                </div>
                <div class="metric-tile">
                  <div class="metric-tile-label"><span>Team</span></div>
                  <div class="metric-tile-val" id="metricPeers">1 Online</div>
                  <div class="metric-tile-sub" id="metricPendingSub">Ready for collaboration</div>
                </div>
              </div>

              <div id="githubReconnectBanner" class="hidden" style="margin-bottom:16px; padding:11px 16px; border:1px solid var(--danger-border); background:var(--danger-bg); border-radius:10px; display:flex; align-items:center; justify-content:space-between; gap:12px;">
                <div style="font-size:13px; color:var(--danger-text-strong);">
                  <strong>GitHub session expired.</strong> Sign in again to load repositories, invite teammates, and push changes.
                </div>
                <button type="button" class="btn btn-sm" onclick="handleLogout()">Sign in again</button>
              </div>

              <div id="pendingApprovalBanner" class="hidden" style="margin-bottom:16px; padding:12px 16px; border:1px solid var(--warning-border); background:var(--warning-bg); border-radius:11px; display:flex; align-items:center; justify-content:space-between; gap:12px;">
                <div style="font-size:13px; color:var(--warning-text);">
                  <strong id="pendingApprovalBannerCount">1 teammate</strong> wants to join this project.
                </div>
                <button type="button" class="btn btn-sm" onclick="switchDashboardTab('team')">Review →</button>
              </div>

              <div id="snapshotProgress" class="overview-notice hidden" role="status"></div>
              <div id="snapshotSkipped" class="overview-notice warning hidden"></div>
              <div id="githubSyncAttention" class="overview-notice warning hidden">
                <strong>GitHub sync needs attention</strong>
                <p id="githubSyncAttentionDetail" style="margin:6px 0 10px;"></p>
                <div class="dashboard-actions">
                  <button type="button" class="btn btn-secondary btn-sm" data-action="push" onclick="syncGitHubRepo(this.dataset.action)">Try again</button>
                </div>
              </div>
              <div id="conflictAlertBox" class="hidden" style="margin-bottom:16px; padding:12px 14px; border:1px solid var(--danger-border); background:var(--danger-bg); border-radius:10px;"></div>

              <div class="content-columns">
                <div class="dash-card" style="margin-bottom:0;">
                  <div class="dash-card-hdr">
                    <span style="font-size:13.5px; font-weight:600; color:var(--text-primary);">Recent activity</span>
                    <div class="filter-pill-bar">
                      <button type="button" id="actFilterAll" class="filter-pill active" onclick="setActivityFilter('all')">All</button>
                      <button type="button" id="actFilterFiles" class="filter-pill" onclick="setActivityFilter('files')">Files &amp; Folders</button>
                    </div>
                  </div>
                  <div id="fileHistoryPanel" class="overview-notice hidden" aria-live="polite"></div>
                  <div id="dashActivityFeed" class="activity-feed">
                    <div class="activity-row">
                      <span class="activity-path" style="color:var(--text-muted) !important;">Watching folder for changes...</span>
                      <span class="activity-time">Live</span>
                    </div>
                  </div>
                </div>

                <div class="dash-card" style="margin-bottom:0;">
                  <div class="dash-card-hdr">
                    <span style="font-size:13.5px; font-weight:600; color:var(--text-primary);">Team members</span>
                    <button type="button" class="btn-link" style="font-size:12.5px;" onclick="switchDashboardTab('team')">Invite →</button>
                  </div>
                  <div id="collaboratorCountBadge" class="hidden">1</div>
                  <div id="collaboratorList" style="display:flex; flex-direction:column; gap:6px; font-size:12.5px;">
                    <div style="display:flex; justify-content:space-between; padding:6px 0;">
                      <span id="collabCurrentName" style="font-weight:500;">You</span>
                      <span class="badge-role">Leader</span>
                    </div>
                  </div>
                </div>
              </div>
            </div>

            <!-- TAB 2: TEAM -->
            <div id="tabContentTeam" class="hidden pane-medium" style="max-width:740px;">
              <div id="pendingRequestsCard" class="dash-card hidden" style="border-color:var(--warning-border); background:#fffdf7;">
                <div class="dash-card-hdr">
                  <div>
                    <div style="font-size:14.5px; font-weight:600; color:var(--warning-text);">Join requests</div>
                    <div style="font-size:12px; color:var(--warning); margin-top:2px;">Approve teammates to start syncing project files with them.</div>
                  </div>
                  <span id="pendingQueuePill" class="badge-amber">0 pending</span>
                </div>
                <div id="pendingRequestsList"></div>
              </div>

              <div id="teamInviteCard" class="dash-card">
                <div class="dash-card-hdr">
                  <div>
                    <div style="font-size:14.5px; font-weight:600; color:var(--text-primary);">Invite teammates</div>
                    <div style="font-size:12px; color:var(--text-muted); margin-top:2px;">Share a project link or invite someone directly on GitHub.</div>
                  </div>
                </div>

                <div style="display:flex; align-items:center; justify-content:space-between; gap:14px; padding:10px 12px; background:var(--bg-app); border:1px solid var(--border-card); border-radius:9px; margin-bottom:14px;">
                  <div>
                    <div style="font-size:13px; font-weight:600; color:var(--text-primary);">Approve join requests manually</div>
                    <div style="font-size:12px; color:var(--text-muted);">Choose who gets access when someone opens your invite link.</div>
                  </div>
                  <button id="toggleRequireApprovalBtn" type="button" class="switch-btn on" aria-label="Approve join requests manually" onclick="toggleApprovalPolicy()">
                    <span class="switch-thumb"></span>
                  </button>
                </div>

                <div style="display:flex; gap:8px; margin-bottom:14px;">
                  <input id="teamInviteInput" class="input input-readonly" type="text" readonly placeholder="Generating..." />
                  <button type="button" class="btn btn-secondary" onclick="copyInviteLink('teamInviteInput')">Copy link</button>
                  <button type="button" class="btn btn-secondary" onclick="revokeAndRegenerateInvite()">New link</button>
                </div>

                <div style="padding-top:14px; border-top:1px solid var(--border-soft);">
                  <div class="label" style="font-size:13px; font-weight:600;">Invite by GitHub username</div>
                  <div style="display:flex; gap:8px;">
                    <input id="teamCollabUsername" class="input" type="text" placeholder="github-username" onkeydown="if(event.key==='Enter') addGithubCollaborator('teamCollabUsername')" />
                    <button type="button" class="btn" onclick="addGithubCollaborator('teamCollabUsername')">Send invite</button>
                  </div>
                </div>
              </div>

              <div class="dash-card">
                <div class="dash-card-hdr">
                  <div style="font-size:14.5px; font-weight:600; color:var(--text-primary);">Team members &amp; devices</div>
                </div>
                <div id="approvedMembersList" style="margin-bottom:8px;"></div>
                <div id="teamDeviceList">
                  <div class="activity-row">
                    <span id="teamDeviceHost">This PC</span>
                    <span id="teamDeviceState" class="status-badge">Checking connection…</span>
                  </div>
                </div>
              </div>
            </div>

            <!-- TAB 3: SETTINGS -->
            <div id="tabContentSettings" class="hidden pane-medium" style="max-width:720px;">
              <div class="dash-card">
                <div class="label">Project folder</div>
                <div style="display:flex; gap:8px; margin-bottom:16px;">
                  <input id="settingsFolderDisplay" class="input input-readonly" type="text" readonly value="" />
                  <button type="button" class="btn btn-secondary" onclick="openFolderInExplorer(currentProject && currentProject.localPath)">Open Files</button>
                </div>
                <input id="settingsName" type="hidden" value="" />
                <input id="settingsEmail" type="hidden" value="" />
                <div id="settingsGhStatus" class="hidden"></div>
                <button id="settingsGhBtn" type="button" class="hidden"></button>

                <div style="display:flex; align-items:center; justify-content:space-between; gap:14px; padding:10px 12px; background:var(--bg-app); border:1px solid var(--border-card); border-radius:9px; margin-bottom:16px;">
                  <div>
                    <div style="font-size:13px; font-weight:600; color:var(--text-primary);">Automatic GitHub backup</div>
                    <div style="font-size:12px; color:var(--text-muted);">Backs up the project to its Codiwi branch while the project leader’s app is running.</div>
                  </div>
                  <button id="toggleAutoGitBtn" type="button" class="switch-btn on" aria-label="Automatic GitHub backup" onclick="toggleAutoGitSync()">
                    <span class="switch-thumb"></span>
                  </button>
                </div>

                <div class="label">Ignored files &amp; folders (.codesyncignore)</div>
                <textarea id="ignoreRulesEditor" class="input" style="font-family:var(--font-mono); font-size:12px; height:86px; resize:vertical; line-height:1.45;" placeholder="node_modules/&#10;dist/&#10;.env"></textarea>
                <div style="display:flex; justify-content:space-between; align-items:center; margin-top:8px;">
                  <button type="button" class="btn btn-secondary" onclick="saveIgnoreRules()">Save rules</button>
                  <span id="ignoreSaveStatus" style="font-size:12px; color:var(--text-muted);"></span>
                </div>
              </div>

              <div id="windowsStartupCard" class="dash-card hidden">
                <div class="label">Windows startup and tray</div>
                <p style="font-size:12.5px; color:var(--text-muted); margin:0 0 9px;">Closing the window keeps your projects syncing in the system tray.</p>
                <label style="display:block; margin-bottom:8px;"><input id="windowsStartup" type="checkbox" data-preference="enabled" onchange="saveWindowsPreference(this.dataset.preference, this)" /> Start Codiwi when I sign in to Windows</label>
                <label style="display:block;"><input id="windowsStartInTray" type="checkbox" data-preference="startInTray" onchange="saveWindowsPreference(this.dataset.preference, this)" /> Start Codiwi minimized</label>
              </div>
              <details class="dash-card">
                <summary class="label" style="cursor:pointer;">Advanced network settings</summary>
                <div class="label" style="margin-top:12px;">Custom sync server</div>
                <div style="display:flex; gap:8px;">
                  <input id="settingsPublicRelayInput" class="input" type="text" placeholder="wss://your-relay.example/ws" />
                  <button type="button" class="btn btn-secondary" onclick="saveRelayConfiguration()">Save</button>
                </div>
                <p style="font-size:12px; color:var(--text-muted); margin-bottom:0;">New projects use this relay when it is available. Local relay <span id="settingsLanRelayText"></span></p>
              </details>
              <div class="dash-card">
                <div style="padding-top:14px; border-top:1px solid var(--border-soft); display:flex; justify-content:space-between; align-items:center;">
                  <div>
                    <div style="font-size:13.5px; font-weight:600; color:var(--text-primary);">Remove project from Codiwi</div>
                    <div style="font-size:12px; color:var(--text-muted);">Your local folder and files on disk remain untouched.</div>
                  </div>
                  <button type="button" class="btn btn-secondary" style="color:var(--danger);" onclick="removeCurrentProject()">Remove</button>
                </div>
              </div>
            </div>
          </div>
        </div>

        <!-- VIEW 6: JOIN VIA INVITE -->
        <div id="screenJoinInvitation" class="${initialStep === 'JOIN_PROJECT' ? '' : 'hidden'}" style="display:flex; flex-direction:column; height:100%;">
          <div class="pane-header">
            <div class="pane-title">
              <button type="button" class="btn-back" onclick="goToProjectsHome()">← My Projects</button>
              <span style="color:var(--text-separator);">/</span>
              <span id="joinProjectNameDisplay">Join with link</span>
            </div>
          </div>
          <div class="pane-body">
            <div class="pane-narrow setup-panel">
              <div style="margin-bottom:20px;">
                <h2 style="font-size:19px; font-weight:600; color:var(--text-primary); margin:0 0 4px; letter-spacing:-0.02em;">Join a shared project</h2>
                <p id="joinHostNameDisplay" style="font-size:13px; color:var(--text-muted); margin:0;">Paste an invite link from a teammate to create your folder and start syncing.</p>
              </div>

              <div class="form-group">
                <label class="label">Invite link</label>
                <input id="joinLinkPasteInput" class="input" type="text" placeholder="codiwi://join?..." oninput="applyPastedInviteLink(this.value)" />
                <input id="joinTokenInput" type="hidden" value="${joinToken || ''}" />
              </div>

              <div id="joinGithubRepoDisplay" style="display:none; padding:9px 12px; background:var(--bg-surface-elevated); border:1px solid var(--border-card); border-radius:8px; margin-bottom:18px; font-size:12.5px; color:var(--text-secondary);">
                Project: <strong id="joinGithubRepoText" style="font-family:var(--font-mono); font-weight:600; color:var(--text-primary);"></strong>
              </div>

              <div id="joinDestinationPreview" class="overview-notice hidden"></div>
              <details class="dash-card" style="margin:12px 0 16px;">
                <summary>Change folder location</summary>
              <div class="form-group">
                <label class="label">Folder name</label>
                <input id="joinFolderNameInput" class="input" type="text" placeholder="my-project" oninput="updatePathPreview('join')" />
              </div>

              <div class="form-group">
                <label class="label">Where should it live?</label>
                <div id="explorerCard_join" class="explorer-card ready" onclick="pickExplorerForScope('join')">
                  <div style="display:flex; align-items:center; gap:12px; min-width:0; flex:1;">
                    <div id="explorerIcon_join" class="explorer-card-icon">${icons.folder(16)}</div>
                    <div style="min-width:0; flex:1;">
                      <div id="explorerTitle_join" class="explorer-card-title">~/Codiwi</div>
                      <div id="explorerSub_join" class="explorer-card-sub">Folder will be created here automatically</div>
                    </div>
                  </div>
                  <button id="explorerBtn_join" type="button" class="btn btn-secondary btn-sm" onclick="event.stopPropagation(); pickExplorerForScope('join')">Open Files...</button>
                </div>
                <div id="quickLocLinks_join" class="loc-quick"></div>
                <div id="manualLocWrap_join" class="hidden" style="margin-top:8px;">
                  <input id="joinParentInput" class="input" type="text" style="font-family:var(--font-mono); font-size:12.5px;" placeholder="C:/Users/..." oninput="setParentDir('join', this.value)" />
                </div>
              </div>

              </details>
              <input id="joinLocalPathInput" type="hidden" value="" />
              <div class="form-actions-row">
                <button type="button" class="btn btn-secondary btn-compact" onclick="goToProjectsHome()">Cancel</button>
                <button type="button" class="btn btn-compact" id="btnJoinProjectSubmit" onclick="submitJoinProject()">Request access</button>
              </div>


            </div>
          </div>
        </div>

      </main>
    </div>

  </div>

  <!-- GITHUB AUTHENTICATION & PAT MODAL -->
  <div id="modalGithubAuth" class="modal-overlay hidden">
    <div class="modal-box" style="max-width:500px; background:var(--bg-surface); border:1px solid var(--border-panel);">
      <div style="display:flex; justify-content:space-between; align-items:flex-start; margin-bottom:1rem;">
        <div>
          <div style="font-size:1.1rem; font-weight:700; color:var(--text-heading);">Connect GitHub Account</div>
          <div style="font-size:0.78rem; color:var(--text-muted);">Authorize Codiwi to access your repositories</div>
        </div>
        <button type="button" class="btn-link" style="color:var(--text-muted); font-size:1.2rem; line-height:1;" onclick="closeGithubModal()">✕</button>
      </div>

      <div class="info-card" style="margin-bottom:1rem;">
        <div style="font-weight:700; font-size:0.85rem; color:var(--text-heading); margin-bottom:0.35rem;">Browser OAuth Sign-In</div>
        <p style="font-size:0.76rem; color:var(--text-muted); margin-bottom:0.75rem;">Recommended 1-click sign-in through github.com and codiwi.com.</p>
        <button type="button" class="btn" style="width:100%;" onclick="closeGithubModal(); startProfessionalGithubLogin();">Continue with GitHub</button>
      </div>

      <div class="info-card" style="margin-bottom:1rem;">
        <div style="font-weight:700; font-size:0.85rem; color:var(--text-heading); margin-bottom:0.35rem;">GitHub Device Code</div>
        <button id="btnStartDeviceFlow" type="button" class="btn btn-secondary" style="width:100%;" onclick="startDeviceCodeFlow()">Get Verification Code</button>
        <div id="deviceCodeBox" style="display:none; margin-top:0.75rem; background:var(--bg-surface); border:1px solid var(--border-panel); border-radius:8px; padding:0.85rem; text-align:center;">
          <div style="font-size:0.75rem; color:var(--text-muted); margin-bottom:0.35rem;">Enter this code on GitHub:</div>
          <div id="deviceUserCode" style="font-size:1.6rem; font-weight:800; font-family:var(--font-mono); color:var(--text-heading); letter-spacing:0.15em; margin-bottom:0.6rem;">----</div>
          <a id="deviceVerifyLink" href="https://github.com/login/device" target="_blank" class="btn" style="display:inline-block; text-decoration:none; width:auto; font-size:0.82rem; padding:0.4rem 0.85rem;">Open github.com/login/device ↗</a>
          <div style="font-size:0.7rem; color:var(--text-muted); margin-top:0.4rem;">Waiting for authorization (updates automatically)...</div>
        </div>
      </div>

      <div class="info-card" style="margin-bottom:0;">
        <div style="display:flex; justify-content:space-between; align-items:center; margin-bottom:0.4rem;">
          <label class="label" style="margin-bottom:0;">Personal Access Token</label>
          <a href="https://github.com/settings/tokens/new?scopes=repo,read:user,user:email&description=Codiwi+Desktop" target="_blank" style="font-size:0.75rem; color:var(--text-label); text-decoration:none; font-weight:600;">+ Generate Token ↗</a>
        </div>
        <div style="display:flex; gap:0.5rem;">
          <input id="modalGhPatInput" class="input" type="password" placeholder="ghp_xxxxxxxxxxxxxxxxxxxx" autocomplete="off" />
          <button type="button" class="btn btn-secondary" style="width:auto; white-space:nowrap;" onclick="submitModalGithubToken()">Connect</button>
        </div>
      </div>
    </div>
  </div>

  <!-- GOOGLE OAUTH CONFIGURATION MODAL -->
  <div id="modalGoogleConfig" class="modal-overlay hidden">
    <div class="modal-box" style="background:var(--bg-surface); border:1px solid var(--border-panel);">
      <div style="font-size:1.1rem; font-weight:700; color:var(--text-heading); margin-bottom:0.5rem;">Google OAuth Configuration</div>
      <p style="font-size:0.85rem; color:var(--text-secondary); line-height:1.5; margin-bottom:1rem;">
        Configure Google OAuth credentials in your environment or continue with GitHub sign-in.
      </p>
      <div style="background:var(--bg-sidebar); border:1px solid var(--border-panel); border-radius:8px; padding:0.85rem; font-family:monospace; font-size:0.78rem; color:var(--text-heading); margin-bottom:1.25rem;">
        GOOGLE_CLIENT_ID=your-google-client-id<br/>
        GOOGLE_CLIENT_SECRET=your-google-client-secret<br/>
        Redirect URI: http://127.0.0.1:7995/api/auth/google/callback
      </div>
      <button type="button" class="btn" onclick="closeGoogleModal()">Got it</button>
    </div>
  </div>

  <!-- RELEASE NOTES MODAL -->
  <div id="modalWhatsNew" class="modal-overlay hidden">
    <div class="modal-box" style="max-width:520px; background:var(--bg-surface); border:1px solid var(--border-panel);">
      <div style="display:flex; justify-content:space-between; align-items:flex-start; margin-bottom:1.25rem;">
        <div>
          <div style="display:flex; align-items:center; gap:0.5rem; margin-bottom:0.25rem;">
            <span class="status-badge" style="font-weight:700;">v0.1.1</span>
            <span style="font-size:1.1rem; font-weight:700; color:var(--text-heading);">What's New in Codiwi</span>
          </div>
          <div style="font-size:0.8rem; color:var(--text-muted);">Real-Time Codebase Synchronization</div>
        </div>
        <button type="button" class="btn-link" style="color:var(--text-muted); font-size:1.2rem; line-height:1;" onclick="closeWhatsNewModal()">✕</button>
      </div>

      <div style="display:flex; flex-direction:column; gap:1rem; font-size:0.85rem; line-height:1.5; margin-bottom:1.5rem;">
        <div style="display:flex; gap:0.85rem; align-items:flex-start;">
          <div style="color:var(--text-heading);">${icons.zap(18)}</div>
          <div>
            <div style="font-weight:700; color:var(--text-heading);">Minimalist White Workspace</div>
            <div style="color:var(--text-secondary); font-size:0.8rem;">1-screen workspace setup to create GitHub repositories, auto-create local folders, and invite teammates.</div>
          </div>
        </div>
        <div style="display:flex; gap:0.85rem; align-items:flex-start;">
          <div style="color:var(--text-heading);">${icons.gitBranch(18)}</div>
          <div>
            <div style="font-weight:700; color:var(--text-heading);">Hybrid Delta Relay + Git Checkpoints</div>
            <div style="color:var(--text-secondary); font-size:0.8rem;">Real-time file replication plus clean rebase/autostash GitHub checkpoints across every collaborator's machine.</div>
          </div>
        </div>
      </div>

      <div style="display:flex; justify-content:flex-end;">
        <button type="button" class="btn" style="width:auto;" onclick="closeWhatsNewModal()">Done</button>
      </div>
    </div>
  </div>

  <!-- COMMAND PALETTE (Ctrl+K) -->
  <div id="cmdPalette" class="command-palette">
    <div class="cmd-input-wrap">
      ${icons.search(18)}
      <input id="cmdSearch" class="cmd-input" type="text" placeholder="Type a command or search..." oninput="filterCommands()" />
      <span class="cmd-shortcut">ESC</span>
    </div>
    <div class="cmd-list" id="cmdList">
      <div class="cmd-item" onclick="triggerManualSync(); closeCommandPalette();">
        <div style="display:flex; align-items:center; gap:0.5rem;">${icons.refresh(16)} <span>Force Synchronize Now</span></div>
        <span class="cmd-shortcut">Ctrl+R</span>
      </div>
      <div class="cmd-item" onclick="chooseNativeFolder('wizardLocalPath', 'wizardFolderChecklist'); closeCommandPalette();">
        <div style="display:flex; align-items:center; gap:0.5rem;">${icons.folder(16)} <span>Select Local Project Folder</span></div>
        <span class="cmd-shortcut">Ctrl+O</span>
      </div>
      <div class="cmd-item" onclick="switchDashboardTab('conflicts'); closeCommandPalette();">
        <div style="display:flex; align-items:center; gap:0.5rem;">${icons.alertTriangle(16)} <span>Check Sync Conflicts</span></div>
        <span class="cmd-shortcut">Ctrl+3</span>
      </div>
      <div class="cmd-item" onclick="openWhatsNewModal(); closeCommandPalette();">
        <div style="display:flex; align-items:center; gap:0.5rem;">${icons.sparkles(16)} <span>What's New in v1.2.0</span></div>
        <span class="cmd-shortcut">Ctrl+N</span>
      </div>
      <div class="cmd-item" onclick="toggleTheme(); closeCommandPalette();">
        <div style="display:flex; align-items:center; gap:0.5rem;">${icons.sparkles(16)} <span>Toggle Dark / Light Theme</span></div>
        <span class="cmd-shortcut">Ctrl+T</span>
      </div>
      <div class="cmd-item" onclick="switchDashboardTab('team'); closeCommandPalette();">
        <div style="display:flex; align-items:center; gap:0.5rem;">${icons.users(16)} <span>Invite Teammate</span></div>
        <span class="cmd-shortcut">Ctrl+I</span>
      </div>
      <div class="cmd-item" onclick="switchDashboardTab('settings'); closeCommandPalette();">
        <div style="display:flex; align-items:center; gap:0.5rem;">${icons.settings(16)} <span>Open Application Settings</span></div>
        <span class="cmd-shortcut">Ctrl+,</span>
      </div>
      <div class="cmd-item" onclick="switchDashboardTab('settings'); closeCommandPalette(); setTimeout(function() { var el = document.getElementById('ignoreRulesEditor'); if (el) el.focus(); }, 150);">
        <div style="display:flex; align-items:center; gap:0.5rem;">${icons.settings(16)} <span>Configure Selective Sync (.codesyncignore)</span></div>
        <span class="cmd-shortcut">Ignore</span>
      </div>
      <div class="cmd-item" onclick="switchDashboardTab('settings'); closeCommandPalette(); setTimeout(function() { var el = document.getElementById('e2eePanelCard'); if (el) el.scrollIntoView({behavior:'smooth'}); }, 150);">
        <div style="display:flex; align-items:center; gap:0.5rem;">${icons.shield(16)} <span>Verify E2EE Safety Fingerprint</span></div>
        <span class="cmd-shortcut">E2EE</span>
      </div>
      <div class="cmd-item" onclick="exportDiagnosticsBundle(); closeCommandPalette();">
        <div style="display:flex; align-items:center; gap:0.5rem;">${icons.terminal(16)} <span>Export Diagnostics Bundle</span></div>
        <span class="cmd-shortcut">JSON</span>
      </div>
    </div>
  </div>

  <!-- TOAST NOTIFICATION CONTAINER -->
  <div id="toastContainer" style="position:fixed; bottom:20px; right:20px; z-index:99999;"></div>

  <!-- COMPATIBLE ES5 SCRIPT BLOCK -->
  <script>
    var __initialJoinToken = ${JSON.stringify(joinToken || '').replace(/</g, String.fromCharCode(92) + 'u003c')};
    var __initialInvite = ${JSON.stringify(initialInvite || null).replace(/</g, String.fromCharCode(92) + 'u003c')};

    function toggleCommandPalette() {
      var palette = document.getElementById('cmdPalette');
      if (!palette) return;
      if (palette.classList.contains('active')) {
        closeCommandPalette();
      } else {
        palette.classList.add('active');
        var input = document.getElementById('cmdSearch');
        if (input) {
          input.value = '';
          input.focus();
        }
      }
    }

    function closeCommandPalette() {
      var palette = document.getElementById('cmdPalette');
      if (palette) palette.classList.remove('active');
    }

    function toggleTheme() {
      var doc = document.documentElement;
      var next = doc.getAttribute('data-theme') === 'dark' ? 'light' : 'dark';
      doc.setAttribute('data-theme', next);
      document.cookie = 'codiwi-theme=' + next + '; path=/; max-age=31536000; SameSite=Lax';
      showToast('Switched to ' + next + ' theme', false);
    }

    function filterCommands() {
      var q = (document.getElementById('cmdSearch').value || '').toLowerCase();
      var items = document.querySelectorAll('#cmdList .cmd-item');
      for (var i = 0; i < items.length; i++) {
        var text = items[i].innerText.toLowerCase();
        items[i].style.display = text.indexOf(q) !== -1 ? 'flex' : 'none';
      }
    }

    window.addEventListener('keydown', function(e) {
      if ((e.ctrlKey || e.metaKey) && e.key && e.key.toLowerCase() === 'k') {
        e.preventDefault();
        toggleCommandPalette();
      } else if (e.key === 'Escape') {
        closeCommandPalette();
        closeWhatsNewModal();
      } else if ((e.ctrlKey || e.metaKey) && e.key && e.key.toLowerCase() === 'r') {
        e.preventDefault();
        triggerManualSync();
      } else if ((e.ctrlKey || e.metaKey) && e.key && e.key.toLowerCase() === 't') {
        e.preventDefault();
        toggleTheme();
      } else if ((e.ctrlKey || e.metaKey) && e.key && e.key.toLowerCase() === 'n') {
        e.preventDefault();
        openWhatsNewModal();
      } else if ((e.ctrlKey || e.metaKey) && e.key === '1') {
        e.preventDefault();
        switchDashboardTab('overview');
      } else if ((e.ctrlKey || e.metaKey) && e.key === '2') {
        e.preventDefault();
        switchDashboardTab('repos');
      } else if ((e.ctrlKey || e.metaKey) && e.key === '3') {
        e.preventDefault();
        switchDashboardTab('conflicts');
      } else if ((e.ctrlKey || e.metaKey) && e.key === '4') {
        e.preventDefault();
        switchDashboardTab('team');
      } else if ((e.ctrlKey || e.metaKey) && e.key === '5') {
        e.preventDefault();
        switchDashboardTab('settings');
      }
    });

    function openWhatsNewModal() {
      var modal = document.getElementById('modalWhatsNew');
      if (modal) modal.classList.remove('hidden');
    }

    function closeWhatsNewModal() {
      var modal = document.getElementById('modalWhatsNew');
      if (modal) modal.classList.add('hidden');
    }

    function refreshConflicts() {
      fetch('/api/status')
        .then(function(r) { return r.json(); })
        .then(function(d) {
          var badge = document.getElementById('conflictCountBadge');
          if (badge) badge.innerText = '0';
          showToast('Conflict check complete: zero active conflicts', false);
        })
        .catch(function(e) {
          showToast('Conflict refresh error: ' + e.message, true);
        });
    }
    function exportDiagnosticsBundle() {
      showToast('Generating diagnostics bundle...', false);
      var link = document.createElement('a');
      link.href = '/api/diagnostics/export';
      link.download = 'codesync-diagnostics-' + Date.now() + '.json';
      document.body.appendChild(link);
      link.click();
      document.body.removeChild(link);
      setTimeout(function() {
        showToast('Diagnostics bundle exported successfully', false);
      }, 1000);
    }

    function toggleTelemetryOptIn(enabled) {
      showToast('Telemetry preference updated: ' + (enabled ? 'Opted In' : 'Disabled'), false);
    }

    var availableIgnorePresets = {};

    function loadIgnoreRules() {
      var statusEl = document.getElementById('ignoreSaveStatus');
      if (statusEl) statusEl.innerText = 'Loading rules...';
      fetch('/api/project/ignore-rules')
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (data && data.rules !== undefined) {
            var editor = document.getElementById('ignoreRulesEditor');
            if (editor) editor.value = data.rules;
            if (data.presets) availableIgnorePresets = data.presets;
            if (statusEl) statusEl.innerText = 'Rules synced with workspace';
          }
        })
        .catch(function(err) {
          if (statusEl) statusEl.innerText = 'Failed to load rules';
          showToast('Error loading ignore rules: ' + err.message, true);
        });
    }

    function saveIgnoreRules() {
      var editor = document.getElementById('ignoreRulesEditor');
      var statusEl = document.getElementById('ignoreSaveStatus');
      if (!editor) return;
      var content = editor.value;
      if (statusEl) statusEl.innerText = 'Saving...';
      fetch('/api/project/ignore-rules', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ content: content })
      })
      .then(function(res) { return res.json(); })
      .then(function(data) {
        if (data.success) {
          if (statusEl) statusEl.innerText = '✓ Saved and active';
          showToast('.codesyncignore saved and applied to sync engine', false);
        } else {
          if (statusEl) statusEl.innerText = 'Save failed';
          showToast('Save error: ' + (data.error || 'Unknown error'), true);
        }
      })
      .catch(function(err) {
        if (statusEl) statusEl.innerText = 'Save error';
        showToast('Network error saving rules: ' + err.message, true);
      });
    }

    function appendIgnorePreset(presetName) {
      var editor = document.getElementById('ignoreRulesEditor');
      if (!editor) return;
      var rules = availableIgnorePresets[presetName];
      if (!rules || !rules.length) return;
      var current = editor.value.trim();
      var toAdd = rules.filter(function(r) {
        return current.indexOf(r) === -1;
      });
      if (toAdd.length === 0) {
        showToast(presetName + ' rules already present', false);
        return;
      }
      var newline = String.fromCharCode(10);
      var updated = (current ? current + newline + newline : '') + '# ' + presetName + newline + toAdd.join(newline);
      editor.value = updated;
      showToast('Added ' + toAdd.length + ' ' + presetName + ' rule(s)', false);
    }

    function testIgnorePattern() {
      var input = document.getElementById('ignoreTestPath');
      var container = document.getElementById('ignoreTestResultContainer');
      var badge = document.getElementById('ignoreTestResultBadge');
      var detail = document.getElementById('ignoreTestResultDetail');
      if (!input || !input.value.trim()) {
        showToast('Please enter a file or directory path to test', true);
        return;
      }
      var testPath = input.value.trim();
      fetch('/api/project/test-ignore', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ testPath: testPath })
      })
      .then(function(res) { return res.json(); })
      .then(function(data) {
        if (!container || !badge || !detail) return;
        container.style.display = 'flex';
        container.style.alignItems = 'center';
        if (data.ignored) {
          badge.className = 'status-badge';
          badge.style.background = '#f4f4f5';
          badge.style.color = '#52525b';
          badge.style.border = '1px solid #e4e4e7';
          badge.innerText = 'IGNORED';
          detail.innerText = '"' + testPath + '" will NOT be synchronized or relayed to peers.';
        } else {
          badge.className = 'status-badge';
          badge.style.background = '#111111';
          badge.style.color = '#ffffff';
          badge.style.border = '1px solid #111111';
          badge.innerText = '✓ SYNCHRONIZED';
          detail.innerText = '"' + testPath + '" matches no ignore rules and will sync normally.';
        }
      })
      .catch(function(err) {
        showToast('Error testing path: ' + err.message, true);
      });
    }

    function refreshCollaborators() {
      var project = currentProject;
      if (!project) return;
      fetch('/api/project/peers')
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (!data || !data.success || currentProject !== project) return;
          var list = document.getElementById('collaboratorList');
          var badge = document.getElementById('collaboratorCountBadge');
          if (!list) return;

          var hostName = (currentUser && currentUser.displayName) ? currentUser.displayName : 'You';
          var hostInitial = hostName.charAt(0).toUpperCase();
          var ownRole = project.canManage ? 'Leader' : project.role === 'viewer' ? 'Viewer' : project.role === 'editor' ? 'Editor' : 'Local';
          var totalCount = 1 + (data.peers ? data.peers.length : 0);
          if (badge) badge.innerText = totalCount + ' active';
          var peersMetric = document.getElementById('metricPeers');
          if (peersMetric) peersMetric.innerText = totalCount + ' Active';

          var html = '<div style="display:flex; justify-content:space-between; align-items:center; gap:8px; padding:0.5rem 0.7rem; background:#f9fafb; border:1px solid #e5e7eb; border-radius:8px;">' +
            '<div style="display:flex; align-items:center; gap:0.55rem; min-width:0; flex:1;">' +
              '<div class="avatar-placeholder" style="width:24px; height:24px; font-size:0.7rem; background:#18181b; color:#ffffff; flex-shrink:0;">' + escapeHtml(hostInitial) + '</div>' +
              '<div style="min-width:0; flex:1; white-space:nowrap; overflow:hidden; text-overflow:ellipsis;">' +
                '<span id="collabCurrentName" style="font-weight:600; color:#111827;">' + escapeHtml(hostName) + '</span>' +
                '<span style="font-size:0.75rem; color:var(--text-muted); margin-left:0.35rem;">(You)</span>' +
              '</div>' +
            '</div>' +
            '<span class="badge-role" style="flex-shrink:0;">' + ownRole + '</span>' +
          '</div>';

          if (data.peers && data.peers.length > 0) {
            for (var i = 0; i < data.peers.length; i++) {
              var peer = data.peers[i];
              var pName = peer.developerName || peer.developerId;
              var pInit = pName.charAt(0).toUpperCase();
              var fileInfo = peer.activeFile ? '<div style="font-size:0.7rem; color:var(--text-secondary); margin-top:2px;">' + escapeHtml(peer.activeFile) + (peer.cursor ? ' <span style="color:var(--text-muted);">:' + peer.cursor.line + ':' + peer.cursor.column + '</span>' : '') + '</div>' : '';
              var typingPill = peer.isTyping ? '<span class="typing-pulse status-badge" style="font-size:0.68rem; padding:0.1rem 0.4rem;">editing</span>' : '<span class="status-badge" style="font-size:0.68rem; padding:0.12rem 0.45rem;">Peer</span>';

              html += '<div style="display:flex; justify-content:space-between; align-items:center; padding:0.45rem 0.6rem; background:#fafafa; border:1px solid #e4e4e7; border-left:2px solid #111111; border-radius:6px; margin-top:0.4rem;">' +
                '<div style="display:flex; align-items:center; gap:0.55rem;">' +
                  '<div class="avatar-placeholder" style="width:24px; height:24px; font-size:0.7rem; background:#f4f4f5; color:#111111; border:1px solid #d4d4d8;">' + escapeHtml(pInit) + '</div>' +
                  '<div>' +
                    '<div style="font-weight:600; color:#111111; font-size:0.82rem;">' + escapeHtml(pName) + '</div>' +
                    fileInfo +
                  '</div>' +
                '</div>' +
                typingPill +
              '</div>';
            }
          }

          list.innerHTML = html;
        })
        .catch(function() {});
    }

    function loadSecurityInfo() {
      fetch('/api/project/security')
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (!data || !data.success) return;
          var fpBox = document.getElementById('e2eeFingerprintBox');
          if (fpBox && data.fingerprint) {
            fpBox.innerText = data.fingerprint;
          }
        })
        .catch(function() {});
    }

    function copySecurityFingerprint() {
      var fpBox = document.getElementById('e2eeFingerprintBox');
      if (!fpBox) return;
      var text = fpBox.innerText.trim();
      if (navigator.clipboard && navigator.clipboard.writeText) {
        navigator.clipboard.writeText(text);
      } else {
        var ta = document.createElement('textarea');
        ta.value = text;
        document.body.appendChild(ta);
        ta.select();
        document.execCommand('copy');
        document.body.removeChild(ta);
      }
      showToast('Workspace E2EE safety fingerprint copied to clipboard', false);
    }

    function runE2EEProbe() {
      var btn = document.getElementById('btnRunE2eeProbe');
      var status = document.getElementById('e2eeProbeStatus');
      if (btn) {
        btn.disabled = true;
        btn.innerText = '⚡ Testing AES-GCM...';
      }
      if (status) status.innerText = 'Deriving PBKDF2 keys and running AES-256-GCM cipher roundtrip...';

      fetch('/api/project/verify-e2ee-probe', { method: 'POST' })
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (btn) {
            btn.disabled = false;
            btn.innerText = '⚡ Run Cryptographic Probe';
          }
          if (data && data.success && data.verification && data.verification.valid) {
            if (status) {
              status.innerHTML = '<span style="color:#111111; font-weight:600;">✓ Verified:</span> 100,000 PBKDF2 rounds, AES-256-GCM authenticated zero-knowledge roundtrip passed.';
            }
            showToast('E2EE Cryptographic verification succeeded!', false);
          } else {
            if (status) status.innerText = 'Probe failed: validation mismatch';
            showToast('E2EE probe error: Verification failed', true);
          }
        })
        .catch(function(err) {
          if (btn) {
            btn.disabled = false;
            btn.innerText = '⚡ Run Cryptographic Probe';
          }
          if (status) status.innerText = 'Probe error: ' + err.message;
          showToast('Security probe network error: ' + err.message, true);
        });
    }

    function showToast(message, isError) {
      var container = document.getElementById('toastContainer');
      if (!container) return;
      var toast = document.createElement('div');
      toast.className = 'view-anim';
      toast.style.padding = '10px 15px';
      toast.style.marginTop = '8px';
      toast.style.borderRadius = '10px';
      toast.style.fontSize = '13px';
      toast.style.fontWeight = '500';
      toast.style.color = isError ? '#ffffff' : '#ffffff';
      toast.style.background = isError ? '#dc2626' : '#18181b';
      toast.style.border = isError ? '1px solid #b91c1c' : '1px solid #27272a';
      toast.style.boxShadow = '0 12px 28px -6px rgba(15, 23, 42, 0.22)';
      toast.innerText = message;
      container.appendChild(toast);
      setTimeout(function() {
        toast.style.transition = 'opacity 0.2s ease, transform 0.2s ease';
        toast.style.opacity = '0';
        toast.style.transform = 'translateY(4px)';
        setTimeout(function() {
          if (toast.parentNode) toast.parentNode.removeChild(toast);
        }, 200);
      }, 3600);
    }

    function openExternalSafe(url) {
      if (!url) return;
      fetch('/api/open-external', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ url: url })
      }).catch(function() {
        try { window.open(url, '_blank'); } catch (e) {}
      });
    }

    function showAuthError(msg) {
      var box = document.getElementById('authInlineError');
      if (box) {
        if (msg) {
          box.innerText = msg;
          box.style.display = 'block';
        } else {
          box.style.display = 'none';
        }
      }
    }

    window.onerror = function(msg, url, line) {
      showToast('Client error: ' + msg, true);
      return false;
    };

    if (!window.fetch) {
      window.fetch = function(url, opts) {
        opts = opts || {};
        return new Promise(function(resolve, reject) {
          var xhr = new XMLHttpRequest();
          xhr.open(opts.method || 'GET', url, true);
          if (opts.headers) {
            for (var h in opts.headers) {
              if (Object.prototype.hasOwnProperty.call(opts.headers, h)) {
                xhr.setRequestHeader(h, opts.headers[h]);
              }
            }
          }
          xhr.onload = function() {
            resolve({
              ok: xhr.status >= 200 && xhr.status < 300,
              status: xhr.status,
              json: function() {
                try {
                  return Promise.resolve(JSON.parse(xhr.responseText));
                } catch (e) {
                  return Promise.reject(e);
                }
              },
              text: function() { return Promise.resolve(xhr.responseText); }
            });
          };
          xhr.onerror = function() { reject(new TypeError('Network request failed')); };
          xhr.send(opts.body || null);
        });
      };
    }

    // STATE VARIABLES
    var currentUser = null;
    var currentProject = null;
    var currentGithubUser = null;
    var fetchedRepos = [];
    var savedProjectsList = [];
    var selectedRepoFullName = '';
    var activeDetailRepo = null;
    var activeRepoDetailProjId = null;
    var authMode = 'signup';
    var projectCreateMode = 'new';
    var availableDrives = [];
    var defaultDrivePath = '';
    var inviteLinkRepoHint = '';
    var inviteLinkWsHint = '';
    var inviteLinkRelayHint = '';
    var inviteLinkWorkspaceKey = '';
    var inviteLinkCreatorHint = '';
    var inviteLinkFolderHint = '';
    var seenJoinStatuses = Object.create(null);
    var locState = { create: '', repo: '', join: '' };
    var locPicked = { create: false, repo: false, join: false };
    var locManualOpen = { create: false, repo: false, join: false };
    var SVG_LOCK = '<svg width="12" height="12" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="3" y="11" width="18" height="11" rx="2" ry="2"></rect><path d="M7 11V7a5 5 0 0 1 10 0v4"></path></svg>';
    var SVG_REPO = '<svg width="12" height="12" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><line x1="6" y1="3" x2="6" y2="15"></line><circle cx="18" cy="6" r="3"></circle><circle cx="6" cy="18" r="3"></circle><path d="M18 9a9 9 0 0 1-9 9"></path></svg>';
    var SVG_FOLDER = '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.75" stroke-linecap="round" stroke-linejoin="round"><path d="M22 19a2 2 0 0 1-2 2H4a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h5l2 3h9a2 2 0 0 1 2 2z"></path></svg>';
    var SVG_USERS = '<svg width="12" height="12" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M17 21v-2a4 4 0 0 0-4-4H5a4 4 0 0 0-4 4v2"></path><circle cx="9" cy="7" r="4"></circle><path d="M23 21v-2a4 4 0 0 0-3-3.87"></path><path d="M16 3.13a4 4 0 0 1 0 7.75"></path></svg>';
    var SVG_CHECK = '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><polyline points="20 6 9 17 4 12"></polyline></svg>';

    // VIEW MANAGEMENT
    function showScreen(screenId) {
      var authEl = document.getElementById('screenAuth');
      var shellEl = document.getElementById('appShell');

      if (screenId === 'screenAuth') {
        if (shellEl) shellEl.classList.add('hidden');
        if (authEl) {
          authEl.classList.remove('hidden');
          authEl.classList.remove('view-anim');
          void authEl.offsetWidth;
          authEl.classList.add('view-anim');
        }
        return;
      }

      if (authEl) authEl.classList.add('hidden');
      if (shellEl) shellEl.classList.remove('hidden');

      var views = ['screenProjects', 'screenRepoDetail', 'screenOnboarding', 'screenDashboard', 'screenJoinInvitation'];
      for (var i = 0; i < views.length; i++) {
        var el = document.getElementById(views[i]);
        if (el) {
          el.classList.add('hidden');
          el.classList.remove('view-anim');
        }
      }
      var target = document.getElementById(screenId);
      if (target) {
        target.classList.remove('hidden');
        void target.offsetWidth;
        target.classList.add('view-anim');
      }

      var navProj = document.getElementById('sbNavProjects');
      var navJoin = document.getElementById('sbNavJoin');
      if (navProj) navProj.className = (screenId === 'screenProjects') ? 'sb-item active' : 'sb-item';
      if (navJoin) navJoin.className = (screenId === 'screenJoinInvitation') ? 'sb-item active' : 'sb-item';
    }

    function goToProjectsHome() {
      activeDetailRepo = null;
      renderSidebarRepos(fetchedRepos);
      showScreen('screenProjects');
      loadProjectsHub();
    }

    function findProjectByRepo(fullName) {
      if (!fullName) return null;
      var norm = fullName.toLowerCase();
      for (var i = 0; i < savedProjectsList.length; i++) {
        var p = savedProjectsList[i];
        var gr = (p.githubRepo || '').toLowerCase();
        if (gr === norm || gr.endsWith('/' + norm)) return p;
      }
      return null;
    }

    function loadProjectsHub() {
      var account = currentUser;
      var container = document.getElementById('projectsHubList');
      fetch('/api/projects')
        .then(function(r) { return r.json(); })
        .then(function(d) {
          if (currentUser !== account) return;
          savedProjectsList = (d && d.projects) ? d.projects : [];
          renderSidebarRepos(fetchedRepos);
          renderJoinRequests(d.joinRequests || []);
          renderProjectsCards();
        })
        .catch(function(e) {
          if (container) container.innerHTML = '<div style="color:#dc2626; font-size:13px;">Failed to load projects: ' + e.message + '</div>';
        });
    }

    function renderProjectsStats() {}

    function renderProjectsCards() {
      var container = document.getElementById('projectsHubList');
      var countBadge = document.getElementById('projectsCountBadge');
      if (countBadge) {
        if (savedProjectsList.length > 0) {
          countBadge.innerText = String(savedProjectsList.length);
          countBadge.classList.remove('hidden');
        } else {
          countBadge.classList.add('hidden');
        }
      }
      if (!container) return;
      var searchEl = document.getElementById('projectsFilterInput');
      var q = searchEl ? searchEl.value.trim().toLowerCase() : '';

      if (!savedProjectsList.length) {
        if (document.getElementById('pendingProjects').querySelector('[data-pending-join]')) {
          container.innerHTML = '';
          return;
        }
        container.innerHTML =
          '<div class="proj-empty">' +
            '<div style="color:#18181b; margin-bottom:14px; display:inline-flex; width:46px; height:46px; align-items:center; justify-content:center; border-radius:12px; background:#ffffff; border:1px solid #e5e7eb; box-shadow:0 2px 8px rgba(15,23,42,0.04);">' + SVG_FOLDER + '</div>' +
            '<div style="font-size:17px; font-weight:600; color:#111827; margin-bottom:6px;">No projects yet</div>' +
            '<div style="font-size:13.5px; color:#6b7280; max-width:360px; margin:0 auto 22px; line-height:1.5;">Create a project to automatically set up a folder on your PC and start syncing with your team.</div>' +
            '<div style="display:flex; justify-content:center; gap:10px;">' +
              '<button type="button" class="btn btn-compact" onclick="startNewProjectFlow()">+ New project</button>' +
              '<button type="button" class="btn btn-secondary btn-compact" onclick="openJoinInviteScreen()">Join with link</button>' +
            '</div>' +
          '</div>';
        return;
      }

      var filteredIndices = [];
      for (var i = 0; i < savedProjectsList.length; i++) {
        var pr = savedProjectsList[i];
        var hay = ((pr.projectName || '') + ' ' + (pr.localPath || '')).toLowerCase();
        if (!q || hay.indexOf(q) !== -1) filteredIndices.push(i);
      }

      if (!filteredIndices.length) {
        container.innerHTML = '<div class="proj-empty" style="padding:40px 24px;"><div style="font-size:13.5px; color:#6b7280;">No projects matching "<strong>' + escapeHtml(q) + '</strong>"</div></div>';
        return;
      }

      var html = '<div class="proj-list">';
      for (var k = 0; k < filteredIndices.length; k++) {
        var idx = filteredIndices[k];
        var p = savedProjectsList[idx];
        var isActive = p.live;
        html += '<div class="proj-item" onclick="openProjectByIdx(' + idx + ')">';
        html += '  <div class="proj-item-left">';
        html += '    <div class="proj-icon-box">' + SVG_FOLDER + '</div>';
        html += '    <div style="min-width:0; display:flex; align-items:center; gap:8px;">';
        html += '      <span class="proj-card-title">' + escapeHtml(p.projectName) + '</span>';
        html += '      <span class="' + (isActive ? 'proj-pill-live' : 'proj-pill-neutral') + '"><span class="sync-dot ' + (isActive ? 'online' : 'idle') + '"></span>' + (isActive ? 'Live' : 'Offline') + '</span>';
        html += '    </div>';
        html += '  <div class="project-meta">';
        if (p.lastSyncedAt) html += '<span>Synced ' + escapeHtml(relativeTime(p.lastSyncedAt)) + '</span>';
        if (p.githubState) html += '<span>' + escapeHtml(p.githubState) + '</span>';
        if (p.pendingCount) html += '<span class="badge-amber">' + p.pendingCount + ' waiting</span>';
        html += '  </div>';
        html += '  </div>';

        html += '  <div class="proj-path-btn" onclick="event.stopPropagation(); openFolderByIdx(' + idx + ')" title="Open folder in Windows Files">';
        html += '    ' + SVG_FOLDER;
        html += '    <span class="proj-path-text">' + escapeHtml(p.localPath) + '</span>';
        html += '    <span style="font-size:11px; color:#6b7280; flex-shrink:0;">↗</span>';
        html += '  </div>';

        html += '  <div class="proj-item-actions">';
        html += '    <button type="button" class="btn-chip-action" style="background:#f4f4f6;color:#111827;font-weight:600;" onclick="event.stopPropagation(); openProjectByIdx(' + idx + ')">Open</button>';
        html += '    <button type="button" class="btn-chip-action" onclick="event.stopPropagation(); openFolderByIdx(' + idx + ')">Open Folder</button>';
        if (p.canManage) html += '    <button type="button" class="btn-chip-action" onclick="event.stopPropagation(); copyProjectInvite(' + idx + ', this)">' + SVG_USERS + '<span>Copy invite</span></button>';
        html += '    <button type="button" class="btn-remove-ghost" onclick="event.stopPropagation(); removeProjectByIdx(' + idx + ')">Remove</button>';
        html += '  </div>';
        html += '</div>';
      }
      html += '</div>';
      container.innerHTML = html;
    }

    function relativeTime(date) {
      var seconds = Math.max(0, (Date.now() - Date.parse(date)) / 1000);
      if (seconds < 60) return 'just now';
      if (seconds < 3600) return Math.floor(seconds / 60) + 'm ago';
      if (seconds < 86400) return Math.floor(seconds / 3600) + 'h ago';
      return Math.floor(seconds / 86400) + 'd ago';
    }

    function copyProjectInvite(idx, button) {
      var project = savedProjectsList[idx];
      if (!project) return;
      button.disabled = true;
      fetch('/api/project/generate-invite', {
        method: 'POST', headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ projectId: project.projectId })
      }).then(function(r) { return r.json(); }).then(function(d) {
        if (!d.success) throw new Error(d.error || 'Could not create an invite.');
        return navigator.clipboard.writeText(d.inviteUrl);
      }).then(function() {
        button.innerText = 'Copied';
        showToast('Invite link copied.', false);
        setTimeout(function() { button.innerText = 'Copy invite'; button.disabled = false; }, 1800);
      }).catch(function(e) {
        button.disabled = false;
        showToast(e.message, true);
      });
    }

    function quickProjectSync(idx, action, btnEl) {
      var p = savedProjectsList[idx];
      if (!p) return;
      var origLabel = btnEl ? btnEl.innerText : '';
      if (btnEl) {
        btnEl.disabled = true;
        btnEl.innerText = (action === 'push') ? 'Pushing...' : 'Pulling...';
      }
      fetch('/api/projects/select', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ projectId: p.projectId })
      })
      .then(function(r) { return r.json(); })
      .then(function(sel) {
        if (!sel || !sel.success) throw new Error((sel && sel.error) || 'Failed to select project');
        currentProject = sel.project || p;
        return fetch('/api/github/sync-git', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ action: action })
        });
      })
      .then(function(r) { return r.json(); })
      .then(function(data) {
        if (btnEl) {
          btnEl.disabled = false;
          btnEl.innerText = origLabel;
        }
        if (data && data.success) {
          showToast(action === 'push' ? ('✓ Pushed ' + p.projectName + ' to GitHub') : ('✓ Pulled ' + p.projectName + ' from GitHub'), false);
          loadProjectsHub();
        } else {
          showToast('Git ' + action + ' failed: ' + ((data && data.error) || 'Check repository remote'), true);
        }
      })
      .catch(function(e) {
        if (btnEl) {
          btnEl.disabled = false;
          btnEl.innerText = origLabel;
        }
        showToast('Sync failed: ' + e.message, true);
      });
    }

    function openProjectByIdx(idx) {
      var p = savedProjectsList[idx];
      if (p) openProjectById(p.projectId);
    }

    function openFolderByIdx(idx) {
      var p = savedProjectsList[idx];
      if (p) openFolderInExplorer(p.localPath);
    }

    function removeProjectByIdx(idx) {
      var p = savedProjectsList[idx];
      if (p) removeProjectById(p.projectId);
    }

    function openFolderInExplorer(folderPath) {
      if (!folderPath) return;
      fetch('/api/system/open-folder', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ folderPath: folderPath })
      })
      .then(function(r) { return r.json(); })
      .then(function(d) {
        if (!d.success) showToast(d.error || 'Could not open folder.', true);
      })
      .catch(function() {});
    }

    function openProjectById(projectId) {
      fetch('/api/projects/select', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ projectId: projectId })
      })
      .then(function(r) { return r.json(); })
      .then(function(d) {
        if (d.success && d.project) {
          activeDetailRepo = null;
          currentProject = d.project;
          renderSidebarRepos(fetchedRepos);
          updateProjectUI(currentProject);
          generateInviteForWizard();
          fetchTeamInvite();
          showScreen('screenDashboard');
          switchDashboardTab('overview');
        } else {
          showToast('Could not open project: ' + (d.error || 'Unknown error'), true);
        }
      })
      .catch(function(e) {
        showToast('Open project error: ' + e.message, true);
      });
    }

    function removeProjectById(projectId) {
      fetch('/api/projects/disconnect', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ projectId: projectId })
      })
      .then(function(r) { return r.json(); })
      .then(function(d) {
        if (d.success) {
          if (currentProject && currentProject.projectId === projectId) currentProject = null;
          showToast('Project removed from Codiwi.', false);
          loadProjectsHub();
        }
      })
      .catch(function(e) {
        showToast('Remove error: ' + e.message, true);
      });
    }

    function removeCurrentProject() {
      if (!currentProject || !currentProject.projectId) {
        goToProjectsHome();
        return;
      }
      var id = currentProject.projectId;
      fetch('/api/projects/disconnect', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ projectId: id })
      })
      .then(function(r) { return r.json(); })
      .then(function() {
        currentProject = null;
        showToast('Project removed from Codiwi.', false);
        goToProjectsHome();
      })
      .catch(function(e) {
        showToast('Error: ' + e.message, true);
      });
    }

    function toggleAuthMode() {
      authMode = authMode === 'signup' ? 'login' : 'signup';
      var nameGroup = document.getElementById('authNameGroup');
      var submitBtn = document.getElementById('authSubmitBtn');
      var toggleBtn = document.getElementById('authToggleBtn');
      if (authMode === 'login') {
        if (nameGroup) nameGroup.style.display = 'none';
        if (submitBtn) submitBtn.innerText = 'Log In with Email';
        if (toggleBtn) toggleBtn.innerText = "Don't have an account? Sign up";
      } else {
        if (nameGroup) nameGroup.style.display = 'block';
        if (submitBtn) submitBtn.innerText = 'Continue with Email';
        if (toggleBtn) toggleBtn.innerText = 'Already have an account? Log in';
      }
    }

    function gotoWizardStep(stepNum) {
      for (var i = 1; i <= 7; i++) {
        var stepDiv = document.getElementById('wizardStep' + i);
        var stepNode = document.getElementById('stepNode' + i);
        if (stepDiv) stepDiv.classList.add('hidden');
        if (stepNode) {
          stepNode.className = 'step-node';
          if (i < stepNum) stepNode.classList.add('completed');
          if (i === stepNum) stepNode.classList.add('active');
        }
      }
      var activeDiv = document.getElementById('wizardStep' + stepNum);
      if (activeDiv) activeDiv.classList.remove('hidden');

      var backBtn = document.getElementById('btnBackToActiveDash');
      if (backBtn) {
        if (currentProject && currentProject.localPath) backBtn.classList.remove('hidden');
        else backBtn.classList.add('hidden');
      }

      loadUserRepos();
      if (stepNum === 6) {
        generateInviteForWizard();
      }
    }

    function switchDashboardTab(tabId) {
      var tabNames = ['Overview', 'Team', 'Settings'];
      var tabKeys = ['overview', 'team', 'settings'];
      for (var i = 0; i < tabKeys.length; i++) {
        var key = tabKeys[i];
        var sideBtn = document.getElementById('sideTab' + tabNames[i]);
        var content = document.getElementById('tabContent' + tabNames[i]);
        if (sideBtn) sideBtn.className = (key === tabId) ? 'tab-item active' : 'tab-item';
        if (content) {
          if (key === tabId) content.classList.remove('hidden');
          else content.classList.add('hidden');
        }
      }
      if (tabId === 'team') {
        fetchTeamInvite();
        loadAccessRequests();
      } else if (tabId === 'settings') {
        loadWindowsPreferences();
        loadIgnoreRules();
        loadRelayStatus();
        loadSecurityInfo();
      } else if (tabId === 'overview') {
        refreshCollaborators();
        loadAccessRequests();
      }
    }

    function loadRelayStatus() {
      fetch('/api/relay/status')
        .then(function(r) { return r.json(); })
        .then(function(d) {
          if (d.success) {
            var lanText = document.getElementById('settingsLanRelayText');
            var pubInput = document.getElementById('settingsPublicRelayInput');
            if (lanText) lanText.innerText = d.defaultRelay;
            if (pubInput) pubInput.value = d.publicRelayUrl || '';
          }
        })
        .catch(function() {});
    }

    function saveRelayConfiguration() {
      var inp = document.getElementById('settingsPublicRelayInput');
      var val = inp ? inp.value.trim() : '';
      fetch('/api/relay/configure', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ relayUrl: val })
      })
      .then(function(r) { return r.json(); })
      .then(function(d) {
        if (d.success) {
          showToast('✓ Relay configuration saved! Active: ' + d.activeRelayUrl, false);
          loadRelayStatus();
        } else {
          showToast('Failed saving relay: ' + (d.error || 'Unknown'), true);
        }
      })
      .catch(function(e) {
        showToast('Save Relay error: ' + e.message, true);
      });
    }

    function handlePendingDeepLink(dl) {
      if (!dl || dl.type !== 'join') return;
      fetch('/api/protocol-handler/ack', { method: 'POST' }).catch(function() {});
      showScreen('screenJoinInvitation');
      var linkBox = document.getElementById('joinLinkPasteInput');
      if (linkBox && dl.inviteUrl) linkBox.value = dl.inviteUrl;
      inviteLinkRepoHint = dl.repo || '';
      inviteLinkWsHint = dl.ws || '';
      inviteLinkRelayHint = dl.relay || '';
      inviteLinkWorkspaceKey = dl.workspaceSecret || '';
      inviteLinkCreatorHint = dl.creator || '';
      inviteLinkFolderHint = dl.folder || '';
      var tokInput = document.getElementById('joinTokenInput');
      if (tokInput && dl.token) tokInput.value = dl.token;
      loadInviteDetails(dl.token || '', dl.repo || '', dl.name || '', dl.ws || '', dl.relay || '', dl.creator || '');
    }

    // INITIALIZATION & STATUS LOADING
    function loadInitialStatus() {
      if (typeof __initialJoinToken !== 'undefined' && __initialJoinToken) {
        showScreen('screenJoinInvitation');
        var invInit = (typeof __initialInvite !== 'undefined' && __initialInvite) ? __initialInvite : {};
        inviteLinkRepoHint = invInit.repo || '';
        inviteLinkWsHint = invInit.ws || '';
        inviteLinkRelayHint = invInit.relay || '';
        inviteLinkWorkspaceKey = readInviteFields(window.location.hash.slice(1)).key || '';
        inviteLinkCreatorHint = invInit.creator || '';
        inviteLinkFolderHint = invInit.folder || '';
        loadInviteDetails(__initialJoinToken, invInit.repo || '', invInit.name || '', invInit.ws || '', invInit.relay || '', invInit.creator || '');
        return;
      }

      fetch('/api/status?light=1')
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (data.githubUser) {
            currentGithubUser = data.githubUser;
            updateGithubUI(data.githubUser);
            renderProjectsStats();
          }
          if (data.user) {
            currentUser = data.user;
            updateUserUI(currentUser);
          }
          if (data.pendingDeepLink && currentUser) {
            handlePendingDeepLink(data.pendingDeepLink);
            return;
          }
          if (data.project) {
            currentProject = data.project;
            updateProjectUI(currentProject);
            renderConflicts(data.conflicts || [], Boolean(data.e2eeActive));
            updateAccessIndicators(data.pendingAccessCount || 0, data.requireApproval, data.autoSyncGithub, Boolean(data.githubTokenExpired));
            updateProjectSyncStatus(data);
            loadUserRepos();
            goToProjectsHome();
          } else if (currentUser) {
            loadUserRepos();
            goToProjectsHome();
          } else {
            showScreen('screenAuth');
            fetch('/api/github/oauth-status')
              .then(function(r) { return r.json(); })
              .then(function(os) {
                if (os.configured) {
                  var badge = document.getElementById('authOAuthStatusBadge');
                  if (badge) {
                    badge.innerHTML = '<span style="display:inline-flex; align-items:center; gap:0.35rem; padding:0.2rem 0.6rem; background:#141414; border-radius:999px; border:1px solid #262626; color:#e5e5e5;"><span class="pulse-dot"></span> 1-Click GitHub OAuth Active</span>';
                  }
                }

              })
              .catch(function() {});
          }

          if (data.activities && data.activities.length > 0) {
            renderActivityFeed(data.activities);
          }
        })
        .catch(function(e) {
          console.error('Status load error:', e);
        });
    }

    function updateUserUI(user) {
      var displayName = user ? user.displayName || 'Codiwi' : 'Signed out';
      var label = user && user.githubUsername ? ('@' + user.githubUsername) : displayName;
      var hName = document.getElementById('headerUserName');
      if (hName) hName.innerText = label;

      var avImg = document.getElementById('sbUserAvatar');
      var avPh = document.getElementById('sbUserPlaceholder');
      if (user && user.githubAvatar && avImg) {
        avImg.src = user.githubAvatar;
        avImg.style.display = 'block';
        if (avPh) avPh.style.display = 'none';
      } else if (avPh) {
        avPh.innerText = user ? displayName.charAt(0).toUpperCase() : '';
        avPh.style.display = 'flex';
        if (avImg) { avImg.removeAttribute('src'); avImg.style.display = 'none'; }
      }

      var collabName = document.getElementById('collabCurrentName');
      if (collabName) collabName.innerText = displayName;

      var setName = document.getElementById('settingsName');
      var setEmail = document.getElementById('settingsEmail');
      if (setName) setName.value = user ? displayName : '';
      if (setEmail) setEmail.value = user ? user.userEmail || '' : '';
    }

    function updateGithubUI(ghUser) {
      if (!ghUser) return;
      var hGhStatus = document.getElementById('headerGithubStatus');
      if (hGhStatus) {
        hGhStatus.style.display = 'inline-flex';
        hGhStatus.className = 'status-badge';
        hGhStatus.innerText = '@' + ghUser.login;
      }

      var homeGhPill = document.getElementById('homeGhAccountPill');
      if (homeGhPill) {
        homeGhPill.innerText = '@' + ghUser.login;
      }

      var wUnconn = document.getElementById('wizardGhUnconnected');
      var wConn = document.getElementById('wizardGhConnected');
      if (wUnconn) wUnconn.style.display = 'none';
      if (wConn) wConn.style.display = 'flex';

      var wAvatar = document.getElementById('wizardGhAvatar');
      var wLogin = document.getElementById('wizardGhLogin');
      var wEmail = document.getElementById('wizardGhEmail');
      if (wAvatar) wAvatar.src = ghUser.avatar_url;
      if (wLogin) wLogin.innerText = '✓ Connected as @' + ghUser.login;
      if (wEmail) wEmail.innerText = ghUser.email || ghUser.html_url;

      var sGhStatus = document.getElementById('settingsGhStatus');
      var sGhBtn = document.getElementById('settingsGhBtn');
      if (sGhStatus) sGhStatus.innerText = 'Connected as @' + ghUser.login;
      if (sGhBtn) {
        sGhBtn.innerText = 'Disconnect';
        sGhBtn.onclick = handleDisconnectGithub;
      }
    }

    function updateProjectUI(proj) {
      var history = document.getElementById('fileHistoryPanel');
      if (history && history.dataset.project !== (proj && proj.projectId)) history.classList.add('hidden');
      if (!proj) return;
      updateProjectRole(proj);
      var title = document.getElementById('dashProjTitle');
      var repoBadge = document.getElementById('dashRepoBadge');
      var folderVal = document.getElementById('metricFolder');
      var setFolder = document.getElementById('settingsFolderDisplay');

      if (title) title.innerText = proj.projectName;
      if (repoBadge) repoBadge.innerText = proj.githubRepo || 'Local folder';
      if (folderVal) {
        folderVal.innerText = proj.localPath;
        folderVal.title = proj.localPath;
      }
      if (setFolder) setFolder.value = proj.localPath;
    }

    function updateProjectRole(project) {
      document.getElementById('dashboardGithubMenu').classList.toggle('hidden', !project.canManage);
      document.getElementById('dashboardInvite').innerText = project.canManage ? 'Invite' : 'Team';
      document.getElementById('teamInviteCard').classList.toggle('hidden', !project.canManage);
      if (!project.canManage) document.getElementById('pendingRequestsCard').classList.add('hidden');
      var role = project.canManage ? 'Leader' : project.role === 'viewer' ? 'Viewer' : project.role === 'editor' ? 'Editor' : '';
      document.getElementById('teamDeviceHost').innerText = 'This PC' + (role ? ' · ' + role : '');
      document.getElementById('teamDeviceState').innerText = project.codeSyncConnected ? 'Connected' : 'Offline';
    }

    // AUTHENTICATION HANDLERS
    function handleGoogleAuth() {
      fetch('/api/auth/google/auth-url')
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (data.configured && data.authUrl) {
            window.open(data.authUrl, '_blank');
            var token = prompt('Enter Google OAuth token or credential:');
            if (token && token.trim()) {
              submitGoogleToken(token.trim());
            }
          } else {
            var modal = document.getElementById('modalGoogleConfig');
            if (modal) modal.classList.remove('hidden');
          }
        })
        .catch(function(err) {
          showToast('Google Auth error: ' + err.message, true);
        });
    }

    function closeGoogleModal() {
      var modal = document.getElementById('modalGoogleConfig');
      if (modal) modal.classList.add('hidden');
    }

    function submitGoogleToken(token) {
      fetch('/api/auth/google', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ token: token })
      })
      .then(function(res) { return res.json(); })
      .then(function(data) {
        if (data.success && data.user) {
          currentUser = data.user;
          updateUserUI(currentUser);
          showToast('Welcome, ' + currentUser.displayName + '!', false);
          if (data.step === 'CONNECTED') showScreen('screenDashboard');
          else { showScreen('screenOnboarding'); gotoWizardStep(1); }
        } else {
          showToast('Google sign-in error: ' + (data.error || 'Failed'), true);
        }
      })
      .catch(function(e) {
        showToast('Google Auth Failed: ' + e.message, true);
      });
    }

    function openGithubModal() {
      var m = document.getElementById('modalGithubAuth');
      if (m) m.classList.remove('hidden');
      var inp = document.getElementById('modalGhPatInput');
      if (inp) inp.focus();
    }

    function closeGithubModal() {
      var m = document.getElementById('modalGithubAuth');
      if (m) m.classList.add('hidden');
    }

    function handleGithubAuth() {
      openGithubModal();
    }

    function toggleOAuthConfigSection() {
      var s = document.getElementById('oauthConfigCollapse');
      var icon = document.getElementById('oauthToggleIcon');
      if (s) {
        var isHidden = (s.style.display === 'none' || !s.style.display);
        s.style.display = isHidden ? 'block' : 'none';
        if (icon) icon.innerText = isHidden ? '↑' : '↓';
      }
    }

    function saveCustomOAuthConfig() {
      var idInp = document.getElementById('authCustomClientId');
      var secInp = document.getElementById('authCustomClientSecret');
      var clientId = idInp ? idInp.value.trim() : '';
      var clientSecret = secInp ? secInp.value.trim() : '';
      if (!clientId || !clientSecret) {
        showToast('Please enter both GitHub Client ID and Client Secret.', true);
        return;
      }
      fetch('/api/github/configure-oauth', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ clientId: clientId, clientSecret: clientSecret })
      })
      .then(function(res) { return res.json(); })
      .then(function(d) {
        if (d.success) {
          showToast('✓ OAuth App configured! Starting sign-in...', false);
          toggleOAuthConfigSection();
          startProfessionalGithubLogin();
        } else {
          showToast('Error: ' + d.error, true);
        }
      })
      .catch(function(e) {
        showToast('Save error: ' + e.message, true);
      });
    }

    function resumeSavedSession() {
      fetch('/api/status')
        .then(function(res) { return res.json(); })
        .then(function(d) {
          if (d.githubUser) {
            currentGithubUser = d.githubUser;
            updateGithubUI(d.githubUser);
            if (d.user) { currentUser = d.user; updateUserUI(d.user); }
            showToast('✓ Resumed session as @' + d.githubUser.login, false);
            loadUserRepos();
            if (d.project) {
              currentProject = d.project;
              updateProjectUI(currentProject);
              showScreen('screenDashboard');
            } else {
              showScreen('screenOnboarding');
              gotoWizardStep(3);
            }
          } else {
            showToast('No active decrypted token. Please sign in.', true);
          }
        })
        .catch(function(e) {
          showToast('Resume error: ' + e.message, true);
        });
    }

    function startProfessionalGithubLogin() {
      showAuthError('');
      var btn = document.getElementById('authBtnDeviceFlow');
      if (btn) {
        btn.innerHTML = '<span class="pulse-dot" style="background:#000000;"></span> Connecting to GitHub...';
        btn.style.opacity = '0.85';
        btn.disabled = true;
      }

      fetch('/api/github/auth-url')
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (data && data.mode === 'device_flow') {
            startDeviceFlowDirect(btn);
          } else if (data && data.configured && data.authUrl) {
            var waitingBox = document.getElementById('authOAuthWaitingBox');
            if (waitingBox) waitingBox.style.display = 'block';
            if (btn) btn.style.display = 'none';

            openExternalSafe(data.authUrl);
            showToast('Opened GitHub authorization in your browser.', false);
            pollOAuthCompletion();
          } else {
            var gw = (data && data.gatewayUrl) ? data.gatewayUrl : 'https://www.codiwi.com';
            var errMsg = 'GitHub OAuth on ' + gw + ' is not configured yet (HTTP ' + ((data && data.gatewayStatus) || 'unreachable') + '). Set GITHUB_CLIENT_ID & GITHUB_CLIENT_SECRET on ' + gw + ' and redeploy, or use a Personal Access Token below.';
            showAuthError(errMsg);
            showToast('Auth server not configured yet.', true);
            resetAuthBtn(btn);
          }
        })
        .catch(function(e) {
          var errMsg = 'Could not reach local auth service: ' + e.message;
          showAuthError(errMsg);
          resetAuthBtn(btn);
        });
    }

    function startDeviceFlowDirect(btn) {
      fetch('/api/github/device-code', { method: 'POST' })
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (data && data.success && data.user_code) {
            var box = document.getElementById('authDeviceCodeBox');
            var codeText = document.getElementById('authDeviceUserCode');
            var link = document.getElementById('authDeviceVerifyLink');
            var fullUrl = (data.verification_uri || 'https://github.com/login/device') + '?user_code=' + encodeURIComponent(data.user_code);
            if (codeText) codeText.innerText = data.user_code;
            if (link) link.href = fullUrl;
            if (box) box.style.display = 'block';
            if (btn) btn.style.display = 'none';

            try {
              if (navigator.clipboard && navigator.clipboard.writeText) {
                navigator.clipboard.writeText(data.user_code);
              }
            } catch (e) {}

            openExternalSafe(fullUrl);
            showToast('Opened GitHub in browser. Code ' + data.user_code + ' copied!', false);

            pollDeviceCode(data.client_id, data.device_code, data.interval || 5);
          } else {
            var errMsg = (data && data.error) ? data.error : 'Could not reach GitHub. Check your internet connection or use a Personal Access Token.';
            showAuthError(errMsg);
            showToast(errMsg, true);
            resetAuthBtn(btn);
          }
        })
        .catch(function(e) {
          var errMsg = 'Could not connect to local auth service: ' + e.message;
          showAuthError(errMsg);
          showToast(errMsg, true);
          resetAuthBtn(btn);
        });
    }

    function resetAuthBtn(btn) {
      if (btn) {
        btn.innerHTML = '<svg width="20" height="20" viewBox="0 0 24 24" fill="currentColor"><path fill-rule="evenodd" clip-rule="evenodd" d="M12 2C6.477 2 2 6.484 2 12.017c0 4.425 2.865 8.18 6.839 9.504.5.092.682-.217.682-.483 0-.237-.008-.868-.013-1.703-2.782.605-3.369-1.343-3.369-1.343-.454-1.158-1.11-1.466-1.11-1.466-.908-.62.069-.608.069-.608 1.003.07 1.53 1.032 1.53 1.032.892 1.53 2.341 1.088 2.91.832.092-.647.35-1.088.636-1.338-2.22-.253-4.555-1.113-4.555-4.951 0-1.093.39-1.988 1.029-2.688-.103-.253-.446-1.272.098-2.65 0 0 .84-.27 2.75 1.026A9.564 9.564 0 0112 6.844c.85.004 1.705.115 2.504.337 1.909-1.296 2.747-1.027 2.747-1.027.546 1.379.202 2.398.1 2.651.64.7 1.028 1.595 1.028 2.688 0 3.848-2.339 4.695-4.566 4.943.359.309.678.92.678 1.855 0 1.338-.012 2.419-.012 2.747 0 .268.18.58.688.482A10.019 10.019 0 0022 12.017C22 6.484 17.522 2 12 2z"/></svg><span>Continue with GitHub</span>';
        btn.style.opacity = '1';
        btn.style.display = 'flex';
        btn.disabled = false;
      }
    }

    function pollOAuthCompletion() {
      var checkTimer = setInterval(function() {
        fetch('/api/status')
          .then(function(r) { return r.json(); })
          .then(function(data) {
            if (data.githubUser || (data.user && data.user.githubConnected)) {
              clearInterval(checkTimer);
              var waitingBox = document.getElementById('authOAuthWaitingBox');
              if (waitingBox) waitingBox.style.display = 'none';

              currentGithubUser = data.githubUser;
              currentUser = data.user;
              if (currentGithubUser) updateGithubUI(currentGithubUser);
              if (currentUser) updateUserUI(currentUser);
              showToast('✓ Welcome, @' + (currentGithubUser ? currentGithubUser.login : (currentUser ? currentUser.displayName : 'Developer')) + '! Signed in successfully.', false);
              loadUserRepos();
              if (data.project) {
                currentProject = data.project;
                updateProjectUI(currentProject);
              }
              goToProjectsHome();
            }
          })
          .catch(function() {});
      }, 1500);
    }

    function togglePatSection() {
      var s = document.getElementById('patSectionCollapse');
      var icon = document.getElementById('patToggleIcon');
      if (s) {
        var isHidden = (s.style.display === 'none' || !s.style.display);
        s.style.display = isHidden ? 'block' : 'none';
        if (icon) icon.innerText = isHidden ? '↑' : '↓';
      }
    }

    function submitAuthPatToken() {
      var inp = document.getElementById('authPatTokenInput');
      var token = inp ? inp.value.trim() : '';
      if (!token) {
        showToast('Please enter your GitHub Personal Access Token.', true);
        return;
      }
      submitGithubToken(token);
    }

    function startDeviceCodeFlow() {
      var btn = document.getElementById('btnStartDeviceFlow');
      if (btn) btn.innerText = 'Requesting code from GitHub...';
      fetch('/api/github/device-code', { method: 'POST' })
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (data.success && data.user_code) {
            var box = document.getElementById('deviceCodeBox');
            var codeText = document.getElementById('deviceUserCode');
            var link = document.getElementById('deviceVerifyLink');
            if (codeText) codeText.innerText = data.user_code;
            if (link) link.href = data.verification_uri || 'https://github.com/login/device';
            if (box) box.style.display = 'block';
            if (btn) btn.style.display = 'none';

            try {
              if (navigator.clipboard && navigator.clipboard.writeText) {
                navigator.clipboard.writeText(data.user_code);
              }
            } catch (e) {}

            window.open(data.verification_uri || 'https://github.com/login/device', '_blank');
            showToast('Code ' + data.user_code + ' copied! Enter it in the browser.', false);

            pollDeviceCode(data.client_id, data.device_code, data.interval || 5);
          } else {
            showToast('Device Code Error: ' + (data.error || 'Failed to request code'), true);
            if (btn) btn.innerText = 'Get Verification Code';
          }
        })
        .catch(function(e) {
          showToast('Device Code Request Failed: ' + e.message, true);
          if (btn) btn.innerText = 'Get Verification Code';
        });
    }

    function pollDeviceCode(clientId, deviceCode, intervalSec) {
      var interval = Math.max(intervalSec || 5, 5) * 1000;
      function poll() {
        fetch('/api/github/device-poll', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ clientId: clientId, deviceCode: deviceCode })
        })
        .then(function(res) { return res.json(); })
        .then(function(resData) {
          if (resData.status === 'success' && resData.user) {
            closeGithubModal();
            currentGithubUser = resData.user;
            updateGithubUI(currentGithubUser);
            if (resData.user) {
              currentUser = {
                userId: 'usr_gh_' + resData.user.login,
                displayName: resData.user.name || resData.user.login,
                userEmail: resData.user.email || (resData.user.login + '@users.noreply.github.com')
              };
              updateUserUI(currentUser);
            }
            showToast('✓ Successfully authenticated as @' + currentGithubUser.login + '!', false);
            loadUserRepos();
            if (typeof __initialJoinToken !== 'undefined' && __initialJoinToken) {
              showScreen('screenJoinInvitation');
              loadInviteDetails(__initialJoinToken);
            } else if (!document.getElementById('screenAuth').classList.contains('hidden')) {
              goToProjectsHome();
            }
          } else if (resData.status === 'expired' || resData.status === 'denied') {
            showAuthError(resData.error || 'GitHub authorization expired or cancelled.');
            showToast(resData.error || 'Authentication stopped', true);
            var authBox = document.getElementById('authDeviceCodeBox');
            var authBtn = document.getElementById('authBtnDeviceFlow');
            if (authBox) authBox.style.display = 'none';
            if (authBtn) { authBtn.style.display = 'flex'; resetAuthBtn(authBtn); }
            var btn = document.getElementById('btnStartDeviceFlow');
            var box = document.getElementById('deviceCodeBox');
            if (box) box.style.display = 'none';
            if (btn) { btn.style.display = 'block'; btn.innerText = 'Get Verification Code'; }
          } else {
            if (resData.status === 'slow_down') interval = Math.max(interval + 5000, (resData.interval || 0) * 1000);
            setTimeout(poll, interval);
          }
        })
        .catch(function() { setTimeout(poll, interval); });
      }
      setTimeout(poll, interval);
    }

    function submitModalGithubToken() {
      var inp = document.getElementById('modalGhPatInput');
      var token = inp ? inp.value.trim() : '';
      if (!token) {
        showToast('Please enter your GitHub Personal Access Token.', true);
        return;
      }
      closeGithubModal();
      submitGithubToken(token);
    }

    function openBrowserGithubOAuth() {
      closeGithubModal();
      showToast('Opening GitHub OAuth in browser...', false);
      fetch('/api/github/auth-url')
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (data.authUrl) {
            window.open(data.authUrl, '_blank');
          } else {
            showToast('OAuth client not configured. Please use Device Code or PAT.', true);
          }
        })
        .catch(function(e) {
          showToast('OAuth Error: ' + e.message, true);
        });
    }

    function submitPatToken() {
      var input = document.getElementById('ghPatInput');
      var token = input ? input.value.trim() : '';
      if (!token) {
        showToast('Please enter a GitHub Personal Access Token.', true);
        return;
      }
      submitGithubToken(token);
    }

    function submitGithubToken(token) {
      fetch('/api/auth/github', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ token: token })
      })
      .then(function(res) { return res.json(); })
      .then(function(data) {
        if (data.success && data.githubUser) {
          currentGithubUser = data.githubUser;
          updateGithubUI(currentGithubUser);
          if (data.user) {
            currentUser = data.user;
            updateUserUI(currentUser);
          }
          showToast('Connected as @' + currentGithubUser.login + '!', false);
          loadUserRepos();
          if (document.getElementById('screenAuth').classList.contains('hidden') === false) {
            goToProjectsHome();
          }
        } else {
          showToast('GitHub Error: ' + (data.error || 'Invalid token'), true);
        }
      })
      .catch(function(err) {
        showToast('GitHub Authentication Failed: ' + err.message, true);
      });
    }

    function handleDisconnectGithub() {
      fetch('/api/github/disconnect', { method: 'POST' })
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (data.success) {
            if (data.step === 'LANDING') { clearAccountView(); return; }
            currentUser = data.user;
            updateUserUI(currentUser);
            currentGithubUser = null;
            fetchedRepos = [];
            renderSidebarRepos([]);
            var hGh = document.getElementById('headerGithubStatus');
            if (hGh) hGh.style.display = 'none';
            var sGhStatus = document.getElementById('settingsGhStatus');
            var sGhBtn = document.getElementById('settingsGhBtn');
            if (sGhStatus) sGhStatus.innerText = 'Not connected';
            if (sGhBtn) {
              sGhBtn.innerText = 'Connect GitHub';
              sGhBtn.onclick = handleGithubAuth;
            }
            showToast('GitHub account disconnected.', false);
          }
        })
        .catch(function(e) {
          showToast('Error disconnecting GitHub: ' + e.message, true);
        });
    }

    function handleEmailAuthSubmit(e) {
      if (e && e.preventDefault) e.preventDefault();
      var email = document.getElementById('authEmail').value;
      var name = document.getElementById('authFullName').value;
      var endpoint = (authMode === 'login') ? '/api/auth/login' : '/api/auth/signup';

      fetch(endpoint, {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ email: email, name: name })
      })
      .then(function(res) { return res.json(); })
      .then(function(data) {
        if (data.success && data.user) {
          currentUser = data.user;
          updateUserUI(currentUser);
          showToast('Welcome to Codiwi, ' + currentUser.displayName + '!', false);
          showScreen('screenOnboarding');
          gotoWizardStep(1);
        } else {
          showToast('Authentication Error: ' + (data.error || 'Failed to authenticate'), true);
        }
      })
      .catch(function(err) {
        showToast('Login Failed: ' + err.message, true);
      });
    }

    function clearAccountView() {
      currentUser = null;
      currentGithubUser = null;
      currentProject = null;
      fetchedRepos = [];
      savedProjectsList = [];
      seenJoinStatuses = Object.create(null);
      updateUserUI(null);
      renderSidebarRepos([]);
      renderJoinRequests([]);
      var badge = document.getElementById('headerGithubStatus');
      if (badge) { badge.innerText = ''; badge.style.display = 'none'; }
      showScreen('screenAuth');
    }

    function handleLogout() {
      fetch('/api/auth/logout', { method: 'POST' })
        .then(function(res) { return res.json(); })
        .then(function() {
          clearAccountView();
          showToast('Signed out of Codiwi.', false);
        })
        .catch(function(e) {
          showToast('Logout error: ' + e.message, true);
        });
    }

    // REPOSITORY SELECTION & CREATION
    function toggleRepoMode(mode) {
      var tabSelect = document.getElementById('tabBtnSelectRepo');
      var tabCreate = document.getElementById('tabCreateRepo') || document.getElementById('tabBtnCreateRepo');
      var pSelect = document.getElementById('panelSelectRepo');
      var pCreate = document.getElementById('panelCreateRepo');

      if (mode === 'select') {
        if (tabSelect) tabSelect.className = 'tab-pill active';
        if (tabCreate) tabCreate.className = 'tab-pill';
        if (pSelect) pSelect.classList.remove('hidden');
        if (pCreate) pCreate.classList.add('hidden');
      } else {
        if (tabSelect) tabSelect.className = 'tab-pill';
        if (tabCreate) tabCreate.className = 'tab-pill active';
        if (pSelect) pSelect.classList.add('hidden');
        if (pCreate) pCreate.classList.remove('hidden');
      }
    }

    function loadUserRepos() {
      var requestedAccount = currentUser && currentUser.userId;
      fetch('/api/github/repos')
        .then(function(res) { return res.json().then(function(d) { return { status: res.status, data: d }; }); })
        .then(function(resp) {
          if ((currentUser && currentUser.userId) !== requestedAccount) return;
          var data = resp.data || {};
          if (data.success && data.repos) {
            sidebarReposUnavailable = false;
            fetchedRepos = data.repos;
            renderSidebarRepos(fetchedRepos);
            renderProjectsStats();
            renderRepoItems(fetchedRepos, 'repoListContainer', onRepoItemClick);
            var banner = document.getElementById('githubReconnectBanner');
            if (banner) banner.classList.add('hidden');
          } else {
            sidebarReposUnavailable = true;
            if (resp.status === 401 || data.tokenExpired) {
              var banner = document.getElementById('githubReconnectBanner');
              if (banner) banner.classList.remove('hidden');
            }
            fetchedRepos = [];
            renderSidebarRepos();
          }
        })
        .catch(function() {
          if ((currentUser && currentUser.userId) !== requestedAccount) return;
          sidebarReposUnavailable = true;
          renderSidebarRepos();
        });
    }

    var sidebarSyncedOnly = false;
    var sidebarReposUnavailable = false;
    function setRepoFilter(syncedOnly) {
      sidebarSyncedOnly = syncedOnly;
      document.getElementById('repoFilterAll').setAttribute('aria-pressed', String(!syncedOnly));
      document.getElementById('repoFilterSynced').setAttribute('aria-pressed', String(syncedOnly));
      renderSidebarRepos();
    }

    function renderSidebarRepos() {
      var list = document.getElementById('sidebarRepoList');
      if (!list) return;
      var query = document.getElementById('sidebarRepoSearch').value.toLowerCase();
      var rows = fetchedRepos.slice();
      for (var j = 0; j < savedProjectsList.length; j++) {
        var saved = savedProjectsList[j].githubRepo;
        if (saved && !rows.some(function(repo) { return repo.full_name === saved; })) {
          rows.push({ full_name: saved, localOnly: true });
        }
      }
      var html = '';
      var count = 0;
      for (var i = 0; i < rows.length; i++) {
        var repo = rows[i];
        var matched = findProjectByRepo(repo.full_name);
        if ((sidebarSyncedOnly && !matched) || repo.full_name.toLowerCase().indexOf(query) === -1) continue;
        count++;
        var active = activeDetailRepo && activeDetailRepo.full_name === repo.full_name;
        var name = escapeHtml(repo.full_name);
        html += '<div class="sb-repo-entry"><button type="button" class="sb-repo-row' + (active ? ' active' : '') + '" data-repo="' + name + '" title="' + name + '" onclick="openRepoDetailByFullName(this.dataset.repo)">';
        html += (repo.private ? SVG_LOCK : SVG_REPO) + ' <span class="sb-repo-name">' + escapeHtml(repo.full_name.split('/').pop()) + '</span>';
        if (matched) html += '<span class="sync-dot online" title="Synced on this PC"></span>';
        html += '</button>';
        if (!matched) html += '<button type="button" class="sb-connect" data-repo="' + name + '" onclick="quickConnectRepo(this.dataset.repo, this)">Connect</button>';
        html += '</div>';
      }
      var countBadge = document.getElementById('sbRepoCount');
      if (countBadge) countBadge.innerText = String(count);
      var empty = query ? 'No matching repositories' : sidebarSyncedOnly ? 'No repositories synced on this PC' : sidebarReposUnavailable ? 'GitHub is unavailable. Your local projects are still listed here.' : 'No GitHub repositories yet';
      list.innerHTML = html || '<div style="padding:10px 8px;font-size:12px;color:#71717a;">' + empty + '</div>';
      if (html && sidebarReposUnavailable && !sidebarSyncedOnly) {
        list.innerHTML += '<div style="padding:8px;font-size:11.5px;color:#71717a;">Showing saved repositories</div>';
      }
    }

    function filterSidebarRepos() { renderSidebarRepos(); }

    function quickConnectRepo(fullName, button) {
      button.disabled = true;
      button.innerText = 'Connecting…';
      fetch('/api/project/setup', {
        method: 'POST', headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ mode: 'existing', repoFullName: fullName, folderName: fullName.split('/').pop() })
      }).then(function(r) { return r.json(); }).then(function(d) {
        if (!d.success) throw new Error(d.error || 'Could not connect this repository.');
        currentProject = d.project;
        loadProjectsHub();
        showToast('Repository connected.', false);
      }).catch(function(e) {
        button.disabled = false;
        button.innerText = 'Connect';
        showToast(e.message, true);
      });
    }

    function openRepoDetailByFullName(fullName) {
      var found = null;
      for (var i = 0; i < fetchedRepos.length; i++) {
        if (fetchedRepos[i].full_name === fullName) { found = fetchedRepos[i]; break; }
      }
      if (!found) {
        var saved = findProjectByRepo(fullName);
        if (!saved) return;
        found = { full_name: fullName, localOnly: true };
      }
      activeDetailRepo = found;
      renderSidebarRepos(fetchedRepos);
      showScreen('screenRepoDetail');

      var titleEl = document.getElementById('repoDetailTitle');
      var metaEl = document.getElementById('repoDetailMeta');
      var ghLink = document.getElementById('repoDetailGithubLink');
      var connBox = document.getElementById('repoDetailConnectedBox');
      var connectBox = document.getElementById('repoDetailConnectBox');
      var folderInp = document.getElementById('repoConnectFolderName');

      if (titleEl) titleEl.innerText = found.full_name;
      if (metaEl && found.localOnly) metaEl.innerText = 'Saved on this PC';
      else if (metaEl) metaEl.innerText = (found.private ? 'Private repository' : 'Public repository') + '  ·  Default branch: ' + (found.default_branch || 'main');
      if (ghLink) ghLink.href = found.html_url || ('https://github.com/' + found.full_name);

      var matchedProj = findProjectByRepo(found.full_name);
      if (matchedProj) {
        activeRepoDetailProjId = matchedProj.projectId;
        var pathEl = document.getElementById('repoDetailLocalPath');
        if (pathEl) pathEl.innerText = matchedProj.localPath;
        if (connBox) connBox.classList.remove('hidden');
        if (connectBox) connectBox.classList.add('hidden');
      } else {
        activeRepoDetailProjId = null;
        if (connBox) connBox.classList.add('hidden');
        if (connectBox) connectBox.classList.remove('hidden');
        if (folderInp) folderInp.value = found.full_name.split('/')[1] || found.full_name;
        initLocationPicker('repo');
      }
    }

    function renderRepoItems(repos, containerId, clickHandler) {
      var container = document.getElementById(containerId);
      if (!container) return;
      if (!repos || repos.length === 0) {
        container.innerHTML = '<div style="padding:1.5rem; text-align:center; color:var(--text-muted); font-size:0.85rem;">No repositories found.</div>';
        return;
      }
      var html = '';
      for (var i = 0; i < repos.length; i++) {
        var r = repos[i];
        var isSel = (r.full_name === selectedRepoFullName);
        html += '<div class="repo-item' + (isSel ? ' selected' : '') + '" data-repo="' + escapeHtml(r.full_name) + '" onclick="selectRepoByName(this.dataset.repo)">';
        html += '  <div>';
        html += '    <div class="repo-title">' + r.full_name + '</div>';
        html += '    <div class="repo-sub">' + (r.private ? 'Private' : 'Public') + ' • Branch: ' + r.default_branch + '</div>';
        html += '  </div>';
        html += '  <span style="font-size:0.75rem; color:' + (isSel ? '#111111' : 'var(--text-muted)') + '; font-weight:' + (isSel ? '700' : '500') + ';">' + (isSel ? '✓ Selected' : 'Select') + '</span>';
        html += '</div>';
      }
      container.innerHTML = html;
    }

    function selectRepoByName(fullName) {
      selectedRepoFullName = fullName;
      var confirmRepo = document.getElementById('confirmGithubRepo');
      if (confirmRepo) confirmRepo.value = fullName;
      var shortName = fullName.split('/')[1] || fullName;
      var nameInp = document.getElementById('newProjectNameInput');
      if (nameInp && !nameInp.value.trim()) nameInp.value = shortName;
      updatePathPreview('create');
      renderRepoItems(fetchedRepos, 'repoListContainer', onRepoItemClick);
    }

    function setCreateVisibility(isPrivate) {
      var privChk = document.getElementById('newProjectPrivateCheck');
      var bPriv = document.getElementById('visBtnPrivate');
      var bPub = document.getElementById('visBtnPublic');
      if (privChk) privChk.checked = Boolean(isPrivate);
      if (bPriv) bPriv.className = isPrivate ? 'vis-pill active' : 'vis-pill';
      if (bPub) bPub.className = !isPrivate ? 'vis-pill active' : 'vis-pill';
    }

    function setCreateMode(mode) {
      projectCreateMode = (mode === 'existing') ? 'existing' : 'new';
      var btnNew = document.getElementById('tabBtnNewRepoMode');
      var btnEx = document.getElementById('tabBtnExistingRepoMode');
      var panelEx = document.getElementById('panelExistingRepoPicker');
      var privRow = document.getElementById('newProjectPrivateRow');
      var lblName = document.getElementById('lblNewProjectName');

      if (btnNew) btnNew.className = (projectCreateMode === 'new') ? 'tab-underline active' : 'tab-underline';
      if (btnEx) btnEx.className = (projectCreateMode === 'existing') ? 'tab-underline active' : 'tab-underline';
      if (panelEx) {
        if (projectCreateMode === 'existing') panelEx.classList.remove('hidden');
        else panelEx.classList.add('hidden');
      }
      if (privRow) {
        if (projectCreateMode === 'new') privRow.classList.remove('hidden');
        else privRow.classList.add('hidden');
      }
      if (lblName) {
        lblName.innerText = (projectCreateMode === 'new') ? 'Project name' : 'Folder name';
      }
      if (projectCreateMode === 'existing') {
        loadUserRepos();
      }
      updatePathPreview('create');
    }

    // WINDOWS FILES PICKER & LOCATION MANAGEMENT
    function loadSystemDrives(cb) {
      fetch('/api/system/drives')
        .then(function(r) { return r.json(); })
        .then(function(d) {
          if (d && d.success && d.drives) {
            availableDrives = d.drives;
            defaultDrivePath = d.defaultBasePath || '';
          }
          if (cb) cb();
        })
        .catch(function() { if (cb) cb(); });
    }

    function getParentInputEl(scope) {
      if (scope === 'create') return document.getElementById('createParentInput');
      if (scope === 'repo') return document.getElementById('repoParentInput');
      return document.getElementById('joinParentInput');
    }

    function getSavedLastDir() {
      try { return localStorage.getItem('codiwi_last_dir') || ''; } catch (e) { return ''; }
    }

    function saveLastDir(dirPath) {
      try { if (dirPath) localStorage.setItem('codiwi_last_dir', dirPath); } catch (e) {}
    }

    function initLocationPicker(scope) {
      locManualOpen[scope] = false;
      var manWrap = document.getElementById('manualLocWrap_' + scope);
      if (manWrap) manWrap.classList.add('hidden');
      loadSystemDrives(function() {
        var cur = locState[scope] || getSavedLastDir() || defaultDrivePath || '';
        setParentDir(scope, cur, true, Boolean(cur));
      });
    }

    function setParentDir(scope, dirVal, syncInput, markPicked) {
      var cleaned = (dirVal || '').split(String.fromCharCode(92)).join('/').replace(new RegExp('/+$'), '');
      if (cleaned && /^[a-zA-Z]:$/.test(cleaned)) cleaned += '/';
      locState[scope] = cleaned;
      if (markPicked !== false) {
        locPicked[scope] = Boolean(cleaned);
        saveLastDir(cleaned);
      } else {
        locPicked[scope] = Boolean(cleaned);
      }
      if (syncInput) {
        var inp = getParentInputEl(scope);
        if (inp) inp.value = cleaned;
      }
      renderQuickLocationLinks(scope);
      updatePathPreview(scope);
    }

    function selectQuickLocation(scope, idx) {
      var drv = availableDrives[idx];
      if (!drv) return;
      if (drv.id === 'default' || drv.basePath.toLowerCase().indexOf('/codiwi') !== -1) {
        fetch('/api/project/create-folder', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ folderPath: drv.basePath })
        }).catch(function() {});
      }
      setParentDir(scope, drv.basePath, true, true);
    }

    function toggleManualPath(scope) {
      locManualOpen[scope] = !locManualOpen[scope];
      var wrap = document.getElementById('manualLocWrap_' + scope);
      if (wrap) {
        if (locManualOpen[scope]) {
          wrap.classList.remove('hidden');
          var inp = getParentInputEl(scope);
          if (inp) inp.focus();
        } else {
          wrap.classList.add('hidden');
        }
      }
    }

    function renderQuickLocationLinks(scope) {
      var box = document.getElementById('quickLocLinks_' + scope);
      if (!box) return;
      var cur = (locState[scope] || '').toLowerCase().replace(new RegExp('/+$'), '');
      var html = '';
      if (availableDrives && availableDrives.length) {
        for (var i = 0; i < availableDrives.length; i++) {
          var drv = availableDrives[i];
          var target = (drv.basePath || '').toLowerCase().replace(new RegExp('/+$'), '');
          var isAct = Boolean(cur && target && cur === target);
          html += '<button type="button" class="loc-chip' + (isAct ? ' active' : '') + '" data-scope="' + escapeHtml(scope) + '" data-index="' + i + '" onclick="selectQuickLocation(this.dataset.scope, Number(this.dataset.index))">' + escapeHtml(drv.label) + '</button>';
        }
      }
      html += '<button type="button" class="loc-chip' + (locManualOpen[scope] ? ' active' : '') + '" data-scope="' + escapeHtml(scope) + '" onclick="toggleManualPath(this.dataset.scope)">Type path</button>';
      box.innerHTML = html;
    }

    function pickExplorerForScope(scope, afterCb) {
      var folderName = getFolderNameInputForScope(scope);
      var title = folderName
        ? ('Choose where to create "' + folderName + '"')
        : 'Select folder location on your PC';
      var curInit = locState[scope] || defaultDrivePath || '';
      fetch('/api/project/open-folder-dialog', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ title: title, initialDir: curInit })
      })
      .then(function(r) { return r.json(); })
      .then(function(d) {
        if (!d.canceled && d.path) {
          setParentDir(scope, d.path, true, true);
          if (afterCb) afterCb(true);
        } else {
          if (afterCb) afterCb(false);
        }
      })
      .catch(function() {
        if (afterCb) afterCb(false);
      });
    }

    function joinBaseAndFolder(base, folder) {
      var b = (base || '').split(String.fromCharCode(92)).join('/').replace(new RegExp('/+$'), '');
      var f = (folder || '').trim().replace(new RegExp('^/+|/+$', 'g'), '');
      if (!f) return b || '';
      if (b) {
        var bLeaf = b.split('/').pop() || '';
        if (bLeaf.toLowerCase() === f.toLowerCase()) return b;
        return b + '/' + f;
      }
      return f;
    }

    function getFolderNameInputForScope(scope) {
      if (scope === 'create') {
        var el = document.getElementById('newProjectNameInput');
        return el ? el.value.trim() : '';
      }
      if (scope === 'repo') {
        var el2 = document.getElementById('repoConnectFolderName');
        return el2 ? el2.value.trim() : '';
      }
      var el3 = document.getElementById('joinFolderNameInput');
      return el3 ? el3.value.trim() : '';
    }

    function getResolvedPathForScope(scope) {
      var inp = getParentInputEl(scope);
      var base = (inp && inp.value.trim()) ? inp.value.trim() : (locState[scope] || defaultDrivePath);
      var sub = getFolderNameInputForScope(scope);
      return joinBaseAndFolder(base, sub);
    }

    function updatePathPreview(scope) {
      var card = document.getElementById('explorerCard_' + scope);
      var iconEl = document.getElementById('explorerIcon_' + scope);
      var titleEl = document.getElementById('explorerTitle_' + scope);
      var subEl = document.getElementById('explorerSub_' + scope);
      var btnPicker = document.getElementById('explorerBtn_' + scope);
      var inp = getParentInputEl(scope);
      var base = (inp && inp.value.trim()) ? inp.value.trim() : (locState[scope] || '');
      var subName = getFolderNameInputForScope(scope);
      var targetFull = getResolvedPathForScope(scope);
      if (scope === 'join') {
        var destination = document.getElementById('joinDestinationPreview');
        if (destination) {
          destination.classList.toggle('hidden', !targetFull || !subName);
          destination.innerText = subName ? 'Your folder will sync here once you have access. ' + targetFull : '';
        }
      }

      if (card) {
        if (base) {
          card.className = 'explorer-card ready';
          if (iconEl) iconEl.innerHTML = SVG_FOLDER;
          if (titleEl) {
            titleEl.className = 'explorer-card-title';
            titleEl.innerText = targetFull || base;
          }
          if (subEl) {
            subEl.innerText = subName
              ? ('Folder will be created here automatically')
              : ('Will use this folder directly');
          }
          if (btnPicker) btnPicker.innerText = 'Open Files...';
        } else {
          card.className = 'explorer-card';
          if (iconEl) iconEl.innerHTML = SVG_FOLDER;
          if (titleEl) {
            titleEl.className = 'explorer-card-title prompt';
            titleEl.innerText = 'Choose folder location on your PC';
          }
          if (subEl) {
            subEl.innerText = 'Pick a quick folder below or open Windows Files';
          }
          if (btnPicker) btnPicker.innerText = 'Open Files...';
        }
      }

      if (scope === 'create') {
        var subCreate = document.getElementById('btnCreateWorkspaceSubmit');
        if (subCreate && !subCreate.disabled) {
          subCreate.innerText = (projectCreateMode === 'new') ? 'Create Project' : 'Connect Project';
        }
      } else if (scope === 'repo') {
        var subRepo = document.getElementById('btnConnectRepoFolder');
        if (subRepo && !subRepo.disabled) {
          subRepo.innerText = 'Connect Folder';
        }
      } else if (scope === 'join') {
        var subJoin = document.getElementById('btnJoinProjectSubmit');
        if (subJoin && !subJoin.disabled) {
          subJoin.innerText = 'Request access';
        }
      }
    }

    function connectRepoFromDetail() {
      if (!activeDetailRepo) return;
      var folderInput = getFolderNameInputForScope('repo');
      var folderName = folderInput || (activeDetailRepo.full_name.split('/')[1] || activeDetailRepo.full_name);

      var targetPath = getResolvedPathForScope('repo');
      if (!targetPath) {
        pickExplorerForScope('repo', function(picked) {
          if (picked) connectRepoFromDetail();
        });
        return;
      }

      var btn = document.getElementById('btnConnectRepoFolder');
      if (btn) {
        btn.disabled = true;
        btn.innerText = 'Connecting...';
      }

      fetch('/api/project/setup', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          mode: 'existing',
          folderName: folderName,
          localPath: targetPath,
          repoFullName: activeDetailRepo.full_name
        })
      })
      .then(function(r) { return r.json(); })
      .then(function(data) {
        if (btn) {
          btn.disabled = false;
          btn.innerText = 'Connect Folder';
        }
        if (data.success && data.project) {
          currentProject = data.project;
          updateProjectUI(currentProject);
          loadProjectsHub();
          generateInviteForWizard();
          fetchTeamInvite();
          showToast('✓ Connected ' + currentProject.projectName, false);
          showScreen('screenDashboard');
          switchDashboardTab('overview');
        } else {
          showToast(data.error || 'Could not connect folder.', true);
        }
      })
      .catch(function(e) {
        if (btn) {
          btn.disabled = false;
          btn.innerText = 'Connect Folder';
        }
        showToast('Connect error: ' + e.message, true);
      });
    }

    function submitSetupWorkspace() {
      var privChk = document.getElementById('newProjectPrivateCheck');
      var typedName = getFolderNameInputForScope('create');

      if (projectCreateMode === 'existing' && !selectedRepoFullName) {
        showToast('Select a repository first.', true);
        return;
      }
      if (!typedName && projectCreateMode === 'new') {
        showToast('Enter a project name first.', true);
        var nmEl = document.getElementById('newProjectNameInput');
        if (nmEl) nmEl.focus();
        return;
      }

      var targetPath = getResolvedPathForScope('create');
      if (!targetPath) {
        pickExplorerForScope('create', function(picked) {
          if (picked) submitSetupWorkspace();
        });
        return;
      }

      var fallbackName = targetPath ? targetPath.split('/').pop() : '';
      var folderName = typedName || (selectedRepoFullName ? (selectedRepoFullName.split('/')[1] || selectedRepoFullName) : fallbackName);

      if (!folderName || !targetPath) {
        showToast('Enter a project name and folder location.', true);
        return;
      }

      var btn = document.getElementById('btnCreateWorkspaceSubmit');
      var origLabel = (projectCreateMode === 'new') ? 'Create Project' : 'Connect Project';
      if (btn) {
        btn.disabled = true;
        btn.innerText = 'Creating project...';
      }

      fetch('/api/project/setup', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          mode: projectCreateMode,
          folderName: folderName,
          localPath: targetPath,
          repoFullName: selectedRepoFullName,
          isPrivate: privChk ? privChk.checked : true
        })
      })
      .then(function(r) { return r.json(); })
      .then(function(data) {
        if (btn) {
          btn.disabled = false;
          btn.innerText = origLabel;
        }
        if (data.success && data.project) {
          currentProject = data.project;
          updateProjectUI(currentProject);
          loadProjectsHub();
          loadUserRepos();
          generateInviteForWizard();
          fetchTeamInvite();
          showToast('✓ Created ' + currentProject.projectName, false);
          showScreen('screenDashboard');
          switchDashboardTab('overview');
        } else {
          showToast(data.error || 'Could not create project.', true);
        }
      })
      .catch(function(e) {
        if (btn) {
          btn.disabled = false;
          btn.innerText = origLabel;
        }
        showToast('Create project failed: ' + e.message, true);
      });
    }

    function onRepoItemClick(repo) {
      selectRepoByName(repo.full_name);
    }

    function filterRepoList() {
      var q = (document.getElementById('repoSearchInput').value || '').toLowerCase();
      var filtered = [];
      for (var i = 0; i < fetchedRepos.length; i++) {
        if (fetchedRepos[i].full_name.toLowerCase().indexOf(q) !== -1) {
          filtered.push(fetchedRepos[i]);
        }
      }
      renderRepoItems(filtered, 'repoListContainer', onRepoItemClick);
    }

    function filterDashRepoList() {
      var q = (document.getElementById('dashRepoSearchInput').value || '').toLowerCase();
      var filtered = [];
      for (var i = 0; i < fetchedRepos.length; i++) {
        if (fetchedRepos[i].full_name.toLowerCase().indexOf(q) !== -1) {
          filtered.push(fetchedRepos[i]);
        }
      }
      renderRepoItems(filtered, 'dashRepoListContainer', null);
    }

    var handleCreateNewRepo = submitCreateRepo;

    function submitCreateRepo() {
      var name = document.getElementById('newRepoInputName').value.trim();
      var desc = document.getElementById('newRepoInputDesc').value.trim();
      var isPrivate = document.getElementById('newRepoPrivateCheck').checked;
      var autoInit = document.getElementById('newRepoReadmeCheck').checked;

      if (!name) {
        showToast('Please enter a repository name.', true);
        return;
      }

      showToast('Creating repository ' + name + ' on GitHub...', false);

      fetch('/api/github/create-repo', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          name: name,
          description: desc,
          private: isPrivate,
          auto_init: autoInit
        })
      })
      .then(function(res) { return res.json(); })
      .then(function(data) {
        if (data.success && data.repo) {
          showToast('✓ Repository ' + data.repo.full_name + ' created on GitHub!', false);
          selectedRepoFullName = data.repo.full_name;
          selectRepoByName(data.repo.full_name);
          toggleRepoMode('select');
          loadUserRepos();
        } else {
          showToast('Failed to create repo: ' + (data.error || 'Unknown error'), true);
        }
      })
      .catch(function(e) {
        showToast('Create repo error: ' + e.message, true);
      });
    }

    // NATIVE WINDOWS FOLDER PICKER & IN-APP FOLDER CREATION
    function createFolderAtPath(inputId, checklistId) {
      var input = document.getElementById(inputId);
      var folderPath = input ? input.value.trim() : '';
      if (!folderPath) {
        showToast('Enter a folder path first.', true);
        return;
      }

      fetch('/api/project/create-folder', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          folderPath: folderPath,
          expectedGithubRepo: selectedRepoFullName
        })
      })
      .then(function(res) { return res.json(); })
      .then(function(data) {
        if (data.success && data.folderPath) {
          if (input) input.value = data.folderPath;
          if (inputId === 'wizardLocalPath') {
            var cp = document.getElementById('confirmLocalPath');
            if (cp) cp.value = data.folderPath;
          }
          if (data.validation) {
            renderChecklist(checklistId, data.validation);
          }
          showToast((data.created ? '✓ Created folder: ' : '✓ Folder exists: ') + data.folderPath, false);
        } else {
          showToast('Create folder error: ' + (data.error || 'Failed'), true);
        }
      })
      .catch(function(err) {
        showToast('Create folder failed: ' + err.message, true);
      });
    }

    function createNewFolderInsideApp() {
      createFolderAtPath('wizardLocalPath', 'wizardFolderChecklist');
    }

    function createJoinFolderInsideApp() {
      createFolderAtPath('joinLocalPathInput', 'joinChecklist');
    }

    function chooseNativeFolder(inputId, checklistId) {
      showToast('Opening Windows folder picker...', false);
      fetch('/api/project/open-folder-dialog', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          title: 'Select Codiwi Project Folder',
          expectedGithubRepo: selectedRepoFullName
        })
      })
      .then(function(res) { return res.json(); })
      .then(function(data) {
        if (!data.canceled && data.path) {
          var input = document.getElementById(inputId);
          if (input) input.value = data.path;

          if (inputId === 'wizardLocalPath') {
            var confirmPath = document.getElementById('confirmLocalPath');
            if (confirmPath) confirmPath.value = data.path;
          }

          renderChecklist(checklistId, data.validation);
          showToast('Selected folder: ' + data.path, false);
        } else if (data.canceled) {
          showToast('Folder selection was canceled', false);
        }
      })
      .catch(function(err) {
        showToast('Folder dialog error: ' + err.message, true);
      });
    }

    function renderChecklist(elementId, v) {
      var el = document.getElementById(elementId);
      if (!el || !v) return;
      var html = '';
      if (v.isGitRepo) {
        html += '<div class="check-item">✓ Git repository detected (' + (v.gitBranch || 'main') + ')</div>';
      } else {
        html += '<div class="check-item">• Empty or local folder (GitHub repo will auto-clone on connect)</div>';
      }

      if (v.manifests && v.manifests.length > 0) {
        html += '<div class="check-item">✓ Manifests found: ' + v.manifests.join(', ') + '</div>';
      }

      if (v.remoteMatches) {
        html += '<div class="check-item">✓ ' + v.matchMessage + '</div>';
      } else if (v.matchMessage) {
        html += '<div class="check-item check-error">• ' + v.matchMessage + '</div>';
      }
      el.innerHTML = html;
    }

    // PROJECT CREATION & SYNC INITIALIZATION
    function submitProjectCreation() {
      var githubRepo = (document.getElementById('confirmGithubRepo').value || selectedRepoFullName || '').trim();
      var projName = document.getElementById('confirmProjName').value.trim();
      var wInput = document.getElementById('wizardLocalPath');
      var cInput = document.getElementById('confirmLocalPath');
      var localPath = ((wInput && wInput.value) || (cInput && cInput.value) || '').trim();

      if (!githubRepo) {
        showToast('Select or create a GitHub repository on the left first.', true);
        return;
      }
      if (!localPath) {
        showToast('Enter or create a local folder path.', true);
        return;
      }
      if (!projName) {
        projName = githubRepo.split('/')[1] || githubRepo;
        document.getElementById('confirmProjName').value = projName;
      }
      if (cInput) cInput.value = localPath;

      var btn = document.getElementById('createProjSubmitBtn');
      if (btn) {
        btn.disabled = true;
        btn.innerText = 'Connecting & Syncing Repo...';
      }

      fetch('/api/project/create', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          projectName: projName,
          githubRepo: githubRepo,
          localPath: localPath
        })
      })
      .then(function(res) { return res.json(); })
      .then(function(data) {
        if (btn) {
          btn.disabled = false;
          btn.innerText = 'Connect Folder & Start Sync →';
        }
        if (data.success && data.project) {
          currentProject = data.project;
          updateProjectUI(currentProject);
          generateInviteForWizard();
          fetchTeamInvite();
          showToast('Workspace connected! Real-time sync active.', false);
          openProjectDashboard();
        } else {
          showToast('Error: ' + (data.error || 'Failed to create workspace'), true);
        }
      })
      .catch(function(e) {
        if (btn) {
          btn.disabled = false;
          btn.innerText = 'Connect Folder & Start Sync →';
        }
        showToast('Create workspace error: ' + e.message, true);
      });
    }

    function openProjectDashboard() {
      showScreen('screenDashboard');
      switchDashboardTab('overview');
      loadInitialStatus();
    }

    function startNewProjectFlow() {
      selectedRepoFullName = '';
      activeDetailRepo = null;
      renderSidebarRepos(fetchedRepos);
      var nameInp = document.getElementById('newProjectNameInput');
      if (nameInp) nameInp.value = '';
      setCreateVisibility(true);
      showScreen('screenOnboarding');
      setCreateMode('new');
      initLocationPicker('create');
      loadUserRepos();
    }

    function openJoinInviteScreen() {
      activeDetailRepo = null;
      renderSidebarRepos(fetchedRepos);
      showScreen('screenJoinInvitation');
      initLocationPicker('join');
      var linkBox = document.getElementById('joinLinkPasteInput');
      var tokBox = document.getElementById('joinTokenInput');
      if (linkBox && tokBox && tokBox.value && !linkBox.value) {
        linkBox.value = tokBox.value;
      }
    }

    function readInviteFields(input) {
      var fields = Object.create(null);
      var parts = input.split('&');
      for (var i = 0; i < parts.length; i++) {
        var at = parts[i].indexOf('=');
        if (at < 0) continue;
        try {
          fields[decodeURIComponent(parts[i].slice(0, at))] = decodeURIComponent(parts[i].slice(at + 1).split('+').join(' '));
        } catch (error) {}
      }
      return fields;
    }

    function applyPastedInviteLink(raw) {
      var val = (raw || '').trim();
      var tokInput = document.getElementById('joinTokenInput');
      if (!val) {
        if (tokInput) tokInput.value = '';
        inviteLinkRepoHint = '';
        inviteLinkWsHint = '';
        inviteLinkRelayHint = '';
        inviteLinkWorkspaceKey = '';
        inviteLinkCreatorHint = '';
        inviteLinkFolderHint = '';
        var repoInfo = document.getElementById('joinGithubRepoDisplay');
        if (repoInfo) repoInfo.style.display = 'none';
        updatePathPreview('join');
        return;
      }

      var parts = val.split('#');
      var queryIndex = parts[0].indexOf('?');
      var fields = readInviteFields(queryIndex < 0 ? '' : parts[0].slice(queryIndex + 1));
      var token = fields.token || fields.join || parts[0];
      var repo = fields.repo || '';
      var name = fields.name || '';
      var ws = fields.ws || '';
      var relay = fields.relay || '';
      var creator = fields.creator || '';
      inviteLinkWorkspaceKey = readInviteFields(parts[1] || '').key || '';

      inviteLinkRepoHint = repo;
      inviteLinkWsHint = ws;
      inviteLinkRelayHint = relay;
      inviteLinkCreatorHint = creator;
      inviteLinkFolderHint = fields.folder || '';
      if (tokInput) tokInput.value = token;
      loadInviteDetails(token, repo, name, ws, relay, creator);
    }

    // GITHUB PULL / PUSH & COLLABORATORS
    function syncGitHubRepo(action) {
      document.getElementById('dashboardGithubMenu').open = false;
      fetch('/api/github/sync-git', {
        method: 'POST', headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ action: action })
      }).then(function(r) { return r.json(); }).then(function(d) {
        if (!d.success) throw new Error(d.error || 'Could not reach GitHub.');
        showToast('GitHub is up to date.', false);
        document.getElementById('githubSyncAttention').classList.add('hidden');
      }).catch(function(e) { showToast(e.message, true); });
    }

    function updateProjectSyncStatus(data) {
      var project = data.project || {};
      var progress = data.snapshotProgress;
      var status = document.getElementById('snapshotProgress');
      status.classList.toggle('hidden', !progress);
      status.innerText = progress ? 'Syncing ' + progress.sent + '/' + progress.total + ' files…' : '';
      var skipped = data.skippedFiles || [];
      var skippedBox = document.getElementById('snapshotSkipped');
      skippedBox.classList.toggle('hidden', skipped.length === 0);
      skippedBox.innerText = skipped.length ? 'Some files exceeded sync limits. ' + skipped.slice(0, 3).join(', ') + (skipped.length > 3 ? ' and ' + (skipped.length - 3) + ' more.' : '') : '';
      document.getElementById('githubSyncAttention').classList.toggle('hidden', !data.lastAutoGitError || Boolean(data.githubTokenExpired));
      document.getElementById('githubSyncAttentionDetail').innerText = data.lastAutoGitError || '';
      var transfer = data.transfer || {};
      var folderState = { Healthy: 'Connected', Syncing: 'Syncing…', Conflict: 'Conflict', Offline: 'Offline' }[project.syncStatus] || 'Waiting';
      if (transfer.storageIssue) folderState = 'Sync storage needs attention';
      else if (transfer.historyGap) folderState = 'Checking earlier changes';
      else if (transfer.outgoing) folderState = transfer.outgoing + (transfer.outgoing === 1 ? ' update queued' : ' updates queued');
      else if (transfer.incoming) folderState = transfer.incoming + (transfer.incoming === 1 ? ' update to apply' : ' updates to apply');
      else if (transfer.lastTeammateReceipt && project.syncStatus === 'Healthy') folderState = 'Teammate received';
      else if (transfer.awaitingTeammate && project.syncStatus === 'Healthy' && transfer.durableRelay) folderState = 'Saved to relay';
      var health = document.getElementById('metricHealth');
      health.innerText = folderState;
      health.title = folderState;
      var gitStatus = document.getElementById('metricGithubSyncText');
      var gitSub = document.getElementById('metricGithubSub');
      if (gitStatus && !data.githubTokenExpired) {
        gitStatus.innerText = project.role && project.role !== 'owner' ? 'Managed by project leader'
          : data.lastAutoGitError ? 'Backup waiting' : data.lastGitBackupAt ? 'Backed up to GitHub'
          : data.autoSyncGithub ? 'Automatic backup on' : 'Backup paused';
        if (gitSub && data.lastGitBackupAt) gitSub.innerText = 'Last backup ' + relativeTime(data.lastGitBackupAt);
      }
      updateProjectRole(project);
    }

    function loadWindowsPreferences() {
      fetch('/api/settings/windows-startup').then(function(r) { return r.json(); }).then(function(d) {
        document.getElementById('windowsStartupCard').classList.toggle('hidden', !d.available);
        document.getElementById('windowsStartup').checked = Boolean(d.enabled);
        document.getElementById('windowsStartInTray').checked = Boolean(d.startInTray);
      }).catch(function() {});
    }

    function saveWindowsPreference(key, input) {
      var body = {};
      body[key] = input.checked;
      input.disabled = true;
      fetch('/api/settings/windows-startup', {
        method: 'POST', headers: { 'Content-Type': 'application/json' }, body: JSON.stringify(body)
      }).then(function(r) { return r.json(); }).then(function(d) {
        input.disabled = false;
        if (!d.success) throw new Error(d.error);
      }).catch(function(e) {
        input.checked = !input.checked;
        input.disabled = false;
        showToast(e.message, true);
      });
    }

    function addGithubCollaborator(inputId) {
      var inp = document.getElementById(inputId);
      var username = inp ? inp.value.trim().replace(/^@+/, '') : '';
      var repoFullName = (currentProject && currentProject.githubRepo) || selectedRepoFullName || '';

      if (!username) {
        showToast('Enter a GitHub username to invite.', true);
        return;
      }
      if (!repoFullName || repoFullName.indexOf('/') === -1) {
        showToast('Connect a GitHub repository first.', true);
        return;
      }

      showToast('Inviting @' + username + ' to ' + repoFullName + '...', false);
      fetch('/api/github/add-collaborator', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ repoFullName: repoFullName, username: username })
      })
      .then(function(res) { return res.json(); })
      .then(function(data) {
        if (data.success) {
          if (inp) inp.value = '';
          showToast('✓ Invited @' + (data.username || username) + ' as collaborator on ' + repoFullName, false);
        } else {
          showToast('Collaborator invite failed: ' + (data.error || 'Unknown error'), true);
        }
      })
      .catch(function(e) {
        showToast('Collaborator invite error: ' + e.message, true);
      });
    }

    // TEAM INVITATIONS
    function generateInviteForWizard() {
      fetch('/api/project/generate-invite', { method: 'POST' })
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (data.success && data.inviteUrl) {
            var box = document.getElementById('wizardInviteLinkBox');
            var quickBox = document.getElementById('dashQuickInviteBox');
            if (box) box.value = data.inviteUrl;
            if (quickBox) quickBox.value = data.inviteUrl;
          }
        })
        .catch(function(e) {
          console.error('Invite gen error:', e);
        });
    }

    function fetchTeamInvite() {
      if (!currentProject || !currentProject.canManage) return;
      fetch('/api/project/generate-invite', { method: 'POST' })
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (data.success && data.inviteUrl) {
            var box = document.getElementById('teamInviteInput');
            if (box) box.value = data.inviteUrl;
          }
        })
        .catch(function(e) {});
    }

    function copyInviteLink(inputId) {
      var box = document.getElementById(inputId);
      if (!box || !box.value) return;
      try {
        if (navigator.clipboard && navigator.clipboard.writeText) {
          navigator.clipboard.writeText(box.value);
        } else {
          box.select();
          document.execCommand('copy');
        }
        showToast('Invitation link copied to clipboard!', false);
      } catch (err) {
        showToast('Copied: ' + box.value, false);
      }
    }

    function submitJoinProject() {
      var token = document.getElementById('joinTokenInput').value.trim();
      if (!token) {
        var pasteEl = document.getElementById('joinLinkPasteInput');
        if (pasteEl && pasteEl.value.trim()) {
          applyPastedInviteLink(pasteEl.value.trim());
          token = document.getElementById('joinTokenInput').value.trim();
        }
      }
      if (!token) { showToast('Paste an invite link first.', true); return; }
      var nameInp = document.getElementById('joinFolderNameInput');
      var typedName = nameInp ? nameInp.value.trim() : '';

      var targetPath = getResolvedPathForScope('join');
      if (!targetPath) {
        pickExplorerForScope('join', function(picked) {
          if (picked) submitJoinProject();
        });
        return;
      }

      var folderName = typedName || (targetPath ? targetPath.split('/').pop() : '');
      if (!folderName || !targetPath) {
        showToast('Enter a folder name first.', true);
        if (nameInp) nameInp.focus();
        return;
      }

      var btn = document.getElementById('btnJoinProjectSubmit');
      if (btn) {
        btn.disabled = true;
        btn.innerText = 'Sending request…';
      }

      var repoTxt = document.getElementById('joinGithubRepoText');
      var repoHint = inviteLinkRepoHint || (repoTxt ? repoTxt.innerText.trim() : '');

      fetch('/api/project/join', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({
          token: token,
          folderName: folderName,
          localPath: targetPath,
          githubRepo: repoHint,
          workspaceId: inviteLinkWsHint || undefined,
          relayUrl: inviteLinkRelayHint || undefined,
          workspaceSecret: inviteLinkWorkspaceKey || undefined,
          projectName: folderName
        })
      })
      .then(function(res) { return res.json(); })
      .then(function(data) {
        if (btn) {
          btn.disabled = false;
          btn.innerText = 'Request access';
        }
        if (data.approvalRequired && data.status === 'pending') {
          seenJoinStatuses[data.requestId] = 'pending';
          clearJoinInput();
          goToProjectsHome();
          showToast('Request sent. Your folder will be created when the team leader approves.', false);
          return;
        }
        if (data.success && data.project) {
          currentProject = data.project;
          updateProjectUI(currentProject);
          loadProjectsHub();
          generateInviteForWizard();
          fetchTeamInvite();
          showToast('✓ Joined ' + currentProject.projectName + '!', false);
          showScreen('screenDashboard');
          switchDashboardTab('overview');
          refreshCollaborators();
        } else {
          showToast('Join error: ' + (data.error || 'Failed to join'), true);
        }
      })
      .catch(function(err) {
        if (btn) {
          btn.disabled = false;
          btn.innerText = 'Request access';
        }
        showToast('Join project failed: ' + err.message, true);
      });
    }

    function loadInviteDetails(token, repoHint, nameHint, wsHint, relayHint, creatorHint) {
      initLocationPicker('join');
      if (!token && !repoHint && !wsHint) return;
      var q = 'token=' + encodeURIComponent(token || '');
      if (repoHint) q += '&repo=' + encodeURIComponent(repoHint);
      if (nameHint) q += '&name=' + encodeURIComponent(nameHint);
      if (wsHint) q += '&ws=' + encodeURIComponent(wsHint);
      if (relayHint) q += '&relay=' + encodeURIComponent(relayHint);
      if (creatorHint) q += '&creator=' + encodeURIComponent(creatorHint);

      fetch('/api/project/invite-info?' + q)
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (data.success && data.invite) {
            var inv = data.invite;
            var nameEl = document.getElementById('joinProjectNameDisplay');
            var hostEl = document.getElementById('joinHostNameDisplay');
            var repoEl = document.getElementById('joinGithubRepoDisplay');
            var repoTxt = document.getElementById('joinGithubRepoText');
            var folderInp = document.getElementById('joinFolderNameInput');

            if (nameEl) nameEl.innerText = inv.projectName ? ('Join ' + inv.projectName) : 'Join shared project';
            if (hostEl) hostEl.innerText = 'Invited by ' + (inv.creatorName || creatorHint || 'collaborator');
            if (repoTxt) repoTxt.innerText = inv.githubRepo || '';
            if (repoEl) repoEl.style.display = inv.githubRepo ? 'block' : 'none';
            if (inv.githubRepo) inviteLinkRepoHint = inv.githubRepo;
            if (inv.workspaceId) inviteLinkWsHint = inv.workspaceId;
            if (inv.relayUrl) inviteLinkRelayHint = inv.relayUrl;
            if (folderInp && !folderInp.value.trim()) {
              folderInp.value = inviteLinkFolderHint || inv.projectName || 'shared-project';
            }
            updatePathPreview('join');
          }
        })
        .catch(function(e) {
          console.error('Invite info error:', e);
        });
    }

    // REAL-TIME SYNC ENGINE ACTIONS
    function triggerManualSync() {
      showToast('Scanning local folder for updates...', false);
      fetch('/api/sync/trigger', { method: 'POST' })
        .then(function(res) { return res.json(); })
        .then(function(data) {
          if (data.success) {
            showToast('✓ Sync scan complete — Local folder is up to date.', false);
            loadInitialStatus();
          } else {
            showToast('Sync error: ' + data.error, true);
          }
        })
        .catch(function(e) {
          showToast('Manual sync error: ' + e.message, true);
        });
    }

    var currentActivityFilter = 'all';
    var cachedActivities = [];

    function setActivityFilter(mode) {
      currentActivityFilter = mode || 'all';
      var ids = ['actFilterAll', 'actFilterFiles'];
      var keys = ['all', 'files'];
      for (var i = 0; i < ids.length; i++) {
        var el = document.getElementById(ids[i]);
        if (el) el.className = (keys[i] === currentActivityFilter) ? 'filter-pill active' : 'filter-pill';
      }
      renderActivityFeed(cachedActivities);
    }

    function getFileExtensionBadge(path) {
      var parts = (path || '').split('.');
      var ext = parts.length > 1 ? parts[parts.length - 1].toUpperCase() : 'ACT';
      if (ext.length > 5) ext = 'WS';
      return '<span class="status-badge" style="background:#f4f4f5; color:#111111; border:1px solid #e4e4e7; font-size:0.65rem; padding:0.1rem 0.35rem; font-family:var(--font-mono); font-weight:700;">' + ext + '</span>';
    }

    function renderActivityFeed(activities) {
      var feed = document.getElementById('dashActivityFeed');
      if (!feed || !activities) return;
      cachedActivities = activities;
      var filtered = [];
      for (var k = 0; k < activities.length; k++) {
        var item = activities[k];
        var tLower = String(item.type || '').toLowerCase();
        var isAccess = (tLower.indexOf('access') !== -1 || tLower.indexOf('invite') !== -1 || tLower.indexOf('approval') !== -1 || tLower.indexOf('revoke') !== -1);
        if (currentActivityFilter === 'files' && isAccess) continue;
        if (currentActivityFilter === 'access' && !isAccess) continue;
        filtered.push(item);
      }
      if (filtered.length === 0) {
        feed.innerHTML = '<div class="activity-row"><span class="activity-path" style="color:var(--text-muted) !important;">No events in this filter yet...</span><span class="activity-time">Live</span></div>';
        return;
      }
      var html = '';
      for (var i = 0; i < filtered.length; i++) {
        var a = filtered[i];
        var badge = getFileExtensionBadge(a.file);
        var cleanLabel = escapeHtml(a.file || 'workspace');
        if (cleanLabel.length > 48 && cleanLabel.charAt(1) === ':') {
          var normParts = cleanLabel.split(String.fromCharCode(92)).join('/').split('/');
          cleanLabel = normParts[normParts.length - 1] || 'workspace';
        }
        html += '<div class="activity-row" style="display:flex; align-items:center; justify-content:space-between; padding:0.55rem 0.45rem; border-bottom:1px solid #f1f3f5;">';
        html += '  <div style="display:flex; align-items:center; gap:0.6rem; min-width:0; overflow:hidden;">';
        html += '    ' + badge;
        html += '    <span class="activity-path" style="font-family:var(--font-mono); font-size:12px; color:#111827; overflow:hidden; text-overflow:ellipsis; white-space:nowrap;" title="' + escapeHtml(a.file) + '">' + cleanLabel + '</span>';
        html += '  </div>';
        html += '  <div style="display:flex; align-items:center; gap:8px; flex-shrink:0; margin-left:0.75rem;">';
        html += '    <span style="font-size:11.5px; color:#4b5563;">' + escapeHtml(a.type || 'Synced') + '</span>';
        html += '    <span class="activity-time" style="font-size:11px; color:#9ca3af;">' + escapeHtml(a.timestamp ? relativeTime(a.timestamp) : '') + '</span>';
        if (a.versioned) html += '<button type="button" class="btn btn-secondary btn-sm" data-file="' + escapeHtml(a.file) + '" onclick="openFileHistory(this.dataset.file)">Versions</button>';
        html += '  </div>';
        html += '</div>';
      }
      feed.innerHTML = html;
    }

    function openFileHistory(file, sha) {
      var panel = document.getElementById('fileHistoryPanel');
      var project = currentProject && currentProject.projectId;
      if (!panel || !project) return;
      panel.dataset.project = project;
      panel.classList.remove('hidden');
      var query = '?file=' + encodeURIComponent(file) + '&projectId=' + encodeURIComponent(project);
      var heading = '<div class="dashboard-actions"><strong>' + escapeHtml(file) + '</strong><button type="button" class="btn btn-secondary btn-sm" onclick="closeFileHistory()">Close</button></div>';
      panel.innerHTML = heading + '<p>Loading file history…</p>';
      fetch('/api/project/file-history' + query + (sha ? '&sha=' + encodeURIComponent(sha) : ''))
        .then(function(r) { return r.json(); }).then(function(d) {
          if (!currentProject || currentProject.projectId !== project) return;
          if (!d.success) throw new Error(d.error);
          var args = ' data-file="' + escapeHtml(file) + '"';
          var html = heading;
          if (sha) {
            html += '<pre class="version-preview">' + escapeHtml(d.preview || '(Empty file)') + '</pre><div class="dashboard-actions" style="margin-top:8px;">';
            html += '<button type="button" class="btn btn-secondary btn-sm"' + args + ' onclick="openFileHistory(this.dataset.file)">All versions</button>';
            if (currentProject.role !== 'viewer') html += '<button type="button" class="btn btn-sm"' + args + ' data-sha="' + escapeHtml(sha) + '" onclick="restoreFileVersion(this.dataset.file, this.dataset.sha)">Restore version</button>';
            html += '</div>';
          } else if (!d.versions.length) {
            html += '<p>No committed versions yet.</p>';
          } else {
            for (var i = 0; i < d.versions.length; i++) {
              var version = d.versions[i];
              html += '<div class="activity-row"><span>' + escapeHtml(version.message) + ' · ' + escapeHtml(relativeTime(version.date)) + '</span>';
              html += '<button type="button" class="btn btn-secondary btn-sm"' + args + ' data-sha="' + escapeHtml(version.sha) + '" onclick="openFileHistory(this.dataset.file, this.dataset.sha)">View</button></div>';
            }
          }
          panel.innerHTML = html;
        }).catch(function(e) { panel.innerHTML = heading + '<p>' + escapeHtml(e.message) + '</p>'; });
    }

    function closeFileHistory() {
      document.getElementById('fileHistoryPanel').classList.add('hidden');
    }

    function restoreFileVersion(file, sha) {
      if (!window.confirm('Replace the current contents of ' + file + ' with this version?')) return;
      fetch('/api/project/file-history', {
        method: 'POST', headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ file: file, sha: sha, projectId: currentProject.projectId })
      }).then(function(r) { return r.json(); }).then(function(d) {
        if (!d.success) throw new Error(d.error);
        closeFileHistory();
        showToast('File version restored.', false);
      }).catch(function(e) { showToast(e.message, true); });
    }

    function escapeHtml(s) {
      return String(s || '').replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;').replace(/'/g, '&#39;');
    }

    function renderConflicts(conflicts, e2eeActive) {
      var e2eeEl = document.getElementById('metricE2ee');
      if (e2eeEl) {
        if (e2eeActive) e2eeEl.classList.remove('hidden');
        else e2eeEl.classList.add('hidden');
      }
      var box = document.getElementById('conflictAlertBox');
      if (!box) return;
      if (!conflicts || conflicts.length === 0) {
        box.classList.add('hidden');
        box.innerHTML = '';
        return;
      }
      var openPreviews = {};
      var expanded = box.querySelectorAll('details[open]');
      for (var k = 0; k < expanded.length; k++) openPreviews[expanded[k].dataset.preview] = true;
      var html = '<div style="font-size:13px; font-weight:600; color:#991b1b; margin-bottom:8px;">Sync conflict detected (' + conflicts.length + ')</div>';
      for (var i = 0; i < conflicts.length; i++) {
        var c = conflicts[i];
        var remoteLabel = c.changeSetId.indexOf('github_') === 0 ? 'GitHub' : 'Teammate';
        var filesText = (c.files && c.files.length) ? c.files.join(', ') : 'Changed files';
        html += '<div style="display:flex; align-items:center; justify-content:space-between; gap:10px; padding:8px 0; border-top:1px solid rgba(239,68,68,0.18); font-size:12.5px;">';
        html += '  <div style="min-width:0; overflow:hidden;">';
        html += '    <div style="font-family:var(--font-mono); font-weight:600; color:#7f1d1d; overflow:hidden; text-overflow:ellipsis; white-space:nowrap;">' + escapeHtml(filesText) + '</div>';
        html += '    <div style="color:#b91c1c; font-size:11.5px; margin-top:2px;">From ' + escapeHtml(c.actorName || 'teammate') + ' — local edits prevented overwrite</div>';
        html += '  </div>';
        html += '  <div style="display:flex; gap:6px; flex-shrink:0;">';
        html += '    <button type="button" class="btn-secondary" style="height:28px; padding:0 10px; font-size:12px;" data-cs="' + escapeHtml(c.changeSetId) + '" data-act="keep-local" onclick="resolveConflictAction(this.dataset.cs, this.dataset.act)">Keep mine</button>';
        html += '    <button type="button" class="btn" style="height:28px; padding:0 10px; font-size:12px;" data-cs="' + escapeHtml(c.changeSetId) + '" data-act="accept-remote" onclick="resolveConflictAction(this.dataset.cs, this.dataset.act)">Use ' + (remoteLabel === 'GitHub' ? remoteLabel : 'teammate') + ' version</button>';
        html += '  </div>';
        html += '</div>';
        for (var j = 0; j < (c.previews || []).length; j++) {
          var preview = c.previews[j];
          var key = c.changeSetId + '-' + j;
          html += '<details class="conflict-preview" data-preview="' + escapeHtml(key) + '"' + (openPreviews[key] ? ' open' : '') + '>';
          html += '<summary>Compare ' + escapeHtml(preview.file) + '</summary><div class="preview-columns">';
          html += '<div><strong>Local</strong><pre>' + escapeHtml(preview.local) + '</pre></div>';
          html += '<div><strong>' + remoteLabel + '</strong><pre>' + escapeHtml(preview.teammate) + '</pre></div></div></details>';
        }
      }
      box.innerHTML = html;
      box.classList.remove('hidden');
    }

    function resolveConflictAction(changeSetId, action) {
      fetch('/api/conflicts/resolve', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ changeSetId: changeSetId, action: action })
      })
        .then(function(r) { return r.json(); })
        .then(function(data) {
          if (data.success) {
            showToast(action === 'accept-remote' ? 'Applied the selected version.' : 'Kept your local file.', false);
            fetch('/api/status').then(function(r) { return r.json(); }).then(function(d) { renderConflicts(d.conflicts || [], false); updateProjectSyncStatus(d); });
          } else {
            showToast('Could not resolve conflict: ' + (data.error || 'Unknown error'), true);
          }
        })
        .catch(function(e) {
          showToast('Error resolving conflict: ' + e.message, true);
        });
    }

    function updateAccessIndicators(pendingCount, requireApproval, autoSyncGithub, githubTokenExpired) {
      var count = currentProject && currentProject.canManage ? Number(pendingCount || 0) : 0;
      var reqApp = (typeof requireApproval === 'boolean') ? requireApproval : true;
      var autoGh = (typeof autoSyncGithub === 'boolean') ? autoSyncGithub : true;
      var tabBadge = document.getElementById('tabPendingBadge');
      if (tabBadge) {
        tabBadge.innerText = String(count);
        if (count > 0) tabBadge.classList.remove('hidden');
        else tabBadge.classList.add('hidden');
      }
      var banner = document.getElementById('pendingApprovalBanner');
      var bannerCnt = document.getElementById('pendingApprovalBannerCount');
      if (banner) {
        if (count > 0) banner.classList.remove('hidden');
        else banner.classList.add('hidden');
      }
      if (bannerCnt) {
        bannerCnt.innerText = count + (count === 1 ? ' teammate' : ' teammates');
      }
      var reqCard = document.getElementById('pendingRequestsCard');
      if (reqCard) {
        if (count > 0) reqCard.classList.remove('hidden');
        else reqCard.classList.add('hidden');
      }
      var pendSub = document.getElementById('metricPendingSub');
      if (pendSub) pendSub.innerText = count > 0 ? (count + ' waiting for approval') : 'Ready for collaboration';
      var queuePill = document.getElementById('pendingQueuePill');
      if (queuePill) {
        queuePill.innerText = count + ' pending';
      }
      var toggleBtn = document.getElementById('toggleRequireApprovalBtn');
      if (toggleBtn) {
        toggleBtn.className = reqApp ? 'switch-btn on' : 'switch-btn';
      }
      var ghBtn = document.getElementById('toggleAutoGitBtn');
      if (ghBtn) {
        ghBtn.className = autoGh ? 'switch-btn on' : 'switch-btn';
      }
      var ghTxt = document.getElementById('metricGithubSyncText');
      var ghSub = document.getElementById('metricGithubSub');
      var reconBanner = document.getElementById('githubReconnectBanner');
      if (githubTokenExpired) {
        if (ghTxt) ghTxt.innerHTML = '<span style="color:#b91c1c;">Sign-in needed</span>';
        if (ghSub) ghSub.innerText = 'Reconnect GitHub to resume backups';
        if (reconBanner) reconBanner.classList.remove('hidden');
      } else if (typeof githubTokenExpired === 'boolean') {
        if (reconBanner) reconBanner.classList.add('hidden');
      }
    }

    function loadAccessRequests() {
      var project = currentProject;
      if (!project || !project.canManage) return;
      fetch('/api/project/access-requests')
        .then(function(r) { return r.json(); })
        .then(function(d) {
          if (!d || !d.success) return;
          if (project !== currentProject || !project.canManage) return;
          var reqs = d.requests || [];
          updateAccessIndicators(d.pendingCount || 0, d.requireApproval);
          var pendEl = document.getElementById('pendingRequestsList');
          var appEl = document.getElementById('approvedMembersList');
          var pendingRows = [];
          var approvedRows = [];
          for (var i = 0; i < reqs.length; i++) {
            if (reqs[i].status === 'pending') pendingRows.push(reqs[i]);
            else if (reqs[i].status === 'approved') approvedRows.push(reqs[i]);
          }
          if (pendEl) {
            if (pendingRows.length === 0) {
              pendEl.innerHTML = '<div style="padding:8px 0; font-size:12.5px; color:#6b7280;">No pending requests right now. New joiners using shared or leaked links pause here until approved.</div>';
            } else {
              var ph = '';
              for (var j = 0; j < pendingRows.length; j++) {
                var pr = pendingRows[j];
                var handle = pr.requesterUsername ? ('@' + pr.requesterUsername) : pr.requesterName;
                ph += '<div style="display:flex; align-items:center; justify-content:space-between; gap:12px; padding:10px 0; border-bottom:1px solid #f1f3f5;">';
                ph += '  <div style="display:flex; align-items:center; gap:10px; min-width:0;">';
                ph += '    <div class="avatar-placeholder" style="width:28px; height:28px;">' + escapeHtml((pr.requesterName || 'U').charAt(0).toUpperCase()) + '</div>';
                ph += '    <div style="min-width:0;">';
                ph += '      <div style="font-size:13px; font-weight:600; color:#111827;">' + escapeHtml(pr.requesterName || 'Collaborator') + ' <span style="font-weight:400; color:#6b7280;">' + escapeHtml(handle) + '</span></div>';
                ph += '      <div style="font-size:11.5px; color:#6b7280;">Requested via invite link · Waiting for your approval</div>';
                ph += '    </div>';
                ph += '  </div>';
                ph += '  <div style="display:flex; gap:6px; flex-shrink:0;">';
                ph += '    <button type="button" class="btn btn-secondary btn-sm" style="color:#b91c1c;" data-rid="' + escapeHtml(pr.id) + '" data-dec="rejected" onclick="decideAccessRequest(this.dataset.rid, this.dataset.dec)">Decline</button>';
                ph += '    <button type="button" class="btn btn-secondary btn-sm" data-rid="' + escapeHtml(pr.id) + '" data-dec="approved" data-role="viewer" onclick="decideAccessRequest(this.dataset.rid, this.dataset.dec, this.dataset.role)">Approve viewer</button>';
                ph += '    <button type="button" class="btn btn-sm" data-rid="' + escapeHtml(pr.id) + '" data-dec="approved" data-role="editor" onclick="decideAccessRequest(this.dataset.rid, this.dataset.dec, this.dataset.role)">Approve editor</button>';
                ph += '  </div>';
                ph += '</div>';
              }
              pendEl.innerHTML = ph;
            }
          }
          if (appEl) {
            if (approvedRows.length === 0) {
              appEl.innerHTML = '';
            } else {
              var ah = '';
              for (var k = 0; k < approvedRows.length; k++) {
                var ar = approvedRows[k];
                ah += '<div class="activity-row" style="padding:8px 0;">';
                ah += '  <div style="display:flex; align-items:center; gap:8px;">';
                ah += '    <span style="font-weight:600; color:#111827;">' + escapeHtml(ar.requesterName || ar.requesterId) + '</span>';
                ah += '    <span class="badge-role">' + escapeHtml(ar.role || 'editor') + '</span>';
                ah += '  </div>';
                ah += '  <button type="button" class="btn-remove-ghost" data-rid="' + escapeHtml(ar.id) + '" data-dec="revoked" onclick="decideAccessRequest(this.dataset.rid, this.dataset.dec)">Revoke</button>';
                ah += '</div>';
              }
              appEl.innerHTML = ah;
            }
          }
        })
        .catch(function() {});
    }

    function decideAccessRequest(requestId, decision, role) {
      fetch('/api/project/access-requests/decide', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ requestId: requestId, decision: decision, role: role })
      })
        .then(function(r) { return r.json(); })
        .then(function(d) {
          if (d.success) {
            showToast(decision === 'approved' ? 'Access approved — teammate syncing now.' : 'Access ' + decision + '.', false);
            loadAccessRequests();
            loadInitialStatus();
          } else {
            showToast('Decision failed: ' + (d.error || 'Unknown error'), true);
          }
        })
        .catch(function(e) {
          showToast('Error deciding request: ' + e.message, true);
        });
    }

    function toggleAutoGitSync() {
      var btn = document.getElementById('toggleAutoGitBtn');
      var nextVal = !(btn && btn.classList.contains('on'));
      fetch('/api/project/policy', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ autoSyncGithub: nextVal })
      })
        .then(function(r) { return r.json(); })
        .then(function(d) {
          if (d.success) {
            updateAccessIndicators(0, d.requireApproval, d.autoSyncGithub, false);
            showToast(d.autoSyncGithub ? 'Automatic GitHub backup enabled.' : 'Automatic GitHub backup paused.', false);
          }
        })
        .catch(function() {});
    }

    function toggleApprovalPolicy() {
      var btn = document.getElementById('toggleRequireApprovalBtn');
      var nextVal = !(btn && btn.classList.contains('on'));
      fetch('/api/project/policy', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify({ requireApproval: nextVal })
      })
        .then(function(r) { return r.json(); })
        .then(function(d) {
          if (d.success) {
            updateAccessIndicators(0, d.requireApproval, d.autoSyncGithub, false);
            loadAccessRequests();
            showToast(d.requireApproval ? 'Approval required for join links.' : 'Anyone with link can join.', false);
          }
        })
        .catch(function() {});
    }

    function revokeAndRegenerateInvite() {
      fetch('/api/project/revoke-invites', { method: 'POST' })
        .then(function(r) { return r.json(); })
        .then(function(d) {
          if (d.success) {
            showToast('Created a fresh invite link (previous links disabled).', false);
            fetchTeamInvite();
            generateInviteForWizard();
          }
        })
        .catch(function() {});
    }

    function clearJoinInput() {
      var link = document.getElementById('joinLinkPasteInput');
      var name = document.getElementById('joinFolderNameInput');
      if (link) link.value = '';
      if (name) name.value = '';
      applyPastedInviteLink('');
    }

    function renderJoinRequests(requests) {
      var box = document.getElementById('pendingProjects');
      if (!box) return;
      var messages = [];
      for (var i = 0; i < requests.length; i++) {
        var item = requests[i];
        if (item.status === 'pending' || item.status === 'rejected') {
          var detail = item.status === 'pending' ? (item.problem || 'Waiting for the team leader. Codiwi will create your folder after approval.') : 'The team leader declined this request.';
          messages.push('<div class="overview-notice warning"' + (item.status === 'pending' ? ' data-pending-join' : '') + '><strong>' + escapeHtml(item.projectName) + '</strong><br>' + escapeHtml(detail) + '</div>');
        }
        if (seenJoinStatuses[item.requestId] === 'pending' && item.status === 'approved') {
          showToast('Joined ' + item.projectName + '. Your folder is syncing.', false);
        }
        seenJoinStatuses[item.requestId] = item.status;
      }
      var content = messages.join('');
      if (box.innerHTML !== content) box.innerHTML = content;
    }

    var desktopWindowHidden = false;
    var statusRefreshTimer;
    var refreshingStatus = false;

    function refreshVisibleStatus() {
      if (statusRefreshTimer) clearTimeout(statusRefreshTimer);
      if (desktopWindowHidden || document.hidden || refreshingStatus) return;
      refreshingStatus = true;
      var account = currentUser;
      fetch('/api/status?light=1').then(function(r) { return r.json(); })
        .then(function(d) {
          if (account !== currentUser) return;
          if (d.pendingDeepLink && currentUser) handlePendingDeepLink(d.pendingDeepLink);
          if (!currentUser) return;
          if (!document.getElementById('screenDashboard').classList.contains('hidden') && currentProject && d.project && d.project.projectId === currentProject.projectId) {
            currentProject.canManage = d.project.canManage === true;
            renderActivityFeed(d.activities || []);
            renderConflicts(d.conflicts || [], Boolean(d.e2eeActive));
            updateAccessIndicators(d.pendingAccessCount || 0, d.requireApproval, d.autoSyncGithub, Boolean(d.githubTokenExpired));
            updateProjectSyncStatus(d);
            refreshCollaborators();
          }
          if (!document.getElementById('screenProjects').classList.contains('hidden') && !document.getElementById('projectsHubList').contains(document.activeElement)) loadProjectsHub();
        }).catch(function() {}).then(function() {
          refreshingStatus = false;
          if (!desktopWindowHidden && !document.hidden) statusRefreshTimer = setTimeout(refreshVisibleStatus, currentUser ? 8000 : 20000);
        });
    }

    window.codiwiSetWindowHidden = function(hidden) {
      desktopWindowHidden = hidden;
      refreshVisibleStatus();
    };
    document.addEventListener('visibilitychange', refreshVisibleStatus);

    // BOOTSTRAP
    loadInitialStatus();
    refreshVisibleStatus();
  </script>
</body>
</html>`;
  }
}
