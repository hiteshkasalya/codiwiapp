import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import vm from 'node:vm';
import { darkTokens } from '@codesync/ui';
import { DaemonManagerService } from '../src/services/daemon-manager.js';
import { DesktopPairingService } from '../src/services/desktop-pairing.js';
import { ProjectAuthorizationService } from '../src/services/project-auth.js';
import { DesktopServer } from '../src/server/desktop.server.js';

const configDir = fs.mkdtempSync(path.join(os.tmpdir(), 'codiwi-theme-test-'));
process.env.CODESYNC_CONFIG_DIR = configDir;
process.env.NODE_ENV = 'test';
test.after(() => fs.rmSync(configDir, { recursive: true, force: true }));

async function renderPage(context: { after: (fn: () => Promise<void>) => void }): Promise<string> {
  const daemonMgr = new DaemonManagerService({ autoStartDaemon: false, daemonPort: 0, cloudPort: 0, cloudHost: '127.0.0.1' });
  const server = new DesktopServer({ port: 0, host: '127.0.0.1' }, daemonMgr, new DesktopPairingService(), new ProjectAuthorizationService());
  context.after(() => server.stop());
  await server.start();
  return (await fetch(`http://127.0.0.1:${server.getPort()}/`)).text();
}

// Minimal browser stand-in: an <html> element, a cookie jar and the toast hook.
function browserWith(cookie: string) {
  const attrs: Record<string, string> = { 'data-theme': 'light' };
  const jar = new Map(cookie.split('; ').filter(Boolean).map(pair => pair.split('=') as [string, string]));
  const toasts: string[] = [];
  const document = {
    documentElement: {
      getAttribute: (name: string) => attrs[name] ?? null,
      setAttribute: (name: string, value: string) => { attrs[name] = value; },
    },
    get cookie() { return [...jar].map(([k, v]) => `${k}=${v}`).join('; '); },
    set cookie(value: string) { const [k, v] = value.split(';')[0].split('='); jar.set(k, v); },
  };
  const sandbox = vm.createContext({ document, showToast: (message: string) => toasts.push(message) });
  return { sandbox, theme: () => attrs['data-theme'], jar, toasts };
}

test('Theme toggle applies a real dark theme and remembers it', async context => {
  const page = await renderPage(context);

  assert.match(page, /<html lang="en" data-theme="light">/);
  const darkBlock = page.match(/html\[data-theme="dark"\] \{([\s\S]*?)\}/);
  assert.ok(darkBlock, 'page defines a dark theme');
  assert.match(darkBlock[1], new RegExp(`--bg-canvas: ${darkTokens.canvas};`));
  assert.match(darkBlock[1], new RegExp(`--text-primary: ${darkTokens.textPrimary};`));

  // Surfaces must go through tokens, or they stay white in dark mode.
  const stylesheet = page.slice(page.indexOf('CODIWI MODERN LIGHT DESIGN SYSTEM'), page.indexOf('</style>', page.indexOf('CODIWI MODERN LIGHT DESIGN SYSTEM')));
  assert.doesNotMatch(stylesheet, /background(-color)?:\s*(#fff\b|#ffffff\b|white\b)/i);

  const bootScript = page.match(/<head>[\s\S]*?<script>([\s\S]*?)<\/script>/)?.[1];
  const toggleSource = page.match(/function toggleTheme\(\) \{[\s\S]*?\n    \}/)?.[0];
  assert.ok(bootScript && toggleSource);

  const fresh = browserWith('');
  vm.runInContext(bootScript, fresh.sandbox);
  assert.equal(fresh.theme(), 'light');
  vm.runInContext(toggleSource + '; toggleTheme();', fresh.sandbox);
  assert.equal(fresh.theme(), 'dark');
  assert.equal(fresh.jar.get('codiwi-theme'), 'dark');
  assert.deepEqual(fresh.toasts, ['Switched to dark theme']);
  vm.runInContext('toggleTheme();', fresh.sandbox);
  assert.equal(fresh.theme(), 'light');
  assert.equal(fresh.jar.get('codiwi-theme'), 'light');
  assert.deepEqual(fresh.toasts, ['Switched to dark theme', 'Switched to light theme']);

  const returning = browserWith('other=1; codiwi-theme=dark');
  vm.runInContext(bootScript, returning.sandbox);
  assert.equal(returning.theme(), 'dark');

  const tampered = browserWith('codiwi-theme=darkish');
  vm.runInContext(bootScript, tampered.sandbox);
  assert.equal(tampered.theme(), 'light');
});
