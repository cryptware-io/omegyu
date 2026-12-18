// Portable compiler driver for hosts without a native 32-bit Lean binary.
const path = require('node:path');
const fs = require('node:fs');
const vm = require('node:vm');
const { createRequire } = require('node:module');
const wasm = path.join(process.env.OMEGYU_BROWSER_LEAN, 'wasm');
const file = path.join(wasm, 'bin/lean.js');
const runtime = {
  thisProgram: file,
  arguments: process.argv.slice(2),
  locateFile: (f) => path.join(wasm, 'bin', f),
  INITIAL_MEMORY: 2 ** 31,
  preRun: [
    () => {
      const { FS, ENV } = runtime;
      const repo = path.resolve(process.cwd(), '..');
      for (const root of [repo, wasm]) {
        FS.mkdirTree(root);
        FS.mount(FS.filesystems.NODEFS, { root }, root);
      }
      ENV.LEAN_PATH = process.env.LEAN_PATH + ':' + path.join(wasm, 'lib/lean');
      FS.chdir(process.cwd());
    },
  ],
};
const load = vm.compileFunction(
  'Module = arguments[5];\n' + fs.readFileSync(file, 'utf8'),
  ['exports', 'require', 'module', '__filename', '__dirname'],
  { filename: file },
);
load({}, createRequire(file), { exports: {} }, file, path.dirname(file), runtime);
