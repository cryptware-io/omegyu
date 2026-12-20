import { reactRouter } from '@react-router/dev/vite';
import { defineConfig } from 'vite';
const headers = {
  'Cross-Origin-Opener-Policy': 'same-origin',
  'Cross-Origin-Embedder-Policy': 'require-corp',
};
export default defineConfig({
  plugins: [reactRouter()],
  server: { headers },
  preview: { headers },
  build: { target: 'es2022', assetsInlineLimit: 0, manifest: true },
  environments: {
    client: {
      build: {
        rolldownOptions: {
          output: {
            // Group modules by where readers need them. Keep the editor,
            // optional Vim bindings and individual builds out of the shell.
            codeSplitting: {
              groups: [
                { name: 'react', test: /\/node_modules\/(react|react-dom|react-router)\// },
                {
                  name: 'shell',
                  test: /\/src\/(arrow|catalog|checker|setup|content\/(routes|site)|generated\/(index|checker|files|declarations))\./,
                },
                {
                  name: 'workspace',
                  test: /\/src\/(artifact|code|copy|file-syntax|proof-plates|snippet|socket|syntax|vim|workbench|workspace-title|generated\/(trace|counter))\./,
                },
                {
                  name: 'examples',
                  test: /\/generated\/playground\.json$/,
                },
                {
                  name: 'start',
                  test: /\/src\/(guide|content\/(start|section))\./,
                },
                {
                  name: 'guide',
                  test: /\/src\/(content\/|generated\/guide\.json)/,
                },
                {
                  name: 'codemirror',
                  test: /\/node_modules\/(@codemirror|@lezer|style-mod|crelt|w3c-keyname)\//,
                },
              ],
            },
          },
        },
      },
    },
  },
});
