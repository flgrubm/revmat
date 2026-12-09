// Astro builds the site into dist/ as static files; nothing of Astro's runs
// on a server. The pages, the library's sources and the API docs' index are
// read at build time (.cache/repo and .cache/lean-docs, linked by the
// website shell and the nix build; modules/website/) and rendered then; no
// page ships a script.
// Stack: ~/Projects/own/website-stack/stack-spec.md, with the overrides in
// website/README.md §5.
import { existsSync, realpathSync } from "node:fs";
import { dirname } from "node:path";
import { fileURLToPath } from "node:url";
import tailwindcss from "@tailwindcss/vite";
import { defineConfig } from "astro/config";
import { cspHashes } from "./src/integrations/csp-hashes";

// The path the site is served under, starting and ending with `/': `/revmat/'
// on GitHub Pages (modules/website/site.nix, .github/workflows/site.yml).
const base = process.env["BASE_PATH"] ?? "/";
if (!/^\/([A-Za-z0-9._~-]+\/)*$/.test(base)) {
  throw new Error(`BASE_PATH must start and end with "/": ${JSON.stringify(base)}`);
}

// node_modules/* and .cache/* link into the Nix store or the repository
// (modules/website/shell.nix); Vite must be allowed to read there.
const here = fileURLToPath(new URL(".", import.meta.url));
const linked = ["node_modules/astro", ".cache/repo", ".cache/lean-docs"]
  .map((p) => fileURLToPath(new URL(p, import.meta.url)))
  .filter((p) => existsSync(p))
  .map((p) => dirname(realpathSync(p)));

export default defineConfig({
  output: "static",
  base,
  // Every page is built as <route>/index.html; links carry the slash.
  trailingSlash: "always",
  build: {
    format: "directory",
    // All CSS from files: style-src 'self' with no exception (stack-spec §4.2).
    inlineStylesheets: "never",
  },
  devToolbar: { enabled: false },
  // The pages are rendered by the site's own pipeline (src/lib/markdown.ts),
  // never by Astro's Markdown.
  markdown: { syntaxHighlight: false },
  compressHTML: true,
  integrations: [cspHashes()],
  vite: {
    plugins: [tailwindcss()],
    build: {
      // Nothing inlined as a data: URI, which the policy would block.
      assetsInlineLimit: 0,
    },
    server: {
      fs: { allow: [here, ...linked] },
    },
  },
});
