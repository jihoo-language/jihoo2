// @ts-check
import fs from 'node:fs';
import { defineConfig } from 'astro/config';

// Syntax highlighting for Jihoo programs and cubical proofs.
const langs = ['jihoo', 'jhp'].map((name) =>
  JSON.parse(fs.readFileSync(new URL(`./src/${name}.tmLanguage.json`, import.meta.url), 'utf-8')),
);

// ```lang title="file.jh" puts the title above the block: the layout draws the
// frame from data-title (see src/styles/global.css and the copy button script).
/** @type {import('shiki').ShikiTransformer} */
const titles = {
  name: 'jihoo:titles',
  pre(node) {
    const title = this.options.meta?.__raw?.match(/title="([^"]*)"/)?.[1];
    if (title) node.properties['data-title'] = title;
    const proof = title?.match(/^([\w-]+)\.jhp$/);
    if (proof) node.properties.id = `proof-${proof[1]}`;
    const diagram = this.options.meta?.__raw?.match(/diagram="([\w-]+)"/)?.[1];
    if (diagram) node.properties['data-diagram'] = diagram;
  },
};

// GitHub Pages serves the site under /<repository>/. The deploy workflow passes
// the exact origin and path; these defaults match github.com/jihoo-language/jihoo2.
export default defineConfig({
  site: process.env.SITE_URL ?? 'https://jihoo-language.github.io',
  base: process.env.BASE_PATH ?? '/jihoo2',
  trailingSlash: 'always',
  // A dependency first discovered in the worker makes Vite reload the page
  // on the very first run, discarding any edits in the playground.
  vite: { optimizeDeps: { include: ['@bjorn3/browser_wasi_shim'] } },
  markdown: {
    shikiConfig: {
      themes: { light: 'github-light', dark: 'github-dark-dimmed' },
      defaultColor: false,
      langs,
      transformers: [titles],
    },
  },
});
