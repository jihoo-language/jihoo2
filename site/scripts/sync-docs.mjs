// Builds pages for the website from the repository's own documentation, so that
// `docs/` and `examples/` stay the single source of truth:
//
//   docs/**/*.md   -> one page each, placed as docs/README.md's table of contents says
//   examples/*.jh and examples/cubical/*.jhp -> leading comment, commands and code
//   src/generated/nav.json -> the sidebar: the table of contents, with the
//                  examples after the language
//
// Relative links between the Markdown files become links between pages, links
// to other files of the repository point to GitHub, and a link to a file that
// does not exist stops the build. The output directories are generated (and
// git-ignored); edit the sources.

import fs from 'node:fs';
import path from 'node:path';
import { docs, readToc, repo } from './toc.mjs';
import { programs, proofs, readExample } from './example.mjs';

const site = path.join(repo, 'site');
const out = path.join(site, 'src/content/docs');
const github = 'https://github.com/jihoo-language/jihoo2/blob/main';
const { groups, pages } = readToc();
const examplePages = new Map([...programs, ...proofs].map(({ id, file }) => [
  path.join('examples', file), `examples/${id}`,
]));
const errors = [];

function reset(dir) {
  fs.rmSync(path.join(out, dir), { recursive: true, force: true });
  fs.mkdirSync(path.join(out, dir), { recursive: true });
}

function writePage(slug, { title, description, source }, body) {
  // Keep the TOC route authoritative: Astro otherwise normalizes punctuation
  // in filenames (for example, `0.6-notes`) into a different slug.
  const front = ['---', `title: ${JSON.stringify(title)}`, `slug: ${JSON.stringify(slug)}`];
  if (description) front.push(`description: ${JSON.stringify(description)}`);
  if (source) front.push(`source: ${JSON.stringify(source)}`);
  front.push('---', '');
  fs.mkdirSync(path.dirname(path.join(out, slug)), { recursive: true });
  fs.writeFileSync(path.join(out, `${slug}.md`), front.join('\n') + body.trim() + '\n');
}

/** The page a repository file is shown on, if it has one. */
function pageOf(abs) {
  const rel = path.relative(repo, abs);
  if (rel.startsWith('docs' + path.sep)) {
    return pages.find((p) => path.join('docs', p.file) === rel)?.slug;
  }
  const handwritten = rel.match(/^site\/src\/content\/docs\/(.+)\.mdx?$/);
  if (handwritten) return handwritten[1].replace(/(^|\/)index$/, '');
  return examplePages.get(rel);
}

/** A link from page `from` to page `to`, relative so that any base path works. */
function relative(from, to, hash = '') {
  return '../'.repeat(from.split('/').length) + (to ? `${to}/` : '') + hash;
}

/** Applies `f` to the text outside fenced code blocks. */
function outsideCode(md, f) {
  return md
    .split(/(^```[\s\S]*?^```)/m)
    .map((part, i) => (i % 2 ? part : f(part)))
    .join('');
}

/** Rewrites `[text](target)` links in `md`, a file at `file` shown as page `slug`. */
function links(md, file, slug) {
  return outsideCode(md, (text) =>
    // Inline code is left alone: `[x](y)` there is not a link. A link's
    // label may wrap across lines or hold code, including `]`.
    text.replace(/\[((?:`[^`\n]*`|[^\[\]`\n]|\n(?!\s*\n))*)\]\(([^)\s]+)\)|(`[^`\n]*`)/g, (m, label, target, code) => {
      if (code || /^([a-z]+:|#)/.test(target)) return m;
      const [p, hash = ''] = target.split(/(?=#)/);
      const abs = path.resolve(path.dirname(file), p);
      if (!fs.existsSync(abs)) {
        errors.push(`${path.relative(repo, file)}: link to a missing file: ${target}`);
        return m;
      }
      const to = pageOf(abs);
      if (to !== undefined) return `[${label}](${relative(slug, to, hash)})`;
      if (abs.endsWith('.md') && abs.startsWith(docs)) {
        errors.push(`${path.relative(repo, file)}: ${target} is not in docs/README.md`);
        return m;
      }
      return `[${label}](${github}/${path.relative(repo, abs)}${hash})`;
    }),
  );
}

/** Turns repository paths in code spans into links: to their page, or to GitHub. */
function linkPaths(md, slug) {
  return outsideCode(md, (text) =>
    text.replace(/(?<!\[)`((?:crates|lib|backend-llvm|examples|tests|docs|site)\/[\w./-]+)`/g, (m, p) => {
      const abs = path.join(repo, p);
      if (!fs.existsSync(abs)) return m;
      const to = pageOf(abs);
      return to !== undefined ? `[\`${p}\`](${relative(slug, to)})` : `[\`${p}\`](${github}/${p})`;
    }),
  );
}

function firstParagraph(md) {
  return md
    .split(/\n\s*\n/)
    .map((p) => p.trim())
    .find((p) => p && !/^(#|```|\||-|\d+\.)/.test(p))
    ?.replace(/\s+/g, ' ')
    .replace(/\[([^\]]*)\]\([^)]*\)/g, '$1')
    .replace(/[`*]/g, '');
}

// ---- docs/ ----

for (const group of groups) reset(group.dir);

for (const page of pages) {
  const file = path.join(docs, page.file);
  if (!fs.existsSync(file)) {
    errors.push(`docs/README.md: ${page.file} does not exist`);
    continue;
  }
  const md = fs.readFileSync(file, 'utf-8');
  // The `# Title` line is the page title; the TOC names the page in the sidebar.
  const title = md.match(/^# (.+)$/m)?.[1] ?? page.title;
  const body = linkPaths(links(md.replace(/^# .*\n/, ''), file, page.slug), page.slug);
  writePage(page.slug, { title, description: firstParagraph(body), source: `docs/${page.file}` }, body);
}

// Every page in docs/ must be reachable from the table of contents.
(function walk(dir) {
  for (const f of fs.readdirSync(dir, { withFileTypes: true })) {
    const abs = path.join(dir, f.name);
    const rel = path.relative(docs, abs);
    if (f.isDirectory()) walk(abs);
    else if (f.name.endsWith('.md') && rel !== 'README.md' && !pages.some((p) => p.file === rel)) {
      errors.push(`docs/${rel} is not in the table of contents in docs/README.md`);
    }
  }
})(docs);

// ---- programs and cubical proofs ----

reset('examples');
function examplePage({ file, title, id }) {
  const { attr, commands, prose, code } = readExample(file);
  const slug = `examples/${id}`;
  const proof = file.endsWith('.jhp');
  const guide = proof ? `[Cubical proof guide](${relative(slug, 'language/cubical')}) · ` : '';
  const body = [
    linkPaths(prose, slug),
    commands.length ? '```sh\n' + commands.join('\n') + '\n```' : '',
    '```' + (proof ? 'jhp' : 'jihoo') + ` title="examples/${file}"\n` + code + '\n```',
    `${guide}[View on GitHub](${github}/examples/${file})`,
  ]
    .filter(Boolean)
    .join('\n\n');
  writePage(slug, { title, description: firstParagraph(prose), source: `examples/${file}` }, body);
  // Examples for another profile are marked with it in the sidebar.
  return { label: title, slug, ...(attr && { badge: attr }) };
}

const exampleNav = programs.map(examplePage);
const bridge = exampleNav.findIndex((page) => page.slug === 'examples/cubical');
exampleNav.splice(bridge + 1, 0, { label: 'Cubical proofs', items: proofs.map(examplePage) });

// ---- the sidebar ----

const entry = (item) => ('slug' in item ? { label: item.title, slug: item.slug } : { label: item.label, items: item.items.map(entry) });
const nav = [
  { label: 'Start here', items: [{ label: 'Getting started', slug: 'start/getting-started' }] },
  ...groups.flatMap((g) => {
    const group = { label: g.label, items: g.items.map(entry) };
    return g.label === 'Language' ? [group, { label: 'Examples', items: exampleNav }] : [group];
  }),
];
fs.mkdirSync(path.join(site, 'src/generated'), { recursive: true });
fs.writeFileSync(path.join(site, 'src/generated/nav.json'), JSON.stringify(nav, null, 2) + '\n');

if (errors.length) {
  console.error(errors.map((e) => `error: ${e}`).join('\n'));
  process.exit(1);
}
console.log(`synced ${pages.length} pages from docs/, ${programs.length} programs and ${proofs.length} proofs`);
