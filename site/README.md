# jihoo2 website

[Astro](https://astro.build) builds a static site with a language playground,
a documentation search index and pages generated from this checkout.

## Local preview

From the repository root, prepare the development compiler and start the
Node.js 24 shell.

```sh
graft task dev --locked
graft develop .#site
cd site
npm ci
npm run playground
npm run dev
```

Open [the local site](http://localhost:4321/jihoo2/). Edit a program and use
**Run**, Ctrl+Enter or ⌘+Enter. Use **Stop** to cancel it. To check the
production build, stop the development server and run the following commands.

```sh
npm run build
npm run preview
```

For a quick documentation preview on a fresh checkout, skip `graft task dev`
and `npm run playground`. The home page still shows the starter programs and
their expected results. The editor and Run button require the browser compiler.

## Playground

[The build script](scripts/build-playground.mjs) uses `out/dev-jihoo` to
compile `compiler/main.jh` to WebAssembly and packages the `lib/std/*.jh`
sources. It checks each [starter](src/lib/samples.ts) against its expected
output or diagnostic. It also runs the selected programs in `examples/` and
records their output for the preview. A matching **Open in playground** link
appears on each of those example pages.

After compiler or library changes, rerun `graft task dev --locked` in the
repository root. Run `npm run playground` in `site/` after changing the
compiler, library, starters or selected examples. The generated files in
`src/generated/playground/` are ignored by Git.

The browser loads the compiler and library on the first run. A
[worker](src/lib/playground.worker.ts) runs the compiler and the program
with the [same WASI adapter](src/lib/playground.ts) as the build checks.
Source edits stay in memory in the current tab. An example link selects a
bundled source file and waits for the reader to run it.

Each run takes a single source file of up to 32,768 characters. The program
starts with empty standard input and no host directories or environment
variables. Compilation and execution share an eight-second budget after
loading. Combined standard output and error are limited to 64 KiB.

## Content and links

`npm run dev` and `npm run build` start with [`npm run sync`](scripts/sync-docs.mjs).
Edit the source files in the repository and rerun the sync to pick up changes.

- Add a Markdown page with a `# Title` under `docs/` and register it in
  [`docs/README.md`](../docs/README.md). Its section sets the route and
  sidebar order. The sync checks the table of contents and file references.
- Add an example under `examples/`. Its leading comment becomes the page
  introduction. [The same reader](scripts/example.mjs) extracts the program
  for the page and the playground.
- Edit [Getting started](src/content/docs/start/getting-started.md) directly.
  The release script updates its download commands and `RELEASE` in
  [`src/lib/site.ts`](src/lib/site.ts).

The production build [checks internal links and anchors](scripts/check-links.mjs)
across all HTML pages, including shared navigation, the search index and
the playground asset URLs.

| File | Purpose |
| --- | --- |
| `src/pages/index.astro` and `src/styles/home.css` | Home page and Linux install commands |
| `src/components/Playground.astro` | Example selection, editor and console |
| `src/pages/[...slug].astro` | Documentation and example pages |
| `src/pages/search.json.ts` | Search index loaded on the first search |
| `src/layouts/Base.astro` | Header, footer, theme, search and code block controls |
| `src/layouts/Docs.astro` | Sidebar, page outline and previous and next pages |
| `src/styles/global.css` | Shared layout, documentation and themes |
| `src/jihoo.tmLanguage.json` | Shiki syntax highlighting for documentation code blocks |

## Publishing

[The Pages workflow](../.github/workflows/pages.yml) builds and checks the
playground before publishing `dist/`. It runs on relevant pushes to `main`
and can also be started manually. `SITE_URL` and `BASE_PATH` default to
`https://jihoo-language.github.io` and `/jihoo2`. The workflow supplies the
origin and base path from GitHub Pages.
