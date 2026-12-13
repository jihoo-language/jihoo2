// Run after './dev'. The browser gets the compiler and standard
// library from the same checkout. Neither artifact belongs in git.
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import { docs, readToc, repo } from './toc.mjs';
import { programs, proofs, readExample } from './example.mjs';
import { run } from '../src/lib/playground.ts';
import { samples } from '../src/lib/samples.ts';

const dir = path.join(repo, 'site/src/generated/playground');
const wasm = path.join(dir, 'jihoo.wasm');
const lib = path.join(repo, 'lib');
if (!fs.existsSync(path.join(repo, 'out/dev-jihoo'))) {
  throw new Error('Run "./dev" from the repository root before building the playground.');
}
fs.mkdirSync(dir, { recursive: true });
execFileSync('out/dev-jihoo', [
  'build', '--target', 'wasm32', '--wasm-stack-size', '33554432', '--release', 'compiler/main.jh', '-o', wasm,
], { cwd: repo, env: { ...process.env, JIHOO_PATH: lib, JIHOO_BACKEND: 'wasm' }, stdio: 'inherit' });

const library = Object.fromEntries(fs.readdirSync(path.join(lib, 'std'))
  .filter((name) => name.endsWith('.jh'))
  .map((name) => [name, fs.readFileSync(path.join(lib, 'std', name), 'utf8')]));
fs.writeFileSync(path.join(dir, 'std.json'), JSON.stringify(library));

const compiler = new WebAssembly.Module(fs.readFileSync(wasm));
for (const sample of samples) {
  const result = run({ compiler, library }, sample.file, sample.code);
  assert.equal(result.phase, sample.error ? 'compile' : 'run', result.output);
  if (sample.error) {
    assert.notEqual(result.status, 0);
    assert.ok(result.output.includes(sample.output), result.output);
  } else {
    assert.equal(result.status, 0, result.output);
    assert.equal(result.output.trimEnd(), sample.output);
  }
  console.log(`checked ${sample.file}`);
}

// Only offer programs that run without command-line input or host files.
const runnable = ['hello', 'closures', 'generics', 'ownership', 'words', 'extents', 'reversible', 'adjoint', 'cubical'];
const selected = runnable.map((id) => {
  const example = programs.find((p) => p.id === id);
  assert.ok(example, `Missing example ${id}`);
  return example;
});
const examples = [...selected, ...proofs].map(({ id, title, file: pathInExamples }) => {
  const file = path.posix.basename(pathInExamples);
  const proof = file.endsWith('.jhp');
  // Preserve proof diagrams, comments and original line numbers in the editor.
  const example = readExample(pathInExamples);
  const code = proof ? example.source : example.code;
  assert.ok(code.length <= 32768, `${file} exceeds the playground source limit`);
  const result = run({ compiler, library }, file, code);
  assert.equal(result.status, 0, `${file}\n${result.output}`);
  assert.equal(result.phase, proof ? 'prove' : 'run');
  if (proof) {
    const expected = execFileSync('out/dev-jihoo', ['prove', `examples/${pathInExamples}`], { cwd: repo, encoding: 'utf8' });
    assert.equal(result.output, expected, file);
  }
  console.log(`checked examples/${pathInExamples}`);
  return { id, title, file, code, output: result.output.trimEnd() };
});

// Check each proof block as a fresh file. An immediately following text
// block is its expected output. Named blocks can open in the playground.
for (const page of readToc().pages) {
  const source = fs.readFileSync(path.join(docs, page.file), 'utf8').replaceAll('\r\n', '\n');
  const blocks = source.matchAll(/^```jhp\b([^\n]*)\n([\s\S]*?)^```[ \t]*$/gm);
  for (const block of blocks) {
    const line = source.slice(0, block.index).split('\n').length;
    const where = `docs/${page.file}:${line}`;
    const name = block[1].match(/title="([\w-]+)\.jhp"/)?.[1];
    const file = name ? `${name}.jhp` : 'proof.jhp';
    const code = block[2].trimEnd();
    assert.ok(code.length <= 32768, `${where} exceeds the playground source limit`);
    const result = run({ compiler, library }, file, code);
    assert.equal(result.status, 0, `${where}\n${result.output}`);
    const after = source.slice(block.index + block[0].length);
    const expected = after.match(/^\n\n?```text\n([\s\S]*?)\n```(?:\n|$)/);
    if (expected) assert.equal(result.output, expected[1] + '\n', where);
    if (name) {
      const id = `proof-${name}`;
      assert.ok(!examples.some((e) => e.id === id), `${where} duplicates ${id}`);
      examples.push({ id, title: file, file, code, doc: page.slug, output: result.output.trimEnd() });
    }
    console.log(`checked ${where} (${file})`);
  }
}

// A failed check must discard any output from earlier commands.
const rejected = run({ compiler, library }, 'broken.jhp', 'type true; eval true;\ncheck path(i, true) : Path(Bool, true, false);');
assert.equal(rejected.phase, 'prove');
assert.equal(rejected.status, 1);
assert.match(rejected.output, /^error: broken\.jhp:2:7: .*endpoint at 1/);
fs.writeFileSync(path.join(dir, 'examples.json'), JSON.stringify(examples));
