import fs from 'node:fs';
import path from 'node:path';
import { repo } from './toc.mjs';

// A reading order for the proofs. New fixtures appear after these until
// they get a title and a place in the sequence.
const titles = new Map([
  ['intro', 'Dependent results'],
  ['implicit', 'Implicit arguments'],
  ['vectors', 'Vector lookup'],
  ['add_comm', 'Commutative addition'],
  ['cell', 'Grid cell bounds'],
  ['filling', 'Filling a square'],
  ['square', 'Transporting paths'],
  ['boxes', 'Composing boxes'],
  ['swap', 'Swapping a pair'],
  ['negation', 'Boolean negation'],
  ['univalence', 'Univalence'],
]);

function files(dir, extension, first) {
  const names = fs.readdirSync(path.join(repo, 'examples', dir))
    .filter((file) => file.endsWith(extension))
    .map((file) => path.basename(file, extension));
  const rank = (name) => first.includes(name) ? first.indexOf(name) : first.length;
  return names.sort((a, b) => rank(a) - rank(b) || a.localeCompare(b)).map((name) => {
    const id = path.posix.join(dir, name);
    const title = dir ? titles.get(name) ?? name.replaceAll('_', ' ') : name;
    return { id, title, file: id + extension };
  });
}

export const programs = files('', '.jh', ['hello', 'fib']);
export const proofs = files('cubical', '.jhp', [...titles.keys()]);

export function readExample(file) {
  const source = fs.readFileSync(path.join(repo, 'examples', file), 'utf-8').replaceAll('\r\n', '\n').trimEnd();
  // The comment block at the top (after an optional `#![...]`) explains the example.
  const lines = source.split('\n');
  const attr = lines[0].match(/^#!\[(\w+)\]/)?.[1];
  let start = attr ? 1 : 0;
  const comment = [];
  while (start < lines.length && lines[start].startsWith('//')) {
    comment.push(lines[start].replace(/^\/\/ ?/, ''));
    start++;
  }
  const commands = comment.filter((l) => /^\s+jihoo /.test(l)).map((l) => l.trim());
  const prose = comment.filter((l) => !/^\s+jihoo /.test(l)).join('\n').trim();
  // The header comment is shown as text above, so the code starts after it.
  const code = [...(attr ? [lines[0]] : []), ...lines.slice(start)]
    .join('\n')
    .replace(/^\s*\n/, '')
    .trimEnd();
  if (file.endsWith('.jhp') && !commands.length) commands.push('./dev', 'out/dev-jihoo prove examples/' + file);
  return { attr, commands, prose, code, source };
}
