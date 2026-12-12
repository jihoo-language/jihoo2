import fs from 'node:fs';
import path from 'node:path';
import { repo } from './toc.mjs';

// The documentation and playground show the same source, without the preamble.
export function readExample(file) {
  const src = fs.readFileSync(path.join(repo, 'examples', file), 'utf-8');
  // The comment block at the top (after an optional `#![...]`) explains the example.
  const lines = src.split('\n');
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
  return { attr, commands, prose, code };
}
