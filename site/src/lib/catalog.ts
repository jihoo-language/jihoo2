import type { Sample } from './samples';

// The browser toolchain is optional for a docs-only checkout. Vite fingerprints
// these files and resolves their URLs under the configured Pages base path.
const assets = import.meta.glob<string>(['../generated/playground/*.wasm', '../generated/playground/std*.json'], {
  eager: true, query: '?url', import: 'default',
});
export const library = assets['../generated/playground/std.json'];
export const compiler = library && assets['../generated/playground/jihoo.wasm'];

// The route, display title and in-memory filename can all differ.
type Example = Sample & { id: string; doc?: string };
const lists = import.meta.glob<Example[]>('../generated/playground/examples*.json', { eager: true, import: 'default' });
export const examples = compiler ? Object.values(lists)[0] ?? [] : [];
