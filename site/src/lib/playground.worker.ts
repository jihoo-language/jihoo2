import { run, type Toolchain } from './playground';

let tools: Toolchain | undefined;

async function fetchAsset(url: string) {
  const response = await fetch(url);
  if (!response.ok) throw new Error('The compiler download failed. Check your connection and try again.');
  return response;
}

self.onmessage = async ({ data }) => {
  try {
    if (!tools) {
      const [compiler, library] = await Promise.all([
        fetchAsset(data.compiler).then((r) => r.arrayBuffer()).then((bytes) => WebAssembly.compile(bytes)),
        fetchAsset(data.library).then((r) => r.json()),
      ]);
      tools = { compiler, library };
    }
    self.postMessage({ phase: 'working' });
    self.postMessage(run(tools, data.file, data.source));
  } catch (error) {
    self.postMessage({ phase: 'error', output: error instanceof Error ? error.message : String(error) });
  }
};
