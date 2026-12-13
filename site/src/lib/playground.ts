import { ConsoleStdout, Directory, File, OpenFile, PreopenDirectory, WASI, wasi } from '@bjorn3/browser_wasi_shim';

const encoder = new TextEncoder();

// The shim reports no inheritable rights by default. Jihoo checks them before
// opening any paths, including the source and the compiler's output file.
class Workspace extends PreopenDirectory {
  override fd_fdstat_get() {
    const stat = super.fd_fdstat_get();
    if (stat.fdstat) stat.fdstat.fs_rights_inherited = BigInt(wasi.RIGHTS_FD_READ | wasi.RIGHTS_FD_WRITE);
    return stat;
  }
}

export type Toolchain = { compiler: WebAssembly.Module; library: Record<string, string> };

export function run({ compiler, library }: Toolchain, file: string, source: string) {
  const proof = file.endsWith('.jhp');
  const files = new Map<string, File | Directory>([[file, new File(encoder.encode(source))]]);
  if (!proof) {
    files.set('std', new Directory(
      Object.entries(library).map(([name, text]) => [name, new File(encoder.encode(text), { readonly: true })]),
    ));
  }
  const workspace = new Workspace('.', files);

  const decoder = new TextDecoder();
  let output = '';
  let size = 0;
  const stream = new ConsoleStdout((bytes) => {
    size += bytes.length;
    if (size > 64 * 1024) throw new Error('Output exceeded 64 KiB.');
    output += decoder.decode(bytes, { stream: true });
  });

  function start(module: WebAssembly.Module, args: string[], compiling = false) {
    const host = new WASI(args, compiling ? ['JIHOO_PATH=.'] : [], [
      new OpenFile(new File([])), stream, stream, ...(compiling ? [workspace] : []),
    ], { debug: false });
    const instance = new WebAssembly.Instance(module, { wasi_snapshot_preview1: host.wasiImport });
    return host.start(instance as WebAssembly.Instance & Parameters<WASI['start']>[0]);
  }

  // The proof checker returns diagnostics or computed values directly.
  if (proof) {
    const status = start(compiler, ['jihoo', 'prove', file], true);
    return { status, output: output + decoder.decode(), phase: 'prove' };
  }

  // Only the compiler sees the in-memory directory. The user's command gets
  // fresh memory, empty stdin and no preopened directories or environment.
  const status = start(compiler, ['jihoo', 'build', file, '-o', 'program.wasm'], true);
  if (status !== 0) return { status, output: output + decoder.decode(), phase: 'compile' };
  const program = workspace.dir.contents.get('program.wasm');
  if (!(program instanceof File)) throw new Error('The compiler produced no WebAssembly module.');
  const exit = start(new WebAssembly.Module(program.data.slice()), ['program.wasm']);
  return { status: exit, output: output + decoder.decode(), phase: 'run' };
}
