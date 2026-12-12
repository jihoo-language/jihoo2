---
title: Getting started
description: Run jihoo in your browser or install the Linux compiler and build your first program.
source: site/src/content/docs/start/getting-started.md
---

Try the [playground](../../#playground) to explore jihoo in your browser.
It runs a WebAssembly build of the compiler from the current source tree.
For a local project, start with a Linux release.

## Install

The [Linux archives](https://github.com/jihoo-language/jihoo2/releases) include
the standard library. The native compiler needs glibc 2.38 or later.

In builds from the current source, `jihoo` generates machine code and links
ordinary Linux programs without GCC or LLVM. Use `jihoo-llvm` for LLVM 23.

The older 0.5.0 archive uses different names. Its `jihoo-tinyasm` needs a
C linker driver, binutils and libc development files. Its `jihoo` uses LLVM.

On x86_64 Linux, run these commands in your shell. On ARM64 Linux, choose
[Linux aarch64](../../#install) and copy the commands for that architecture.

```sh
curl -fsSL https://github.com/jihoo-language/jihoo2/releases/download/v0.5.0/jihoo-v0.5.0-x86_64-linux.tar.gz | tar xz
export PATH="$PWD/jihoo-v0.5.0-x86_64-linux/bin:$PATH"
jihoo-tinyasm --version
```

The `export` applies to the current shell. Keep the extracted directory
intact so the compiler can find its standard library.

## Your first program

Save this as `hello.jh`. Execution starts at `main`. The `greet` function
borrows its argument and returns a new `String`.

```jihoo title="hello.jh"
fn greet(name: str) -> String {
    "Hello, " + name + "!"
}

fn main() {
    println(greet("jihoo2"))
}
```

The first command checks the program. The second compiles it and prints
`Hello, jihoo2!`.

```sh
jihoo-tinyasm check hello.jh
jihoo-tinyasm run hello.jh
```

Use `build` to keep an executable you can run again.

```sh
jihoo-tinyasm build hello.jh -o hello
./hello
```

### From source

The development compiler defaults to tinyasm and links ordinary Linux
programs directly. It also supports [WebAssembly](../../language/webassembly/)
and [static Linux builds](../../language/profiles/). Use
[graft](https://github.com/graft-os/graft) to build it from the pinned
toolchain and the seed compiler in `bootstrap/`.

```sh
git clone https://github.com/jihoo-language/jihoo2
cd jihoo2
graft build -o result
./result/bin/jihoo run examples/hello.jh
```

## Where next

- [Take the tour](../../language/tour/) for variables, functions and pattern matching.
- [Read about ownership](../../language/ownership/) and [borrowing](../../language/borrowing/).
- [Count words in a file](../../examples/words/) with maps and the standard library.
- [Explore the command line](../../reference/command-line/) for formatting, testing and editor integration.
