#!/bin/sh
set -eu

repo=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$repo"
export JIHOO_PATH="${JIHOO_PATH:-$repo/lib}"
compiler=${JIHOO_COMPILER:-out/jihoo}

"$compiler" test lib/gpu/spirv.jh
JIHOO_REQUIRE_GPU=1 "$compiler" run examples/quantum_gpu.jh
