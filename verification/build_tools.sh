#!/usr/bin/env bash
# Build the exact upstream checker revisions. Requires Lean 4.33.1, Git, Cargo and a C toolchain.
set -euo pipefail
project=$(cd "$(dirname "$0")/.." && pwd)
work=${1:?provide a new checker work directory}
mkdir -- "$work"
work=$(cd "$work" && pwd)
if test -x "$project/.lake/toolchains/lean-4.33.1-linux/bin/lean"; then
    export PATH="$project/.lake/toolchains/lean-4.33.1-linux/bin:$PATH"
fi
if [[ -n "${SSL_CERT_FILE:-}" && -r "$SSL_CERT_FILE" ]]; then
    export GIT_SSL_CAINFO="$SSL_CERT_FILE" CARGO_HTTP_CAINFO="$SSL_CERT_FILE"
fi
lean --version | grep -F 'version 4.33.1,'
rustc --version
cargo --version
checkout() {
    git init -q "$work/$3"
    git -C "$work/$3" remote add origin "$1"
    git -C "$work/$3" -c http.version=HTTP/1.1 fetch --depth=1 origin "$2"
    git -C "$work/$3" checkout --detach FETCH_HEAD
    test "$(git -C "$work/$3" rev-parse HEAD)" = "$2"
    git -C "$work/$3" diff --exit-code HEAD --
}
checkout https://github.com/leanprover/lean4export.git 15f6055e299ad5b89345e533cc2192f4cc00f659 lean4export
checkout https://github.com/ammkrn/nanoda_lib.git 7aa17cf6d5aca6a298db935f5a317076db2d1e25 nanoda_lib
cp "$project/lean-toolchain" "$work/lean4export/lean-toolchain"
(cd "$work/lean4export" && lake build lean4export)
(cd "$work/nanoda_lib" && cargo build --locked --release --bin nanoda_bin -j 3)
sha256sum "$work/lean4export/.lake/build/bin/lean4export" "$work/nanoda_lib/target/release/nanoda_bin"
