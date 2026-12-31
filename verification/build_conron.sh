#!/usr/bin/env bash
set -euo pipefail
out=${1:?provide new checker work directory}
if [[ -n "${SSL_CERT_FILE:-}" && -r "$SSL_CERT_FILE" ]]; then
    export GIT_SSL_CAINFO="$SSL_CERT_FILE" CARGO_HTTP_CAINFO="$SSL_CERT_FILE"
fi
mkdir -- "$out"; cd "$out"
git init -q
git remote add origin https://github.com/leanprover/con-ron.git
git -c http.version=HTTP/1.1 fetch --depth=1 origin 3f22699b8fd370f97fa9a784f7df7c5decf8e100
git checkout --detach FETCH_HEAD
test "$(git rev-parse HEAD)" = 3f22699b8fd370f97fa9a784f7df7c5decf8e100
git diff --exit-code HEAD --
cargo build --locked --release -j 2
sha256sum target/release/con-ron
