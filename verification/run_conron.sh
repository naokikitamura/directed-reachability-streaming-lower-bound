#!/usr/bin/env bash
# Recheck a Nanoda proof export with this separate Rust implementation.
set -euo pipefail
data=$(realpath -e "$1")
mkdir -- "$2"; out=$(realpath -e "$2")
checker=$(realpath -e "${CONRON:?absolute path to con-ron}")
stage=inputs
trap 'rc=$?; printf "stage=%s\nexit=%s\nelapsed_seconds=%s\n" "$stage" "$rc" "$SECONDS" > "$out/status.txt"' EXIT
(cd "$data" && sha256sum -c solution.sha256)
sha256sum "$checker" "$data/solution.ndjson" | sed -E 's/  .*\//  /' > "$out/inputs.txt"
stage=check
"$checker" --verified --jobs=3 "$data/solution.ndjson" 2>&1 | tee "$out/con-ron.log"
(cd "$data" && sha256sum -c solution.sha256)
stage=complete
