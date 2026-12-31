#!/usr/bin/env bash
# Compile the exact direct submission (plus a type and axiom query in a separate copy).
set -euo pipefail
project=$(cd "$(dirname "$0")/.." && pwd)
mkdir -- "$1"
out=$(cd "$1" && pwd)
if test -x "$project/.lake/toolchains/lean-4.33.1-linux/bin/lean"; then
  export PATH="$project/.lake/toolchains/lean-4.33.1-linux/bin:$PATH"
fi
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
stage=inputs
trap 'rc=$?; printf "stage=%s\nexit=%s\nelapsed_seconds=%s\n" "$stage" "$rc" "$SECONDS" > "$out/status.txt"' EXIT
cd "$project"
python3 tools/verify.py
sha256sum -c --quiet checks/proof10.sha256
src=submissions/prove2me/solution.lean
test "$(sha256sum "$src"|cut -c1-64)" = 9b54771b4b008d8d940d6fa211e34b5fbbb0101d80784210c7d63ecae41f90c4
cp "$src" "$out/Direct285.lean"
printf '\nexample : ¬ AtlasA.Stream.TCS6556 := solution\n#print axioms solution\n' >> "$out/Direct285.lean"
cmp -n "$(stat -c %s "$src")" "$src" "$out/Direct285.lean"
stage=elaborate
lake env lean -DautoImplicit=false --root="$out" -o "$out/Direct285.olean" "$out/Direct285.lean" > "$out/lean.log" 2>&1
grep -Fx "'solution' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/lean.log"
(cd "$out"; sha256sum Direct285.lean Direct285.olean lean.log > compiled.sha256)
stage=complete
