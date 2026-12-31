#!/usr/bin/env bash
# Usage: run_nanoda.sh NEW_OUTPUT_DIR modular | run_nanoda.sh NEW_OUTPUT_DIR direct COMPILED_DIRECT_DIR
set -euo pipefail
project=$(cd "$(dirname "$0")/.." && pwd)
mkdir -- "$1"
out=$(cd "$1" && pwd)
mode=${2:?mode modular or direct}
if [[ "$mode" = direct ]]; then
    direct=$(realpath -e "${3:?provide compiled output directory}")
fi
if test -x "$project/.lake/toolchains/lean-4.33.1-linux/bin/lean"; then
    export PATH="$project/.lake/toolchains/lean-4.33.1-linux/bin:$PATH"
fi
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
exporter=$(realpath -e "${LEAN4EXPORT:?absolute path to lean4export}")
checker=$(realpath -e "${NANODA:?absolute path to nanoda_bin}")
stage=inputs
trap 'rc=$?; printf "mode=%s\nstage=%s\nexit=%s\nelapsed_seconds=%s\n" "$mode" "$stage" "$rc" "$SECONDS" > "$out/status.txt"' EXIT
cd "$project"
{
  printf 'TCS500 #285 / %s\n' "$mode"
  date -u +%FT%TZ
  uname -sm; lean --version; lake --version
  sha256sum "$exporter" "$checker" | sed -E 's/  .*\//  /'
  python3 tools/verify.py
  python3 tools/verify_proof_hashes.py
  sha256sum -c --quiet checks/proof10.sha256
  sha256sum checks/proof10.sha256 checks/ExactTarget.lean reference/hashes.json reference/statement.txt
  case "$mode" in
    modular)
      module=Reach285.FinalProof
      sha256sum .lake/build/lib/lean/Reach285/FinalProof.olean
      ;;
    direct)
      module=Direct285
      grep -Fx 'stage=complete' "$direct/status.txt"
      grep -Fx 'exit=0' "$direct/status.txt"
      (cd "$direct" && sha256sum -c compiled.sha256)
      cmp -n 821328 submissions/prove2me/solution.lean "$direct/Direct285.lean"
      test "$(sha256sum submissions/prove2me/solution.lean|cut -c1-64)" = 9b54771b4b008d8d940d6fa211e34b5fbbb0101d80784210c7d63ecae41f90c4
      sha256sum submissions/prove2me/solution.lean
      ;;
    *) exit 2 ;;
  esac
} > "$out/inputs.txt"
stage=export
if [[ "$mode" = modular ]]; then
    lake env "$exporter" "$module" -- solution > "$out/solution.ndjson.partial" 2>"$out/export.stderr"
else
    lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; "$2" Direct285 -- solution' _ "$direct" "$exporter" > "$out/solution.ndjson.partial" 2>"$out/export.stderr"
fi
mv "$out/solution.ndjson.partial" "$out/solution.ndjson"
cd "$out"
sha256sum solution.ndjson | tee solution.sha256
stage=inspect
python3 "$project/verification/inspect_export.py" solution.ndjson | tee export-summary.json
cat > nanoda.json <<'JSON'
{
  "export_file_path": "solution.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "unsafe_permit_all_axioms": false,
  "nat_extension": true,
  "string_extension": true,
  "num_threads": 2,
  "stack_size_bytes": 67108864,
  "print_axioms": true,
  "pp_to_stdout": true,
  "pp_declars": ["solution"],
  "print_success_message": true
}
JSON
stage=check
"$checker" nanoda.json 2>&1 | tee nanoda.log
stage=validate_results
sha256sum --check solution.sha256
python3 - <<'PY'
import json, pathlib
n=json.load(open('export-summary.json'))['declarations']
expected=f'Checked {n} declarations with no errors'
assert expected in pathlib.Path('nanoda.log').read_text().splitlines(), 'Missing matching successful kernel verdict'
print(f'Validated explicit success and declaration count: {n}')
PY
sha256sum inputs.txt export.stderr solution.sha256 export-summary.json nanoda.json nanoda.log > evidence.sha256
stage=complete
