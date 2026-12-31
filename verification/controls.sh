#!/usr/bin/env bash
# Synthetic controls in a new directory; never imported by the proof.
set -euo pipefail
project=$(cd "$(dirname "$0")/.." && pwd)
if test -x "$project/.lake/toolchains/lean-4.33.1-linux/bin/lean"; then
    export PATH="$project/.lake/toolchains/lean-4.33.1-linux/bin:$PATH"
fi
exporter=$(realpath -e "${LEAN4EXPORT:?set LEAN4EXPORT}")
checker=$(realpath -e "${NANODA:?set NANODA}")
mkdir -- "$1"; cd "$1"
cp "$project/lean-toolchain" .
export LEAN_PATH="$PWD" LEAN_NUM_THREADS=2
cat > Control.lean <<'LEAN'
axiom disallowedControl : False
theorem badControl : False := disallowedControl
theorem allowedControl (P : Prop) : P = (P ∧ True) :=
  propext ⟨(fun h => ⟨h, True.intro⟩), (fun h => h.left)⟩
LEAN
lean -o Control.olean Control.lean
for n in allowedControl badControl; do "$exporter" Control -- "$n" > "$n.ndjson"; done
python3 - <<'PY'
import json
from pathlib import Path as P
rows=P('allowedControl.ndjson').read_text().splitlines()
last=json.loads(rows[-1])
last['thm']['value']=last['thm']['type']
rows[-1]=json.dumps(last,separators=(',',':'))
P('illTyped.ndjson').write_text('\n'.join(rows)+'\n')
for name in ['allowedControl','badControl','illTyped']:
    cfg=dict(export_file_path=name+'.ndjson',permitted_axioms=['propext','Classical.choice','Quot.sound'],
       unpermitted_axiom_hard_error=True,unsafe_permit_all_axioms=False,nat_extension=True,string_extension=True,
       num_threads=2,stack_size_bytes=67108864,print_axioms=True,pp_to_stdout=True,
       pp_declars=['badControl' if name=='badControl' else 'allowedControl'],print_success_message=True)
    P(name+'.json').write_text(json.dumps(cfg,indent=2)+'\n')
PY
for n in allowedControl badControl illTyped; do
    rc=0; "$checker" "$n.json" > "$n.log" 2>&1 || rc=$?
    printf '%s exit=%s\n' "$n" "$rc" | tee -a summary.txt
    cat "$n.log"
    case "$n" in
        allowedControl) test "$rc" -eq 0; grep -Fq 'Checked 15 declarations with no errors' "$n.log" ;;
        badControl) test "$rc" -ne 0; grep -Fq 'unpermitted axiom "disallowedControl"' "$n.log" ;;
        illTyped) test "$rc" -ne 0; grep -Fq 'assertion failed' "$n.log" ;;
    esac
done
echo PASS > status.txt
