# Reproduce the independent checks

The target is TCS500 #285 / TCS-6556, `solution : ¬ AtlasA.Stream.TCS6556`. The commands in this directory operate locally. They do not transmit the proof or submit a result to any service.

## 1. Verify the source and build

On Linux x86-64 (including WSL), install Git, curl, GNU coreutils, Python 3.10+, tar, zstd and a native compiler; allow at least 10 GiB of disk for dependencies, caches, checker builds and proof exports. Rust/Cargo 1.101.0 was used for the Rust checkers. Run in the repository root. The following commands assume Bash. Use the same shell for the remaining steps.

```bash
set -euo pipefail
P="$PWD"
W=$(mktemp -d)
python3 tools/verify.py
python3 tools/verify_proof_hashes.py
python3 verification/scan_sources.py
sha256sum -c --quiet checks/proof10.sha256
python3 verification/fetch_official.py
python3 tools/prepare.py --local-lean > "$W/build.log" 2>&1
export PATH="$P/.lake/toolchains/lean-4.33.1-linux/bin:$PATH"
python3 tools/audit.py "$W/build.log"
lake env lean -DautoImplicit=false checks/ExactTarget.lean
lake env lean -DautoImplicit=false verification/additional_axioms.lean
```

The upstream comparison downloads four public pinned definition files and the positive benchmark stub for textual comparison only. That stub is never imported or compiled as proof. The archived source configuration and the compiled exact target are checked separately.

## 2. Build the checkers at the pinned revisions

```bash
bash verification/build_tools.sh "$W/tools"
export LEAN4EXPORT="$W/tools/lean4export/.lake/build/bin/lean4export"
export NANODA="$W/tools/nanoda_lib/target/release/nanoda_bin"
bash verification/build_conron.sh "$W/con-ron"
export CONRON="$W/con-ron/target/release/con-ron"
```

The exporter and checker source revisions are specified in the scripts. Only the exporter's toolchain file is set to this project's Lean 4.33.1 version. No changes to the Lean proof or Nanoda/con-ron implementation are needed. The export is a transport format, not a kernel verification.

## 3. Replay the exact theorem and the direct submission

```bash
bash verification/controls.sh "$W/controls"
bash verification/run_nanoda.sh "$W/modular" modular
bash verification/compile_direct.sh "$W/direct"
bash verification/run_nanoda.sh "$W/flattened" direct "$W/direct"
bash verification/run_conron.sh "$W/flattened" "$W/con-ron-result"
```

The three control cases are tiny synthetic inputs kept outside the project. The allowed theorem must pass; the forbidden axiom and deliberately ill-typed term must fail. These controls are diagnostics only. The main check exports the actual theorem plus transitive dependencies, inspects its exact type and proof application, and invokes Nanoda with a three-axiom allowlist and hard errors for any other axiom. The direct compile driver checks the original submission's hash and prefix before appending only the type and axiom queries to a temporary copy.

Require successful process exits and the explicit checker's verdict in each archived or regenerated run. The results file records both source and binary provenance. Hashes identify archived artifacts; generated exports and binaries need not be byte-identical on every host. Con-ron uses its verified checking mode, and the selected export's axiom inventory is checked separately. The proof's formal scope, independence limitations, and actual result status are in [INDEPENDENT_VERIFICATION.md](../docs/INDEPENDENT_VERIFICATION.md).

## 4. Replay provided data without a Lean rebuild

If a compressed exported proof accompanies this release, run the commands in its accompanying README. Use the pinned Rust checker and check the raw export digest after decompression. Regenerating from the source is recommended when checking the correspondence to the exact source and official specifications. The export alone does not establish the correctness of its generation or the relationship to the informal mathematical question.
