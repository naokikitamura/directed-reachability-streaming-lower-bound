# Offline validation of the direct disproof payload

The original proof was built separately in a clean project directory with pinned official definitions, Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The generated direct submission has no project-local imports and includes all 123 dependency-ordered proof modules of `Reach285.FinalProof`.

The local submission candidate is `solution.lean` (821,328 bytes; SHA-256 `9b54771b4b008d8d940d6fa211e34b5fbbb0101d80784210c7d63ecae41f90c4`). For verification, the exact original bytes were copied and the following checks were appended:

```lean
example : ¬ AtlasA.Stream.TCS6556 := solution
#print axioms solution
```

The actual invocation in the pinned project used `lake env lean -DautoImplicit=false solution_check.lean`. The verifier exited with code 0 and reported `[propext, Classical.choice, Quot.sound]` for `solution`. There were 89 compiler warnings and no errors or admitted proofs; elapsed wall time 2m42.714s. The complete log is `flat_check.txt`. The validation copy's prefix was compared byte-for-byte to the upload candidate.

To reproduce, place this directory alongside the modular project or pass the full paths to `make_solution.py`, regenerate the file and manifest, verify their hashes, append the above checks to a separate copy, then run Lean with the modular project's `lake env`. The only local imports in the resulting file are the existing official platform definitions; neither a target stub nor any local Reach285 module is imported.

The upload script was tested offline for payload integrity, dry-run behavior, and correct serialization of all four multipart fields. Live account authentication, submission limits, theorem status, and server-side acceptance have not been tested. A single-file check is not a fully published dependency graph; the official modular-upload procedure is the fallback if the submission service cannot handle the direct payload.

## Fresh verification (31 December 2026)

The archived independent modular Lean build completed 2,140 jobs and 1,179 original theorem reports. On 31 December 2026 (JST), the byte-identical 821,328-byte direct submission was newly elaborated and its final theorem replayed in Nanoda 0.4.33. Nanoda checked 21,960 declarations with no errors, using only propext, Classical.choice and Quot.sound. The direct proof export also passed con-ron in verified mode (20,630 declarations reported as accepted, exit 0; commit 3f22699b8fd370f97fa9a784f7df7c5decf8e100). The original source and official definition snapshots were re-audited. A new modular replay is not claimed. The exact check commands, versions, hashes and raw logs accompany this release.

Raw logs and configuration are in ../../verification/logs/nanoda-direct/. No service submission or remote acceptance was obtained.
