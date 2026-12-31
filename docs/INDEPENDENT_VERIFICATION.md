
# Independent verification of TCS500 #285
**Fresh verification date:** 31 December 2026 (JST). **Input:** frozen v7 Lean checkpoint 10. **Human contributor/contact:** Naoki Kitamura.

The archived independent modular Lean build completed 2,140 jobs and 1,179 original theorem reports. On 31 December 2026 (JST), the byte-identical 821,328-byte direct submission was newly elaborated and its final theorem replayed in Nanoda 0.4.33. Nanoda checked 21,960 declarations with no errors, using only propext, Classical.choice and Quot.sound. The direct proof export also passed con-ron in verified mode (20,630 declarations reported as accepted, exit 0; commit 3f22699b8fd370f97fa9a784f7df7c5decf8e100). The original source and official definition snapshots were re-audited. A new modular replay is not claimed. The exact check commands, versions, hashes and raw logs accompany this release.

| Check | Outcome |
| --- | --- |
| Frozen source/configuration | 139 SHA-256 matches against checkpoint 10 |
| Official definitions | Four fixed upstream sources match normalized local files; original positive stub checked as text only |
| Modular Lean build (archived) | 2,140 jobs, exit 0; 1,179 original reports; expanded target checked |
| Direct Lean elaboration (new) | Byte-identical proof file copied and checked, exit 0 |
| Nanoda direct export (new) | 21,960 transitive declarations, no errors |
| Con-ron direct export (new) | 20,630 declarations reported accepted in verified mode, exit 0 |
| Nanoda synthetic controls | Correct theorem accepted; forbidden axiom and ill-typed term rejected |
| Additional full modular replay (new) | Not claimed in this release |
| Prove2Me acceptance, peer review and TCS500 recognition | Not obtained |

The exact checked declaration is

```lean
theorem solution : ¬ AtlasA.Stream.TCS6556 :=
  Reach285.not_TCS6556_of_v7Root Reach285.v7Root
```

The source is identical to the completed checkpoint. A new extraction of the supplied original was checked against the frozen source/configuration manifest. The four pinned definition files and positive benchmark stub were retrieved anew from Formalpedia revision 919d330fa98a790175cff0dde487f3b2602b875f. Only the pre-existing import-path and provenance-comment normalization differs from those raw definition sources. The positive benchmark stub was inspected as text and never imported. The direct submission was regenerated from the 123 proof modules, proved byte-identical to the saved payload, and compiled in a temporary copy with two appended checks. The Lean source and official model were unmodified.

The pinned Lean 4.33.1 revision is 819816b2e0a3bf405af45ae5c7af2491d8f5bee6; Mathlib is 0df444a360eaa60ab8c11dca51a86af692955474. The direct file SHA-256 is 9b54771b4b008d8d940d6fa211e34b5fbbb0101d80784210c7d63ecae41f90c4. The exporter [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) was built with Lean 4.33.1 by setting its toolchain file. The Rust checker [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) 0.4.33 was built from that exact upstream revision. The target theorem and its full exported transitive dependency closure were replayed with hard errors for all axioms except the strict allowlist propext, Classical.choice, Quot.sound, and with Nat/String extensions enabled. The export inspection independently checks the target type, proof application and imported axiom inventory; it is not a replacement for proof-term replay. The direct proof export also passed con-ron in verified mode (20,630 declarations reported as accepted, exit 0; commit 3f22699b8fd370f97fa9a784f7df7c5decf8e100).

Direct export SHA-256 (uncompressed): `96195638d2efdbc601ae1b8b5b950f546690bc4dea43897dad1bb5a4e95034db`. The declaration count includes dependency declarations from Lean and Mathlib. It is not a count of new mathematical lemmas. Con-ron uses a different declaration-counting convention. The export driver was interrupted after the final theorem had been written (a shell script edited while running); we resumed with the original unmodified NDJSON, verified the complete target and replayed it. The interruption status and resumption note are included among the raw logs.

## Logs and reproduction

- [Archived clean modular build and axiom reports](../checks/independent.txt) and [archived expanded target](../checks/exact_target.txt).
- [Fresh official comparison](../verification/logs/upstream.log) and [static scan](../verification/logs/static.log).
- [Fresh direct elaboration log](../verification/logs/direct/lean.log), [status](../verification/logs/direct/status.txt).
- [Nanoda raw log](../verification/logs/nanoda-direct/nanoda.log), [status](../verification/logs/nanoda-direct/status.txt), [export inventory](../verification/logs/nanoda-direct/export-summary.json), [strict configuration](../verification/logs/nanoda-direct/nanoda.json).
- [Checker provenance](../verification/logs/tool_versions.txt), [synthetic controls](../verification/logs/controls-driver.log).
- [Con-ron direct raw log](../verification/logs/con-ron-direct/con-ron.log).
- [Reproduction instructions](../verification/REPRODUCE.md) including source rebuild and independent replay. [Compressed direct export](../verification/replay/README.md) permits checking the exact exported proof without Lean elaboration.

The earlier archived modular verification was not a separate new independent kernel replay. The new direct proof-term replays use separate kernel implementations, but rely on faithful export of the generated Lean environment, the chosen axioms and the checkers' correctness. These checks cannot independently verify the relation of the pinned model to every informal statement, mathematical prose, priority or novelty. The human contributor has not completed detailed proof understanding and scrutiny. External independent reproduction and mathematical review are invited.
