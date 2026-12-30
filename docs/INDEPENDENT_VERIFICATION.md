# Independent pre-publication verification

**Date:** 2026-12-30 (JST). **Input:** the supplied completed v7 checkpoint 10 ZIP.

This check is independent of the original proof transcript: the ZIP was extracted into a new directory with no project-specific build outputs. The same verified Lean toolchain and pinned third-party dependency packages/caches were reused, rather than downloading different versions or trusting precompiled Reach285 modules. No changes were made to the existing proof modules or official definitions.

## Reproducibility gate

| Gate | Outcome |
| --- | --- |
| Archived ZIP source/configuration SHA-256 | 139 matches |
| Four official definition files | All original snapshot hashes and normalized bodies match |
| Dependency versions | Nine Git revisions checked; no tracked dependency changes |
| Clean build | 2,140 jobs, exit 0 |
| Original checks | Target, Seed, Bridge, Comm and Final all succeed |
| Named theorem-report coverage | 1,179 reports matched in order with the supplied check list |
| Final theorem type | `¬ AtlasA.Stream.TCS6556` |
| Expanded target | Explicit full proposition check succeeds |
| Final axiom dependencies | `propext`, `Classical.choice`, `Quot.sound` |
| Direct single-file disproof | 123 source modules concatenated, checked locally with the same pinned definitions; exit 0 |
| Prove2Me server acceptance | Not requested; no external upload |

### Independent run

The clean build plus original five checks took 6m42.552s in the available environment, including concurrent checking of the direct submission. Logs:
- [Independent build and complete report](../checks/independent.txt).
- [Fully expanded target](../checks/exact_target.txt).
- [Official definition comparison](../checks/reference_check.txt).
- [Original checkpoint build record](../checks/round10.txt) (historical record, not independent run).

There were 89 warnings: deprecated import, unused tactic arguments or binders, and evaluation-threshold notices. None was a compile error. The axiom report checker rejected any appearance of `sorryAx` or unapproved axiom dependencies and verified the final report a second time.

The extra `checks/ExactTarget.lean` was written separately from the original proof. It imports the frozen library and spells out the whole existential positive statement including the universal input conditions, read-only stream encoding, resource bounds, final output, termination and success probability. It proves the negation via `solution`, and its axiom report agrees with the original. The first attempt at this extra check lacked the same local decidability instance used by the official definition; adding the instance fixed elaboration. No proof source or official definition was edited.

The submission candidate was assembled with ordinary module dependency ordering, preserving all theorem source bodies within file-local sections, importing the official platform definitions and Mathlib directly. A copy with the final type and axiom commands appended type-checked in 2m42.714s. This tests the intended direct-disproof format locally; remote server quotas and behavior remain untested.

A supplementary whole-project `leanchecker` replay was attempted but stopped before completion after several minutes without a result. No separate replay result is claimed. The successful fresh source elaboration, final type and axiom checks, and direct payload check remain the reported verification evidence.

## Release integrity

The public release omits private draft manuscripts, design/iteration documents and prompts. All frozen proof files listed in `checks/proof10.sha256` are retained unchanged; the reduced `reference/fixed.sha256` contains only the still-distributed fixed documents. New English documentation and an explicit target check are separate from the original proof. Some historical source comments describe then-open subproblems; they are preserved to avoid modifying the verified proof files. Version 1.0.0 finalizes the author, citation, and licensing metadata and corresponding documentation without modifying the verified Lean sources, build configuration, tools, or verification transcripts.

## Interpreting the result

These tests validate the exact pinned formal target, under the standard trusted Lean/Mathlib environment, with no additional axiom assumptions. They do not certify that every informal assertion in an earlier draft was formalized; in particular, a separate positive-path uniqueness statement is outside the main proof. They also do not claim an independently refereed scientific novelty result or a live Prove2Me verdict. The release records Naoki Kitamura as the author and Apache-2.0 for the original contributions. See [AI assistance and review](AI_AND_REVIEW.md) and [Licensing and attribution](../LICENSE-NOTE.md). The live target status and mathematical novelty must be assessed separately from the recorded local checks.
