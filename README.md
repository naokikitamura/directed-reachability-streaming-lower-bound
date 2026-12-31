# A Lean-verified lower bound for semi-streaming directed reachability

**TCS500 #285 · TCS-6556**

**Human contributor/contact:** Naoki Kitamura · **Version:** 1.0.0 · **License:** [Apache-2.0](LICENSE)

This repository contains an AI-led Lean 4 formal proof candidate for the negative answer to TCS500 problem #285, *Directed reachability with nearly linear memory and polylogarithmic passes*, with respect to the benchmark's official formal statement.

The result rules out a uniform randomized insertion-only streaming algorithm that, on every finite loopless directed graph and every fixed adversarial edge order, simultaneously uses $O(n\log^a(n+2))$ bits of working memory and $O(\log^b(n+2))$ forward passes for fixed constants $a,b$, and decides directed $s$–$t$ reachability with probability at least $2/3$, in the official streaming-machine model. The space and pass guarantees are worst-case. No restriction on intermediate computation time is added.

The question and formal statement can be found at [TCS500](https://vaclavrozhon.github.io/TCS500/#TCS-6556) and [Prove2Me](https://prove2.me/theorems/497f44ce-e0b0-5318-b231-1e1e68325eeb), respectively.

**Review status:** AI-led research; the human contributor has not completed detailed mathematical understanding or review. The recorded formal checks passed; external recognition and comprehensive novelty review are pending. See [AI disclosure](docs/AI_AND_REVIEW.md).

## Main theorem

[`Reach285/FinalProof.lean`](Reach285/FinalProof.lean) contains:

```lean
theorem solution : ¬ AtlasA.Stream.TCS6556 :=
  Reach285.not_TCS6556_of_v7Root Reach285.v7Root
```

The original positive proposition is defined in [`Definitions/Def_TCS500_A_Streams.lean`](Definitions/Def_TCS500_A_Streams.lean). The theorem has no additional hypotheses. Lean reports only the standard axioms:

```text
'solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The core finite communication result is [`Reach285.RecGraph.hardAt_root`](Reach285/FinalProof.lean). For every $k\ge12$, it constructs the hard distributions at vertex count $N=2^{393216k}$ used to exclude the possible streaming algorithm. The proof uses a recursive finite communication lower bound and a matching directed graph construction, followed by a simulation of the official machine. See [Proof overview](docs/PROOF_OVERVIEW.md) for the precise transcript bound, the mathematical argument and the principal Lean declarations.

## Verification status

The archived independent modular Lean build completed 2,140 jobs and 1,179 original theorem reports. On 31 December 2026 (JST), the byte-identical 821,328-byte direct submission was newly elaborated and its final theorem replayed in Nanoda 0.4.33. Nanoda checked 21,960 declarations with no errors, using only propext, Classical.choice and Quot.sound. The direct proof export also passed con-ron in verified mode (20,630 declarations reported as accepted, exit 0; commit 3f22699b8fd370f97fa9a784f7df7c5decf8e100). The original source and official definition snapshots were re-audited. A new modular replay is not claimed. The exact check commands, versions, hashes and raw logs accompany this release.

| Check | Result |
| --- | --- |
| Frozen proof and official definitions | 139 SHA-256 matches, four upstream definition bodies match |
| Modular Lean | Archived 2,140-job build, 1,179 axiom queries, expanded target checked |
| New direct Lean check | Passed |
| Nanoda | 21,960 direct exported declarations; no errors |
| Con-ron | Accepted in verified mode |
| Final axioms | `propext`, `Classical.choice`, `Quot.sound` |
| External recognition | Pending |

See [verification report](docs/INDEPENDENT_VERIFICATION.md), [Nanoda raw log](verification/logs/nanoda-direct/nanoda.log) and [reproduction commands](verification/REPRODUCE.md). The complete source and a compressed replayable direct proof export are included. The English public-review manuscript is in [paper](paper/).

## Reproduce the verification

Install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer. Use the repository root as the working directory. An initial setup requires access to the pinned toolchain, GitHub and Mathlib cache; allow at least 8 GB of disk space (more if the cache needs to be built).

First check the source and fixed reference hashes:

```sh
python3 tools/verify.py
sha256sum -c checks/proof10.sha256
```

On Windows, use `py -3` for Python and, if needed, a Unix shell for the SHA-256 command. The Python-only alternative is:

```sh
python3 tools/verify_proof_hashes.py
```

Set up dependencies and build:

```sh
python3 tools/prepare.py
```

For a Linux x86-64 machine without elan, the optional local toolchain mode is:

```sh
python3 tools/prepare.py --local-lean
export PATH="$PWD/.lake/toolchains/lean-4.33.1-linux/bin:$PATH"
```

The local toolchain archive is checked against its recorded SHA-256 before extraction. The setup checks the pinned Git dependency revisions and refuses to overwrite mismatched existing checkouts. Do not run `lake update` to change the fixed Mathlib revision.

For a prepared environment:

```sh
python3 tools/prepare.py --recheck > checks/reproduced.txt 2>&1
python3 tools/audit.py checks/reproduced.txt
lake env lean -DautoImplicit=false checks/ExactTarget.lean
```

The build checks the exact target proposition and its negation, all 1,179 recorded proof axiom queries, the streaming bridge, the communication lower bound and the final negative solution. `ExactTarget.lean` independently spells out the entire quantified positive statement and proves its negation using `solution`. On Linux, the recorded independent rebuild took about seven minutes on the available environment. Compilation generates ordinary linter, deprecated-import and evaluation-threshold warnings; none is a proof error or an admission.

Optional direct final check:

```sh
lake build Reach285
lake env lean -DautoImplicit=false checks/Final.lean
```

For the independent Nanoda and con-ron kernel replay, follow [the verification guide](verification/REPRODUCE.md). A separate compressed proof export is available in [verification/replay](verification/replay/README.md).

## Repository guide

| Path | Purpose |
| --- | --- |
| `Definitions/` | Four versioned official TCS500 model definition files |
| `Reach285/` | Complete streaming, probability, communication and graph proof |
| `Reach285.lean` | Library entry point |
| `Reach285/Reduction.lean` | Exact reduction from official streaming guarantees |
| `Reach285/FinalProof.lean` | Concrete hard family and final theorem |
| `checks/Final.lean` | Exact final theorem and axiom report |
| `checks/ExactTarget.lean` | Expanded official proposition check |
| `checks/independent.txt` | Clean-build transcript and axiom coverage check |
| `checks/proof10.sha256` | Frozen proof and configuration hashes |
| `docs/PROOF_OVERVIEW.md` | Mathematical proof outline |
| `docs/INDEPENDENT_VERIFICATION.md` | Scope and results of release verification |
| `verification/logs/` | Fresh direct Lean, Nanoda and con-ron raw logs and configuration |
| `verification/replay/` | Compressed proof export, hash and replay instructions |
| `submissions/` | Draft metadata and service submission materials |
| `reference/PROVENANCE.md` | Official target, source snapshot, and attribution |

## Scope, attribution, and citation

The recorded Lean checks and independent direct-proof replays establish the negation of the exact pinned formal statement, conditional on the trusted Lean environment. It does not assert the optimal space–pass trade-off for every graph size, the separate v7 path-uniqueness claim, stronger bounds from other drafts, or, by itself, a solution to TCS500 #250. The separate #250 companion candidate is outside the scope of this release. The source headers and [provenance note](reference/PROVENANCE.md) identify the original TCS500/Formalpedia model definitions; the relevant third-party license is preserved. Some internal source comments describe intermediate development states; the final theorem and verification log are authoritative for this checkpoint.

## Contributor, citation and license

**Naoki Kitamura.** *A Lean-Verified Lower Bound for Semi-Streaming Directed Reachability*. Version 1.0.0. Lean 4 formalization of TCS500 #285 (TCS-6556).

Citation metadata is provided in [CITATION.cff](CITATION.cff). The original contributions are distributed under [Apache-2.0](LICENSE); see [NOTICE](NOTICE) and [Licensing and attribution](LICENSE-NOTE.md) for the third-party notices. See [AI assistance and review](docs/AI_AND_REVIEW.md) for the role of AI and the limits of the verification. No DOI, journal or conference publication, or external solution acceptance is claimed.
