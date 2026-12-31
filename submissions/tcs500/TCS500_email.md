Subject: [TCS-6556 / #285] AI-led Lean formal disproof candidate for semi-streaming directed reachability

Dear TCS500 maintainers,

I would like to report an AI-led formal disproof candidate for TCS-6556 (#285), directed reachability with nearly linear memory and polylogarithmic passes. The exact pinned official statement is used unchanged:

```lean
theorem solution : ¬ AtlasA.Stream.TCS6556 :=
  Reach285.not_TCS6556_of_v7Root Reach285.v7Root
```

### Mathematical content and potential significance
The candidate rules out a single uniform randomized algorithm simultaneously meeting the two resource bounds and bounded-error guarantee on every legal fixed edge stream, rather than just a fixed-pass or path-output problem. It constructs legal finite hard pairs on N = 2^(393216k) vertices, k >= 12: at most 2^k alternating messages and transcript width at most N*2^(8192k) imply transcript total variation at most 1/6. The official streaming-machine simulation yields a strict opposite inequality for all sufficiently large k. If the formalization matches the intended model and survives independent scrutiny, it would exclude the proposed polylogarithmic-pass semi-streaming algorithm. A focused literature check has been performed, but a comprehensive priority assessment is pending.

### Artifact and evidence
- Repository: https://github.com/naokikitamura/directed-reachability-streaming-lower-bound
- Release and Lean files: [insert actual public v1.0.0 release URL]
- Hexagon paper: [insert actual published URL, or explicitly pending]
- Target: https://prove2.me/theorems/497f44ce-e0b0-5318-b231-1e1e68325eeb
- Prove2Me disproof: [insert actual submission verdict/link; if not accepted, say so]

The archived independent modular Lean build completed 2,140 jobs and 1,179 original theorem reports. On 31 December 2026 (JST), the byte-identical 821,328-byte direct submission was newly elaborated and its final theorem replayed in Nanoda 0.4.33. Nanoda checked 21,960 declarations with no errors, using only propext, Classical.choice and Quot.sound. The direct proof export also passed con-ron in verified mode (20,630 declarations reported as accepted, exit 0; commit 3f22699b8fd370f97fa9a784f7df7c5decf8e100). The original source and official definition snapshots were re-audited. A new modular replay is not claimed. The exact check commands, versions, hashes and raw logs accompany this release. The release includes exact commands and raw logs.

### Provenance and request
The result, mathematical development, manuscript and Lean implementation were produced through an AI-led workflow, using GPT-6.3 Astra (ChatGPT, user-reported) under my direction. I set the questions, directed the work, managed progress and prepared public dissemination. My detailed understanding and mathematical scrutiny of the proof are not complete. Exact per-stage model/run assignments are not documented. Lean and the recorded independent checker implementations performed the actual checking. Please treat this report as a solution candidate, not an assertion that TCS500 has recognized the problem as solved.

I would be grateful for independent verification of the formal artifact, the exact benchmark/model correspondence, the mathematical finite communication argument and the novelty relative to prior work. Please advise on any further submission or verification requirements.

Thank you,
Naoki Kitamura

Recipient: use only a verified official contact; otherwise file the GitHub issue instead. Do not send automatically.
