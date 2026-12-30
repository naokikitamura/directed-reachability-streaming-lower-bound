# Proof overview

## Statement

TCS500 problem #285 (TCS-6556) asks whether a single uniform randomized streaming machine can decide directed s–t reachability on every finite directed simple graph, with near-linear working memory and polylogarithmically many forward passes through the same adversarially ordered edge stream. The error probability must be at most one third for every fixed input and edge order; the resource bounds hold on every execution.

The negative answer is formalized as `¬ AtlasA.Stream.TCS6556`, with the official machine, input encoding, reachability predicate, stopping/output and probability definitions. No new computational restrictions are introduced. In particular this is a decision problem, not the problem of outputting an entire path.

## Finite communication lower bound

Let `HardAt N k` have its meaning in `Reach285/Reduction.lean`: there are two finite legal distributions of N-vertex inputs, with the same distinct marked vertices s and t, that are respectively no- and yes-instances of reachability. Their arc streams are formed from the concatenation of separately held Alice and Bob lists. The laws of the transcripts of any allowed deterministic alternating protocol with at most $2^k$ messages (including its initial message) and trace width at most $N\,2^{8192k}$ have total variation distance at most $1/6$.

The concrete construction proves, for every natural number $k\ge12$,

$$
N=2^{393216k},\qquad \operatorname{HardAt}(N,k).
$$

This is `Reach285.RecGraph.hardAt_root`. It constructs genuine finite samples of the official graph type, not a prior assumed communication lower bound. Key steps:

1. **Base experiment.** A finite marked-input experiment gives a base information bound. Conditional information, Hellinger distance, likelihood-ratio reweighting, a pair of distribution switches, and the resulting base error estimate are formalized in the Base, Reweight, Matching, Entropy, KL and related modules. The bound used in the recursive hardness argument is `Base.lemma2_Hu_leaf`.
2. **Recursion on communication.** The selection and OR operations are analyzed using finite conditional distributions, budget transfers, and error corrections. The main intermediate statements are `SelectFamily.lemma3` and `OrFamily.lemma4`. These are applied in an actual well-founded scheduled tree, rather than an assumed existence of a recursion tree.
3. **Graph realization.** The base and recursive quotient graph constructions are analyzed for local arc-generation, ownership, reachability, and vertex budget. The yes/no distributions both come from the same input tree construction. `graphSamples` restricts to the positive support; `graphSamples_expectation` shows that restricting to this support preserves the relevant expectations.
4. **Parameters and recursion.** The arithmetic and graph budget are verified for the concrete root, with tree depth at most $4k$. `root_Hu_small` establishes the root communication estimate with error at most $1/6$ for $k\ge12$.
5. **Exact communication class.** `AltEmbed.alternating_bound` embeds a deterministic alternating transcript into the finite communication framework, bounds prefix information by the original trace width, and recovers the transcript. `graph_traceLaw` identifies its distribution with the induced official graph transcript. `root_hardPair` and `hardAt_root` conclude the above bound.

## From streaming to communication

A streaming machine with the claimed resource and success guarantees is simulated by an alternating two-party protocol. Each party reads its portion of the arc-list encoding locally; bounded machine state is sent between the parties. The work tape bounds and the read-only parameter/input heads are explicitly encoded. The simulation accounts for the number of passes and for every relevant component of the transmitted state.

A common finite random-table cutoff is chosen for the two distributions; averaging gives one fixed table for which the transcript laws differ in total variation by strictly more than $1/6$. This does not require fixing a single random tape that succeeds on all inputs. See `Samples.guarantees`, `samples_gap`, `fixed_gap`, and `hardPair_excludes` in the simulation and reduction modules.

For fixed machine and fixed constants $C,a,b$, set $N=2^{393216k}$. The streaming space and pass budgets, together with encoding overhead, fit the above communication constraints for all sufficiently large $k$ (`public_budget`, `recordWidth_bound`). The upper bound $1/6$ and the strict lower bound on transcript TV are contradictory. Lean formalizes this implication as `official_excludes_hard`; `v7Root` supplies the required arbitrarily large $k$. The final theorem `solution` combines the two.

## Scope and limitations

The theorem resolves the precise fixed formal target and rules out simultaneous polylogarithmic passes and near-linear bits of memory. The concrete hard instances are constructed on a subsequence of vertex counts. We do not claim this release establishes an optimal trade-off for every vertex count, the stronger bounds in other drafts, the separate uniqueness-of-positive-path assertion of v7, or a resolution of TCS500 #250. The earlier Japanese draft is not part of this release.

Lean verifies the proposition represented by the official definitions. Its verification is not a substitute for checking the correspondence between those definitions and a differently specified streaming model, for validating novelty against the literature, or for conventional peer review.
