import Reach285

open Reach285

-- The first open goal of checkpoint 01, including probabilities equal to zero.
example {Y : Type} [Fintype Y] (p q : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hp1 : ∑ y, p y = 1) (hq1 : ∑ y, q y = 1) :
    (OutputGap.tv p q)^2 ≤ 2 * (1 - ∑ y, Real.sqrt (p y * q y)) :=
  tv_sq_le_two_hellingerSq p q hp hq hp1 hq1

-- Both answers use the official definition of reachability on 4G+2 vertices.
open FiveLayers in
example {G : Nat} (h : Reweight.Site G) (z : Bool) (w : Reweight.Coord G → Bool) :
    AtlasA.reachable (graph (left h z w) (right h w))
      (label G .src) (label G .dst) ↔ z = true :=
  reachable_iff h z w

#check FiveLayers.samples
#print axioms FiveLayers.samples
#check FiveLayers.joint_compare
#check Matching.average_switch_gap
#check ForceBits.forced_matrix_average
#check base_bound_of_refinements
#check Correction.grid_mass
#check Correction.correction_fits
#check Reweight.revealed_overwrite

-- Checkpoint 03: concrete refinement and raw-information budgets.
open Reweight Matching in
example {G : Nat} (f : (Coord G → Bool) → ℝ) :
    (∑ w, fair _ w * f w) =
    ∑ m, prior G m * (∑ x, prior G x *
      (∑ b, matrixPrior G b * f (assemble m x b))) :=
  fair_split f

#check Base.Proc.fullMarksBudget_eq
#check Base.Proc.budget_transcript_le_full
#check Base.Proc.prefix_budget
#check Base.Proc.matrix_budget
#check Base.Proc.switch_budget_bound
#check Base.Proc.read_budget_bound
#check Base.Proc.forced_original
#check Base.Proc.pinned_switch
#check Base.Proc.pinned_swap
#check Base.Proc.atSite_read
#check Base.Proc.transfer_local_bound

-- Checkpoint 04: Lemma 2 for the actual graph sample law.
#check Base.Proc.switchExpectation_average
#check Base.Proc.readExpectation_average
#check Base.Proc.forcedJoint_eq
#check Base.Proc.lemma2
#check Base.Proc.lemma2_conditional
#check Base.inputJoint_eq
#check Base.Proc.ofDialogue
#check Base.Proc.lemma2_samples_standard
#check Base.lemma2_H1

-- Checkpoint 05: equation (5), correction accounting, and the common Hu.
#check jointCondInfo_kernel
#check JointInfo.jointCondInfo_chain_last
#check JointInfo.jointCondInfo_chain_third
#check accepted_information_bound
#check correction_information_budget
#check Rounds.prefix_rect
#check Rounds.before_budget
#check Rounds.ofDialogues
#check InputFamily.budget_eq_joint
#check Hu
#check Hu_of_Hlast
#check Base.family_raw_eq
#check Base.lemma2_Hlast
#check Base.lemma2_Hu_leaf

-- Checkpoint 06: independent coordinate sampling, OR composition,
-- selector/checker parent input, and conditional parts of Lemma 3.
#check ChildProduct.coordinate_info_average
#check ChildSampling.contextEquiv
#check ChildSampling.embedKernels
#check ChildSampling.run_inserted
#check Rounds.seedMap_trace
#check OrFamily.family
#check OrFamily.tv_relabel
#check OrFamily.child_budget_le
#check OrFamily.lemma4
#check SelectFamily.family
#check SelectFamily.raw_zero_candidate
#check SelectFamily.selector_budget
#check SelectFamily.early_budget
#check SelectBudget.late_chosen_group_budget
#check CorrectionLaw.corrected_law
#check CorrectionLaw.early_marginal
#check CorrectionLaw.accepted_domination
#check CorrectionLaw.rejected_padding
#check SelectError.lemma3_error

-- Checkpoint 07: Lemma 3, complete communication composition.
#check StateEmbedding.run_inserted
#check SelectorSwitch.budget
#check SelectorSwitch.equation4
#check ChangeProtocol.width
#check ChangeProtocol.trace_early
#check ChangeProtocol.trace_late
#check ChangeSampling.kernels
#check ChangeSampling.view_expect
#check ChangeLaw.actual_expect
#check ChangeLaw.accepted_domination
#check ChangeLaw.rejected_padding
#check ChangeLaw.recordMass_law
#check ChangeLaw.accept_mass
#check ChangeLaw.old_marginal
#check ChangeLaw.actual_push
#check ChangeLaw.decoded_push
#check ChangeLaw.early_push
#check CheckerEmbedding.corrected
#check CheckerEmbedding.correctedRounds
#check CheckerEmbedding.context_mass
#check CheckerEmbedding.budget_average
#check CheckerEmbedding.budget_le_all
#check CheckerEmbedding.budget_le_group
#check CheckerBudget.early_budget
#check CheckerLate.late_joint_bound
#check CheckerLate.late_budget
#check CheckerError.mean_gap
#check CheckerError.mean_sim_tv
#check CheckerError.conclusion
#check SelectFamily.lemma3_dyadic
#check SelectFamily.lemma3_mesh
#check SelectFamily.mesh_le
#check SelectFamily.lemma3

-- Checkpoint 08: padded base, actual quotient, geometry and exact input support.
#check BasePadded.reachable_iff
#check BasePadded.sample_raw_views
#check Geo.count_bound
#check Geo.makeFibres
#check Geo.lemma5
#check Geo.adjacent_decode
#check Geo.Ends.equation9
#check Geo.Ends.virtual_step
#check Geo.Ends.same_candidate
#check RecGraph.logical_decode
#check RecGraph.private_witness_unique
#check RecGraph.ownership
#check RecGraph.local_order
#check RecGraph.physical_card
#check RecGraph.weight_budget
#check RecGraph.lemma8_root
#check RecGraph.lemma6
#check RecGraph.lemma6_any_bridges
#check RecGraph.walk_to_trace
#check RecGraph.root_zero_trace
#check RecGraph.lemma7_forward
#check RecGraph.lemma7_mixed
#check RecGraph.lemma7
#check RecGraph.input_support
#check RecGraph.input_graph_correct
#check RecGraph.graphSamples
#check RecGraph.graphSamples_expectation
#check RecGraph.d0
#check RecGraph.F0
#print axioms RecGraph.graphSamples

-- p.16–17: actual recursion and numerical induction.
#check Reach285.Schedule.lemma9_shrink
#check Reach285.Schedule.lemma9_stop
#check RecGraph.candidates_bound
#check RecGraph.rootPlan
#check RecGraph.rootTree
#check RecGraph.root_tree_height
#check RecGraph.root_fits
#check RecGraph.root_vertex_bound
#check RecGraph.root_source_ne_sink
#check RecGraph.rootSamples
#check RecGraph.GoodNode.left_exact
#check RecGraph.GoodNode.right_exact
#check RecGraph.growth_bound
#check RecGraph.prefix_left
#check RecGraph.prefix_right
#check RecGraph.root_all_prefixes
#check RecGraph.leaf_error_bound
#check RecGraph.family_fork_Hu
#check RecGraph.Plan.hu
#check RecGraph.root_Hu
#check RecGraph.root_Hu_small
#print axioms RecGraph.rootPlan
#print axioms RecGraph.rootSamples
#print axioms RecGraph.root_Hu_small

-- Checkpoint 10: embedding the official alternating communication model.
#check AltEmbed.rounds_trace
#check AltEmbed.decode_trace
#check AltEmbed.budget_prefix
#check AltEmbed.budget_zero
#check AltEmbed.decode_obs
#check AltEmbed.alternating_bound
#check RecGraph.graph_traceLaw
#check RecGraph.graph_hardPair
#check RecGraph.root_hardPair
#check RecGraph.hardAt_root
#check Reach285.v7Root
#print axioms solution
