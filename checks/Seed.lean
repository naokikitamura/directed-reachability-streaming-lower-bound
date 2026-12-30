import Reach285

-- StreamFacts
#print axioms Reach285.edgeBits_append
#print axioms Reach285.symbol_first
#print axioms Reach285.symbol_second
#print axioms Reach285.step_done
#print axioms Reach285.done_stable
#print axioms Reach285.allBits_length
#print axioms Reach285.exists_successAt

-- Tape
#print axioms Reach285.start_tape
#print axioms Reach285.step_tape
#print axioms Reach285.atTime_tape
#print axioms Reach285.span_le_used
#print axioms Reach285.resource_blank

-- Window
#print axioms Reach285.unwindow_window
#print axioms Reach285.cells_eq_of_window_eq
#print axioms Reach285.atTime_blank
#print axioms Reach285.atTime_cells_eq

-- Bounds
#print axioms Reach285.step_positions
#print axioms Reach285.atTime_positions
#print axioms Reach285.passBudget_pos
#print axioms Reach285.out_length_le_used
#print axioms Reach285.tape_bounds
#print axioms Reach285.atTime_bounded

-- Packet
#print axioms Reach285.outputSlots_inj
#print axioms Reach285.indexOfPos_inj
#print axioms Reach285.packState_inj
#print axioms Reach285.Fits.pair
#print axioms Reach285.Fits.array
#print axioms Reach285.Fits.fin
#print axioms Reach285.Fits.bits
#print axioms Reach285.packet_fits

-- InputSize
#print axioms Reach285.logSize_two_pow
#print axioms Reach285.codeNat_length
#print axioms Reach285.codeNat_length_le
#print axioms Reach285.args_length
#print axioms Reach285.args_length_le
#print axioms Reach285.arcList_length_le
#print axioms Reach285.edgeBits_length_le
#print axioms Reach285.edgeBits_perm_length_le
#print axioms Reach285.split_length_le
#print axioms Reach285.args_width_le
#print axioms Reach285.stream_width_le
#print axioms Reach285.args_width
#print axioms Reach285.edgeBits_width
#print axioms Reach285.split_width

-- ArcSplit
#print axioms Reach285.mem_arcRow
#print axioms Reach285.mem_arcList
#print axioms Reach285.nodup_arcRow
#print axioms Reach285.nodup_arcList
#print axioms Reach285.arcList_split_iff
#print axioms Reach285.arcList_split
#print axioms Reach285.arcList_split_finset

-- Wire
#print axioms Reach285.sendState_inj
#print axioms Reach285.receive_send
#print axioms Reach285.receive_atTime
#print axioms Reach285.stateWidth_bound

-- LocalStep
#print axioms Reach285.step_first
#print axioms Reach285.step_second
#print axioms Reach285.step_cursor_cases
#print axioms Reach285.phase_start
#print axioms Reach285.phase_step
#print axioms Reach285.phase_lt
#print axioms Reach285.phase_mod_two
#print axioms Reach285.switches_eq_phase
#print axioms Reach285.switches_bound
#print axioms Reach285.finalOutput_onBob

-- Block
#print axioms Reach285.localStep_eq
#print axioms Reach285.runBlock_done
#print axioms Reach285.runBlock_atTime
#print axioms Reach285.phase_after_block
#print axioms Reach285.runBlock_progress

-- Protocol
#print axioms Reach285.turn_phase
#print axioms Reach285.message_local
#print axioms Reach285.record_fits
#print axioms Reach285.recordWidth_bound
#print axioms Reach285.message_step
#print axioms Reach285.answer_of_message

-- Coins
#print axioms Reach285.mem_allBits
#print axioms Reach285.nodup_allBits
#print axioms Reach285.countP_allBits_snoc
#print axioms Reach285.atTime_prefix
#print axioms Reach285.atTime_append_done
#print axioms Reach285.count_goodCoins_succ
#print axioms Reach285.successAt_le_one
#print axioms Reach285.successAt_mono
#print axioms Reach285.exists_common_successAt

-- Adaptive
#print axioms Reach285.Adaptive.read_length
#print axioms Reach285.Adaptive.toggle_twice
#print axioms Reach285.Adaptive.read_toggle
#print axioms Reach285.Adaptive.mem_fiber
#print axioms Reach285.Adaptive.mem_fiber_snoc
#print axioms Reach285.Adaptive.toggle_mem
#print axioms Reach285.Adaptive.fiber_equipotent
#print axioms Reach285.Adaptive.fiber_double
#print axioms Reach285.Adaptive.fiber_card
#print axioms Reach285.Adaptive.count_event
#print axioms Reach285.Adaptive.successAt_eq

-- Clock
#print axioms Reach285.clock_le
#print axioms Reach285.clock_prefix
#print axioms Reach285.clock_on_block
#print axioms Reach285.clock_reset
#print axioms Reach285.phase_clock_lt
#print axioms Reach285.lookup_apply
#print axioms Reach285.Adaptive.getD_read
#print axioms Reach285.pick_read
#print axioms Reach285.pick_fresh
#print axioms Reach285.readCoins_eq

-- Simulation
#print axioms Reach285.active_before
#print axioms Reach285.row_matches
#print axioms Reach285.message_tracks
#print axioms Reach285.last_message

-- OutputGap
#print axioms Reach285.OutputGap.law_nonneg
#print axioms Reach285.OutputGap.law_event
#print axioms Reach285.OutputGap.sum_law
#print axioms Reach285.OutputGap.answer_mass_gt
#print axioms Reach285.OutputGap.correct_sum_le
#print axioms Reach285.OutputGap.tv_gt_sixth

-- Success
#print axioms Reach285.goodCoins_answer
#print axioms Reach285.successAt_le_winRate
#print axioms Reach285.common_winRate

-- FixedCoins
#print axioms Reach285.OutputGap.law_mul_card
#print axioms Reach285.OutputGap.tv_mul_card_le_sum
#print axioms Reach285.OutputGap.tv_fix

-- Alternating
#print axioms Reach285.trace_fits
#print axioms Reach285.Alternating.word_congr
#print axioms Reach285.Alternating.rectangle
#print axioms Reach285.fixedProtocol_word
#print axioms Reach285.fixedProtocol_trace

-- Samples
#print axioms Reach285.official_implies_solves
#print axioms Reach285.Samples.guarantees
#print axioms Reach285.samples_gap

-- Budget
#print axioms Reach285.square_le_two_pow
#print axioms Reach285.monomial_le_two_pow
#print axioms Reach285.PolyBound.const
#print axioms Reach285.PolyBound.linear
#print axioms Reach285.PolyBound.add
#print axioms Reach285.PolyBound.mul
#print axioms Reach285.PolyBound.pow
#print axioms Reach285.PolyBound.eventually_le_two_pow
#print axioms Reach285.record_scale
#print axioms Reach285.public_budget

-- Reduction
#print axioms Reach285.Samples.fixed_law
#print axioms Reach285.fixed_gap
#print axioms Reach285.hardPair_excludes
#print axioms Reach285.official_excludes_hard
#print axioms Reach285.not_TCS6556_of_v7Root

-- Marginal
#print axioms Reach285.OutputGap.tv_push
#print axioms Reach285.OutputGap.push_law
#print axioms Reach285.OutputGap.tv_joint
#print axioms Reach285.Samples.forget_latent
#print axioms Reach285.hardPair_of_joint

-- Energy
#print axioms Reach285.virtual_step_arith
#print axioms Reach285.macro_step_arith

-- BaseBound
#print axioms Reach285.log_two_le_seven_tenths
#print axioms Reach285.base_constant
#print axioms Reach285.tagged_tv
#print axioms Reach285.Refines.bound
#print axioms Reach285.Transfer.joint_bound
#print axioms Reach285.base_bound_of_refinements

-- Entropy
#print axioms Reach285.log_sum_ineq
#print axioms Reach285.weighted_log_le_log
#print axioms Reach285.entropyBits_nonneg
#print axioms Reach285.entropyBits_le_log_card
#print axioms Reach285.mixture_nonneg
#print axioms Reach285.mixture_sum
#print axioms Reach285.mixture_pos
#print axioms Reach285.infoBits_nonneg
#print axioms Reach285.infoBits_eq_entropy_sub
#print axioms Reach285.infoBits_le_log_card
#print axioms Reach285.infoBits_le_width

-- FairSites
#print axioms Reach285.Reweight.fair_nonneg
#print axioms Reach285.Reweight.fair_mean_prod
#print axioms Reach285.Reweight.fair_mass
#print axioms Reach285.Reweight.marked_is_indicator
#print axioms Reach285.Reweight.marked_union
#print axioms Reach285.Reweight.mean_marked
#print axioms Reach285.Reweight.needed_card
#print axioms Reach285.Reweight.needed_union_card
#print axioms Reach285.Reweight.moments_of_fair
#print axioms Reach285.Reweight.fair_moments
#print axioms Reach285.Reweight.fair_reweight
#print axioms Reach285.Reweight.inactive_ne
#print axioms Reach285.Reweight.inactive_unique
#print axioms Reach285.Reweight.pairBits_ten
#print axioms Reach285.Reweight.inactiveEvent_eq
#print axioms Reach285.Reweight.inactive_moments
#print axioms Reach285.Reweight.inactive_reweight

-- FiveLayers
#print axioms Reach285.FiveLayers.endpoints_ne
#print axioms Reach285.FiveLayers.graph_on
#print axioms Reach285.FiveLayers.no_loops
#print axioms Reach285.FiveLayers.exclusive
#print axioms Reach285.FiveLayers.local_order
#print axioms Reach285.FiveLayers.invariant
#print axioms Reach285.FiveLayers.pair_ones
#print axioms Reach285.FiveLayers.visited_step
#print axioms Reach285.FiveLayers.reachable_iff
#print axioms Reach285.FiveLayers.location_law
#print axioms Reach285.FiveLayers.latent_eq
#print axioms Reach285.FiveLayers.bob_eq
#print axioms Reach285.FiveLayers.law_unit
#print axioms Reach285.FiveLayers.joint_eq
#print axioms Reach285.FiveLayers.joint_compare

-- ForceBits
#print axioms Reach285.ForceBits.baseline_law
#print axioms Reach285.ForceBits.selected_average
#print axioms Reach285.ForceBits.selected_law
#print axioms Reach285.ForceBits.forced_eq
#print axioms Reach285.ForceBits.forced_le
#print axioms Reach285.ForceBits.forced_law
#print axioms Reach285.ForceBits.forced_average
#print axioms Reach285.ForceBits.forced_matrix_average
#print axioms Reach285.ForceBits.overwrite_matrix_average

-- ForceEvent
#print axioms Reach285.Reweight.force_one
#print axioms Reach285.Reweight.force_fair
#print axioms Reach285.Reweight.force_inactive
#print axioms Reach285.Reweight.revealed_overwrite

-- ForgetSite
#print axioms Reach285.Reweight.sum_conditioned
#print axioms Reach285.Reweight.aux_mass
#print axioms Reach285.Reweight.original_law
#print axioms Reach285.Reweight.conditioned_law
#print axioms Reach285.Reweight.forget_conditioned
#print axioms Reach285.Reweight.tv_after_forget
#print axioms Reach285.Reweight.forget_revealed
#print axioms Reach285.Reweight.compare_revealed

-- Grid
#print axioms Reach285.Correction.code_fits
#print axioms Reach285.Correction.correction_fits
#print axioms Reach285.Correction.decode_nonneg
#print axioms Reach285.Correction.decode_le
#print axioms Reach285.Correction.quant_error
#print axioms Reach285.Correction.accept_nonneg
#print axioms Reach285.Correction.accept_le
#print axioms Reach285.Correction.accept_error
#print axioms Reach285.Correction.accept_le_one
#print axioms Reach285.Correction.rate_le_overlap
#print axioms Reach285.Correction.grid_mass
#print axioms Reach285.Correction.grid_continuation

-- Hellinger
#print axioms Reach285.hellingerSq_comm
#print axioms Reach285.root_diff_sq
#print axioms Reach285.hellingerSq_nonneg
#print axioms Reach285.hellinger_squared
#print axioms Reach285.tv_sq_le_two_hellingerSq
#print axioms Reach285.hellinger_triangle
#print axioms Reach285.hellinger_cut_paste

-- Independent
#print axioms Reach285.posterior_sum
#print axioms Reach285.infoBits_posterior
#print axioms Reach285.Independent.prodMass_nonneg
#print axioms Reach285.Independent.prodMass_sum
#print axioms Reach285.Independent.marg_pos
#print axioms Reach285.Independent.marg_mean
#print axioms Reach285.Independent.marg_sum
#print axioms Reach285.Independent.klBits_prod_decomp
#print axioms Reach285.Independent.klBits_prod_ge_sum
#print axioms Reach285.Independent.coordLaw_mul
#print axioms Reach285.Independent.coordLaw_output
#print axioms Reach285.Independent.coordLaw_posterior
#print axioms Reach285.Independent.coordLaw_nonneg
#print axioms Reach285.Independent.sum_infoBits_le
#print axioms Reach285.Independent.sum_condInfoBits_le
#print axioms Reach285.Independent.prodMass_marg
#print axioms Reach285.Independent.coordLaw_sum
#print axioms Reach285.Independent.sum_condInfoBits_le_width

-- InfoChain
#print axioms Reach285.condInfoBits_le_width
#print axioms Reach285.mixture_joint
#print axioms Reach285.infoBits_chain
#print axioms Reach285.condInfoBits_le_joint
#print axioms Reach285.klBits_mixture_le
#print axioms Reach285.mixture_swap
#print axioms Reach285.infoBits_le_cond_indep
#print axioms Reach285.infoBits_superadd

-- KL
#print axioms Reach285.kl_tangent
#print axioms Reach285.klBits_nonneg
#print axioms Reach285.hellinger_term_le_kl
#print axioms Reach285.hellingerSq_le_kl

-- Matching
#print axioms Reach285.Matching.prior_law
#print axioms Reach285.Matching.probe_put
#print axioms Reach285.Matching.put_restore
#print axioms Reach285.Matching.resample_pair
#print axioms Reach285.Matching.pairChannel_law
#print axioms Reach285.Matching.pairChannel_joint
#print axioms Reach285.Matching.probe_unpack
#print axioms Reach285.Matching.pairChannel_coord
#print axioms Reach285.Matching.mixture_unpack
#print axioms Reach285.Matching.infoBits_unpack
#print axioms Reach285.Matching.matching_bound
#print axioms Reach285.Matching.sum_offsets
#print axioms Reach285.Matching.sum_pair_info
#print axioms Reach285.Matching.sum_cond_pair_info
#print axioms Reach285.Matching.average_cond_pair_info
#print axioms Reach285.Matching.splice_twice
#print axioms Reach285.Matching.alice_splice
#print axioms Reach285.Matching.bob_splice
#print axioms Reach285.Matching.marked_independent
#print axioms Reach285.Matching.alice_put
#print axioms Reach285.Matching.bob_put
#print axioms Reach285.Matching.massOn_mixture
#print axioms Reach285.Matching.pairChannel_switch
#print axioms Reach285.Matching.cost_eq_cond
#print axioms Reach285.Matching.sum_switch_cost
#print axioms Reach285.Matching.average_switch_cost
#print axioms Reach285.Matching.trialLaw_isLaw
#print axioms Reach285.Matching.trial_cost
#print axioms Reach285.Matching.switchGap_sq
#print axioms Reach285.Matching.average_switch_gap
#print axioms Reach285.Matching.condition_matrix_le
#print axioms Reach285.Matching.push_expect
#print axioms Reach285.Matching.infoBits_push
#print axioms Reach285.Matching.condition_matrix_raw

-- MatrixCost
#print axioms Reach285.randomSite_law
#print axioms Reach285.randomSite_average
#print axioms Reach285.entryChannel_law
#print axioms Reach285.matrix_information
#print axioms Reach285.matrix_average

-- Move
#print axioms Reach285.tv_positive_part
#print axioms Reach285.move_atom
#print axioms Reach285.move_rect
#print axioms Reach285.move_via_both
#print axioms Reach285.tv_mix_le
#print axioms Reach285.average_cost

-- Pinsker
#print axioms Reach285.LogBound.minor_square
#print axioms Reach285.LogBound.err_square
#print axioms Reach285.LogBound.initial
#print axioms Reach285.LogBound.scaled
#print axioms Reach285.LogBound.minor_le_log
#print axioms Reach285.pinsker_atom
#print axioms Reach285.pinsker_bits
#print axioms Reach285.tv_nonneg
#print axioms Reach285.tv_symm
#print axioms Reach285.tv_triangle
#print axioms Reach285.fairBit_law
#print axioms Reach285.fairBit_information

-- Rectangle
#print axioms Reach285.Rectangular.const
#print axioms Reach285.Rectangular.precomp
#print axioms Reach285.Rectangular.swap
#print axioms Reach285.Alternating.rectangular
#print axioms Reach285.Rectangular.addLeft
#print axioms Reach285.Rectangular.addRight
#print axioms Reach285.Rectangular.fiber
#print axioms Reach285.massOn_nonneg
#print axioms Reach285.sum_massOn_partition
#print axioms Reach285.rectLaw_push
#print axioms Reach285.rectLaw_nonneg
#print axioms Reach285.sum_rectLaw
#print axioms Reach285.rectLaw_normalized
#print axioms Reach285.rectLaw_swap
#print axioms Reach285.rectLaw_of_iff
#print axioms Reach285.rectLaw_factor
#print axioms Reach285.rectLaw_precomp_factor
#print axioms Reach285.rectLaw_cross
#print axioms Reach285.rectLaw_sqrt_sum
#print axioms Reach285.rectLaw_addRight
#print axioms Reach285.tv_rectLaw_addRight
#print axioms Reach285.tv_rectLaw_addLeft
#print axioms Reach285.tv_rectLaw_simultaneous

-- Resample
#print axioms Reach285.resample_nonneg
#print axioms Reach285.sum_resample
#print axioms Reach285.mass_mul_resample
#print axioms Reach285.RectSplit.factor
#print axioms Reach285.RectSplit.posterior
#print axioms Reach285.RectSplit.continuation
#print axioms Reach285.RectSplit.accepted_le
#print axioms Reach285.localRatio_nonneg
#print axioms Reach285.RectSplit.change_left_le
#print axioms Reach285.RectSplit.expected_left_ratio_le
#print axioms Reach285.RectSplit.expected_right_ratio_le
#print axioms Reach285.RectSplit.overlap
#print axioms Reach285.Correction.clip_loss
#print axioms Reach285.Correction.sum_overlap
#print axioms Reach285.Correction.accepted_mass

-- Reweight
#print axioms Reach285.Reweight.mean_sum
#print axioms Reach285.Reweight.mean_scale
#print axioms Reach285.Reweight.joint_expand
#print axioms Reach285.Reweight.joint_sum
#print axioms Reach285.Reweight.weighted_nonneg
#print axioms Reach285.Reweight.weighted_eq_mixture
#print axioms Reach285.Reweight.conditioned_mass
#print axioms Reach285.Reweight.mean_weight
#print axioms Reach285.Reweight.weighted_mass
#print axioms Reach285.Reweight.second_weight
#print axioms Reach285.Reweight.variance_weight
#print axioms Reach285.Reweight.mean_abs_le
#print axioms Reach285.Reweight.tv_weighted_eq
#print axioms Reach285.Reweight.tv_weighted
#print axioms Reach285.Reweight.tv_weighted_pair

-- SwapSites
#print axioms Reach285.Reweight.inactive_reverseIndex
#print axioms Reach285.Reweight.reverseIndex_twice
#print axioms Reach285.Reweight.sum_swapSites
#print axioms Reach285.Reweight.swapSites_uniform
#print axioms Reach285.Reweight.swapSites_seed
#print axioms Reach285.Reweight.withExtra_law
#print axioms Reach285.Reweight.inactive_zero_mass
#print axioms Reach285.Reweight.forceZero_le
#print axioms Reach285.Reweight.forceZero_marginal
#print axioms Reach285.Reweight.forceZero_law
#print axioms Reach285.Reweight.swapMatrix_event
#print axioms Reach285.Reweight.swapMatrix_eq
#print axioms Reach285.Reweight.twoZeros_swap
#print axioms Reach285.Reweight.swapSites_twoZeros

-- Switch
#print axioms Reach285.IsLaw.mix
#print axioms Reach285.IsLaw.info_nonneg
#print axioms Reach285.IsLaw.rect
#print axioms Reach285.hellingerSq_via_center
#print axioms Reach285.TwoSite.unif_law
#print axioms Reach285.TwoSite.corners_le
#print axioms Reach285.TwoSite.corners_hellinger
#print axioms Reach285.TwoSite.switch_sq
#print axioms Reach285.TwoSite.cost_nonneg
#print axioms Reach285.TwoSite.switch_information_sq
#print axioms Reach285.TwoSite.switch_information

-- TraceInfo
#print axioms Reach285.trace_condInfo_le
#print axioms Reach285.trace_prefix_condInfo_le
#print axioms Reach285.Samples.latent_nonneg
#print axioms Reach285.Samples.latent_sum
#print axioms Reach285.Samples.sum_joint_at
#print axioms Reach285.Samples.condTrace_nonneg
#print axioms Reach285.Samples.condTrace_sum
#print axioms Reach285.Samples.joint_factor
#print axioms Reach285.trace_tv_joint_eq_average
#print axioms Reach285.hardPair_of_avg_trace

-- SplitDraw
#print axioms Reach285.matrixPrior_law
#print axioms Reach285.fair_assemble_mass
#print axioms Reach285.fair_split
#print axioms Reach285.extend_shrink
#print axioms Reach285.extend_mass
#print axioms Reach285.active_split
#print axioms Reach285.active_ignore
#print axioms Reach285.extend_put

-- BaseMatrix
#print axioms Reach285.matrixPrior_fair
#print axioms Reach285.resample_entry
#print axioms Reach285.entry_overwrite
#print axioms Reach285.entryChannel_overwrite
#print axioms Reach285.matrix_probe_bound
#print axioms Reach285.matrix_probe_average

-- BaseInputs
#print axioms Reach285.put_extend_active
#print axioms Reach285.visibleA_shrink
#print axioms Reach285.visibleB_shrink
#print axioms Reach285.fair_split_values
#print axioms Reach285.five_left_eq
#print axioms Reach285.five_right_eq
#print axioms Reach285.overwrite_assemble

-- BaseProtocol
#print axioms Reach285.Base.Proc.transcript_rect
#print axioms Reach285.Base.Proc.rawPrior_law
#print axioms Reach285.Base.Proc.rawRun_law
#print axioms Reach285.Base.Proc.ctxLaw_law
#print axioms Reach285.Base.Proc.matrixCtxLaw_law
#print axioms Reach285.Base.Proc.prefixAt_law
#print axioms Reach285.Base.Proc.prefix_budget
#print axioms Reach285.Base.Proc.matrixRun_law
#print axioms Reach285.Base.Proc.matrix_budget

-- BaseCosts
#print axioms Reach285.Base.forceMatrix_expect
#print axioms Reach285.Base.forceMatrix_law
#print axioms Reach285.Base.forceMatrix_dom
#print axioms Reach285.Base.Proc.switch_budget_bound
#print axioms Reach285.Base.Proc.read_budget_bound

-- MarkedLaw
#print axioms Reach285.marked_rect_mixture
#print axioms Reach285.massOn_mix
#print axioms Reach285.rectLaw_mix_left
#print axioms Reach285.pin_comm
#print axioms Reach285.pin_shrink
#print axioms Reach285.setEntry_comm

-- BaseTransfer
#print axioms Reach285.Base.Proc.atSite_eq
#print axioms Reach285.Base.Proc.middle_eq
#print axioms Reach285.Base.Proc.leftFix_eq
#print axioms Reach285.Base.Proc.rightFix_eq
#print axioms Reach285.Base.Proc.pinned_switch
#print axioms Reach285.Base.Proc.pinned_swap
#print axioms Reach285.Base.Proc.pinned_mixture
#print axioms Reach285.Base.Proc.forced_original
#print axioms Reach285.Base.Proc.atSite_read
#print axioms Reach285.Base.Proc.first_switch
#print axioms Reach285.Base.Proc.second_switch
#print axioms Reach285.Base.Proc.transfer_local_bound

-- BaseBudget
#print axioms Reach285.klBits_push_le
#print axioms Reach285.push_mixture
#print axioms Reach285.infoBits_push_output_le
#print axioms Reach285.push_comp
#print axioms Reach285.Base.Proc.rawFullLaw_eq
#print axioms Reach285.Base.Proc.fullMarksBudget_eq
#print axioms Reach285.Base.Proc.rawLaw_law
#print axioms Reach285.Base.Proc.rawRun_transcript
#print axioms Reach285.Base.Proc.budget_transcript_le_full

-- BaseAverage
#print axioms Reach285.Base.label_average
#print axioms Reach285.Base.labelLaw_law
#print axioms Reach285.Base.swapLabel_twice
#print axioms Reach285.Base.labelLaw_swap
#print axioms Reach285.Base.label_average_swap
#print axioms Reach285.Base.switchTrial_average
#print axioms Reach285.Base.readTrial_swap
#print axioms Reach285.Base.readTrial_average
#print axioms Reach285.Base.Proc.switchExpectation_average
#print axioms Reach285.Base.Proc.readExpectation_average
#print axioms Reach285.Base.Proc.transfer_average_bound

-- KernelReweight
#print axioms Reach285.tv_kernel_le
#print axioms Reach285.mixture_tagged_push
#print axioms Reach285.Reweight.reweighted_expect_overwrite
#print axioms Reach285.Reweight.tv_reweighted_kernel

-- BaseObservation
#print axioms Reach285.Base.marksOf_assemble
#print axioms Reach285.Base.rawFive_assemble
#print axioms Reach285.Base.rawFive_views
#print axioms Reach285.Base.marksOf_latent
#print axioms Reach285.Base.latentPrior_law
#print axioms Reach285.Base.Proc.conditional_eq_raw
#print axioms Reach285.Base.Proc.conditional_factor
#print axioms Reach285.Base.Proc.localRight_law
#print axioms Reach285.Base.Proc.conditional_full_tv
#print axioms Reach285.Base.Proc.observation_law
#print axioms Reach285.Base.Proc.observation_assemble
#print axioms Reach285.Base.Proc.originalJoint_eq
#print axioms Reach285.Base.Proc.tv_originalJoint
#print axioms Reach285.Base.Proc.tv_reweightedJoint
#print axioms Reach285.Base.Proc.forcedJoint_eq
#print axioms Reach285.Base.Proc.budget_nonneg_local
#print axioms Reach285.Base.Proc.budget_nonneg
#print axioms Reach285.Base.Proc.lemma2
#print axioms Reach285.Base.Proc.lemma2_conditional

-- BaseDialogue
#print axioms Reach285.Rectangular.addChoice
#print axioms Reach285.Dialogue.rectangular
#print axioms Reach285.push_isLaw

-- BaseSamples
#print axioms Reach285.Base.latentEquiv_sample
#print axioms Reach285.Base.sample_raw_views
#print axioms Reach285.Base.rawFullLaw_expect
#print axioms Reach285.Base.inputJoint_eq
#print axioms Reach285.Base.Proc.graphJoint_eq
#print axioms Reach285.Base.Proc.lemma2_samples
#print axioms Reach285.Base.Proc.lemma2_samples_standard
#print axioms Reach285.Base.lemma2_H1

-- JointInfo
#print axioms Reach285.JointInfo.entropyBits_eq_sum
#print axioms Reach285.JointInfo.massEntropy_zero
#print axioms Reach285.JointInfo.massEntropy_one
#print axioms Reach285.JointInfo.massEntropy_mul
#print axioms Reach285.JointInfo.entropyBits_scale
#print axioms Reach285.JointInfo.entropyBits_slices
#print axioms Reach285.JointInfo.entropyBits_swap
#print axioms Reach285.JointInfo.row_mass
#print axioms Reach285.JointInfo.col_mass
#print axioms Reach285.JointInfo.row_nonneg
#print axioms Reach285.JointInfo.col_nonneg
#print axioms Reach285.JointInfo.row_scale
#print axioms Reach285.JointInfo.col_scale
#print axioms Reach285.JointInfo.pairInfo_scale
#print axioms Reach285.JointInfo.pairInfo_zero
#print axioms Reach285.JointInfo.entropyBits_kernel
#print axioms Reach285.JointInfo.pairInfo_kernel
#print axioms Reach285.JointInfo.conditional_law
#print axioms Reach285.JointInfo.conditional_factor
#print axioms Reach285.JointInfo.normalized_row_law
#print axioms Reach285.JointInfo.pairInfo_eq_infoBits
#print axioms Reach285.JointInfo.pairInfo_nonneg
#print axioms Reach285.JointInfo.pairInfo_le_width

-- ConditionalJoint
#print axioms Reach285.jointCondInfo_nonneg
#print axioms Reach285.jointCondInfo_le_width
#print axioms Reach285.jointCondInfo_scale
#print axioms Reach285.jointCondInfo_zero
#print axioms Reach285.jointCondInfo_kernel
#print axioms Reach285.JointInfo.jointCondInfo_entropy
#print axioms Reach285.JointInfo.jointCondInfo_chain_last
#print axioms Reach285.JointInfo.jointCondInfo_chain_third
#print axioms Reach285.JointInfo.condLast_slices

-- AcceptInfo
#print axioms Reach285.flagLaw_nonneg
#print axioms Reach285.flagLaw_dropLast
#print axioms Reach285.flagLaw_mass
#print axioms Reach285.flagLaw_isLaw
#print axioms Reach285.flagLaw_condLast
#print axioms Reach285.accepted_info_le_flag
#print axioms Reach285.flag_info_le
#print axioms Reach285.dominated_info_bound
#print axioms Reach285.jointCondInfo_normalize
#print axioms Reach285.accepted_information_bound

-- CorrectionInfo
#print axioms Reach285.JointInfo.pairInfo_constant
#print axioms Reach285.JointInfo.jointCondInfo_constant
#print axioms Reach285.JointInfo.dropLast_mass
#print axioms Reach285.JointInfo.condThird_mass
#print axioms Reach285.JointInfo.jointCondInfo_condThird_le
#print axioms Reach285.correction_information_bound
#print axioms Reach285.correction_information_budget

-- MultiRound
#print axioms Reach285.Rectangular.addRect
#print axioms Reach285.Rectangular.map_injective
#print axioms Reach285.Rounds.packLast_injective
#print axioms Reach285.Rounds.prefix_succ
#print axioms Reach285.Rounds.last_rect
#print axioms Reach285.Rounds.prefix_rect
#print axioms Reach285.Rounds.before_rect
#print axioms Reach285.Rounds.previous_prefix

-- HardnessProperty
#print axioms Reach285.product_law
#print axioms Reach285.InputFamily.raw_law
#print axioms Reach285.InputFamily.context_law
#print axioms Reach285.LocalKernels.run_law
#print axioms Reach285.InputFamily.jointInput_law
#print axioms Reach285.InputFamily.budget_eq_joint
#print axioms Reach285.InputFamily.obs_eq
#print axioms Reach285.InputFamily.obs_law
#print axioms Reach285.InputFamily.obs_tv

-- RoundBudget
#print axioms Reach285.rectLaw_fst
#print axioms Reach285.InputFamily.jointInput_dropLast
#print axioms Reach285.InputFamily.budget_pair_le
#print axioms Reach285.Rounds.before_budget
#print axioms Reach285.rectLaw_equiv
#print axioms Reach285.infoBits_equiv_output
#print axioms Reach285.tv_equiv_output
#print axioms Reach285.InputFamily.budget_equiv
#print axioms Reach285.InputFamily.obs_equiv
#print axioms Reach285.InputFamily.obs_tv_equiv
#print axioms Reach285.Hu_of_Hlast

-- BaseFamily
#print axioms Reach285.Base.family_raw_eq
#print axioms Reach285.Base.family_raw_push
#print axioms Reach285.Base.family_mixture
#print axioms Reach285.Base.family_info
#print axioms Reach285.Base.family_budget
#print axioms Reach285.Base.family_tv
#print axioms Reach285.Base.lemma2_Hlast
#print axioms Reach285.Base.lemma2_Hu_leaf

-- ChildProduct
#print axioms Reach285.ChildProduct.merge_self
#print axioms Reach285.ChildProduct.merge_other
#print axioms Reach285.ChildProduct.merge_split
#print axioms Reach285.ChildProduct.restMass_law
#print axioms Reach285.ChildProduct.prodMass_split
#print axioms Reach285.ChildProduct.prodMass_merge
#print axioms Reach285.ChildProduct.split_expect
#print axioms Reach285.ChildProduct.insertedChannel_law
#print axioms Reach285.ChildProduct.inserted_marg
#print axioms Reach285.ChildProduct.inserted_mix
#print axioms Reach285.ChildProduct.inserted_info
#print axioms Reach285.ChildProduct.coordinateJoint_eq
#print axioms Reach285.ChildProduct.coordinate_info_sum
#print axioms Reach285.ChildProduct.coordinate_info_average

-- ChildSampling
#print axioms Reach285.ChildSampling.uniform_law
#print axioms Reach285.ChildSampling.prodLaw
#print axioms Reach285.ChildSampling.seedLaw_law
#print axioms Reach285.ChildSampling.prodMass_pairs
#print axioms Reach285.ChildSampling.merge_pairs
#print axioms Reach285.ChildSampling.rectLaw_mix_product
#print axioms Reach285.ChildSampling.run_inserted
#print axioms Reach285.Rounds.seedMap_trace

-- OrFamily
#print axioms Reach285.OrFamily.active_self
#print axioms Reach285.OrFamily.active_other
#print axioms Reach285.OrFamily.active_zero
#print axioms Reach285.OrFamily.childLaws_zero
#print axioms Reach285.OrFamily.raw_relabel
#print axioms Reach285.OrFamily.channel_law
#print axioms Reach285.OrFamily.plainContext_law
#print axioms Reach285.OrFamily.context_relabel
#print axioms Reach285.OrFamily.run_relabel
#print axioms Reach285.OrFamily.raw_selected
#print axioms Reach285.OrFamily.info_relabel
#print axioms Reach285.OrFamily.parent_info
#print axioms Reach285.OrFamily.parent_mix
#print axioms Reach285.OrFamily.obs_relabel
#print axioms Reach285.OrFamily.tv_relabel
#print axioms Reach285.OrFamily.parent_budget
#print axioms Reach285.OrFamily.child_info_relabel
#print axioms Reach285.OrFamily.child_budget_average
#print axioms Reach285.OrFamily.child_budget_le
#print axioms Reach285.OrFamily.lemma4

-- SelectBudget
#print axioms Reach285.SelectBudget.blocks_chain
#print axioms Reach285.SelectBudget.marginal_budget
#print axioms Reach285.SelectBudget.revealed_budget
#print axioms Reach285.SelectBudget.subset_info_sum
#print axioms Reach285.SelectBudget.early_budget
#print axioms Reach285.SelectBudget.except_budget
#print axioms Reach285.SelectBudget.late_budget
#print axioms Reach285.SelectBudget.chosen_group_budget
#print axioms Reach285.SelectBudget.late_chosen_group_budget

-- SelectFamily
#print axioms Reach285.SelectFamily.selector_self
#print axioms Reach285.SelectFamily.selector_other
#print axioms Reach285.SelectFamily.bLaws_zero
#print axioms Reach285.SelectFamily.raw_relabel
#print axioms Reach285.SelectFamily.raw_zero_candidate
#print axioms Reach285.SelectFamily.channel_law
#print axioms Reach285.SelectFamily.parent_budget
#print axioms Reach285.SelectFamily.early_budget
#print axioms Reach285.SelectFamily.selector_budget

-- SelectError
#print axioms Reach285.SelectError.event_gap
#print axioms Reach285.SelectError.accepted_event_gap
#print axioms Reach285.SelectError.final_gap
#print axioms Reach285.SelectError.lemma3_error

-- CorrectionLaw
#print axioms Reach285.CorrectionLaw.decision_law
#print axioms Reach285.CorrectionLaw.continuation_law
#print axioms Reach285.CorrectionLaw.corrected_law
#print axioms Reach285.CorrectionLaw.trueChannel_law
#print axioms Reach285.CorrectionLaw.early_marginal
#print axioms Reach285.CorrectionLaw.accepted_slice
#print axioms Reach285.CorrectionLaw.accepted_domination
#print axioms Reach285.CorrectionLaw.rejected_padding

-- StateEmbedding
#print axioms Reach285.StateEmbedding.run_inserted
#print axioms Reach285.IsLaw.type_nonempty
#print axioms Reach285.mixture_constant
#print axioms Reach285.infoBits_constant

-- SelectorSwitch
#print axioms Reach285.SelectorSwitch.extraLaw_law
#print axioms Reach285.SelectorSwitch.weight_nonneg
#print axioms Reach285.SelectorSwitch.context_mass
#print axioms Reach285.SelectorSwitch.stat_false
#print axioms Reach285.SelectorSwitch.stat_true_swap
#print axioms Reach285.SelectorSwitch.stat_true_self
#print axioms Reach285.SelectorSwitch.run_off
#print axioms Reach285.SelectorSwitch.run_diag
#print axioms Reach285.SelectorSwitch.raw_at
#print axioms Reach285.SelectorSwitch.info_at
#print axioms Reach285.SelectorSwitch.tv_at
#print axioms Reach285.SelectorSwitch.budget
#print axioms Reach285.SelectorSwitch.tv_average
#print axioms Reach285.SelectorSwitch.first_leg
#print axioms Reach285.SelectorSwitch.exchange_mass
#print axioms Reach285.SelectorSwitch.equation4

-- ChangeProtocol
#print axioms Reach285.ChangeProtocol.strip_lift
#print axioms Reach285.ChangeProtocol.prefix_self
#print axioms Reach285.ChangeProtocol.prefix_snoc
#print axioms Reach285.ChangeProtocol.journal_rect
#print axioms Reach285.ChangeProtocol.kept_lift
#print axioms Reach285.ChangeProtocol.now_rect
#print axioms Reach285.ChangeProtocol.shortAfter_rect
#print axioms Reach285.ChangeProtocol.width
#print axioms Reach285.ChangeProtocol.lift_snoc
#print axioms Reach285.ChangeProtocol.trace_early
#print axioms Reach285.ChangeProtocol.resume_true
#print axioms Reach285.ChangeProtocol.resume_prefix
#print axioms Reach285.ChangeProtocol.resume_false
#print axioms Reach285.ChangeProtocol.trace_late

-- ChangeSampling
#print axioms Reach285.ChangeSampling.table_expect
#print axioms Reach285.ChangeSampling.resample_law
#print axioms Reach285.ChangeSampling.coinLaw_law
#print axioms Reach285.ChangeSampling.leftMass_law
#print axioms Reach285.ChangeSampling.rightMass_law
#print axioms Reach285.ChangeSampling.rect_expect
#print axioms Reach285.ChangeSampling.raw_expect
#print axioms Reach285.ChangeSampling.view_expect

-- ChangeLaw
#print axioms Reach285.ChangeLaw.decode_view
#print axioms Reach285.ChangeLaw.record_expect
#print axioms Reach285.ChangeLaw.actual_expect
#print axioms Reach285.ChangeLaw.accepted_domination
#print axioms Reach285.ChangeLaw.rejected_padding
#print axioms Reach285.ChangeLaw.forget_codes
#print axioms Reach285.ChangeLaw.accept_mass
#print axioms Reach285.ChangeLaw.old_marginal
#print axioms Reach285.ChangeLaw.recordMass_law
#print axioms Reach285.ChangeLaw.actual_push
#print axioms Reach285.ChangeLaw.supported_prefix
#print axioms Reach285.ChangeLaw.decoded_push
#print axioms Reach285.ChangeLaw.takePrefix_trace
#print axioms Reach285.ChangeLaw.early_expect
#print axioms Reach285.ChangeLaw.early_push

-- CheckerEmbedding
#print axioms Reach285.CheckerEmbedding.extraLaw_law
#print axioms Reach285.CheckerEmbedding.weight_law
#print axioms Reach285.CheckerEmbedding.context_mass
#print axioms Reach285.CheckerEmbedding.central_run
#print axioms Reach285.CheckerEmbedding.run_inserted
#print axioms Reach285.CheckerEmbedding.budget_average
#print axioms Reach285.CheckerEmbedding.budget_le_all
#print axioms Reach285.CheckerEmbedding.budget_le_group
#print axioms Reach285.CheckerEmbedding.recordChannel_law
#print axioms Reach285.CheckerEmbedding.early
#print axioms Reach285.CheckerEmbedding.late
#print axioms Reach285.CheckerEmbedding.late_decoded

-- CheckerBudget
#print axioms Reach285.CheckerBudget.parent_mass
#print axioms Reach285.CheckerBudget.comparison_law
#print axioms Reach285.CheckerBudget.parent_budget_eq
#print axioms Reach285.CheckerBudget.comparison_budget
#print axioms Reach285.CheckerBudget.early_budget

-- CheckerLate
#print axioms Reach285.CheckerLate.groupWeight_law
#print axioms Reach285.CheckerLate.swap_mass
#print axioms Reach285.CheckerLate.centralLaw_law
#print axioms Reach285.CheckerLate.record_at
#print axioms Reach285.CheckerLate.record_budget
#print axioms Reach285.CheckerLate.comparison_group_budget
#print axioms Reach285.CheckerLate.true_group_budget
#print axioms Reach285.CheckerLate.rect_map
#print axioms Reach285.CheckerLate.parent_prefix_mono
#print axioms Reach285.CheckerLate.truePair_law
#print axioms Reach285.CheckerLate.truePair_rect
#print axioms Reach285.CheckerLate.pair_budget
#print axioms Reach285.CheckerLate.late_joint_bound

-- CheckerLateBudget
#print axioms Reach285.CheckerLate.late_info
#print axioms Reach285.CheckerLate.late_budget

-- CheckerError
#print axioms Reach285.CheckerError.fullWeight_law
#print axioms Reach285.CheckerError.fullRaw_law
#print axioms Reach285.CheckerError.project_apply
#print axioms Reach285.CheckerError.truth_law
#print axioms Reach285.CheckerError.sim_law
#print axioms Reach285.CheckerError.dominates
#print axioms Reach285.CheckerError.conditional_loss
#print axioms Reach285.CheckerError.fullWeight_eq
#print axioms Reach285.CheckerError.mean_gap
#print axioms Reach285.CheckerError.sim_at
#print axioms Reach285.CheckerError.mean_sim_tv
#print axioms Reach285.CheckerError.parent_mix
#print axioms Reach285.CheckerError.parent_marginal
#print axioms Reach285.CheckerError.mean_true_tv
#print axioms Reach285.CheckerError.conclusion

-- Lemma3
#print axioms Reach285.SelectFamily.lemma3_dyadic
#print axioms Reach285.SelectFamily.lemma3_mesh
#print axioms Reach285.SelectFamily.mesh_le
#print axioms Reach285.SelectFamily.lemma3

-- BasePadded
#print axioms Reach285.BasePadded.graph_on
#print axioms Reach285.BasePadded.stage_le
#print axioms Reach285.BasePadded.stage_zero
#print axioms Reach285.BasePadded.stage_last
#print axioms Reach285.BasePadded.arc_step
#print axioms Reach285.BasePadded.exclusive
#print axioms Reach285.BasePadded.no_loops
#print axioms Reach285.BasePadded.local_order
#print axioms Reach285.BasePadded.visited_step
#print axioms Reach285.BasePadded.reachable_iff
#print axioms Reach285.BasePadded.sample_raw_views

-- Coordinates
#print axioms Reach285.Geo.digit_range
#print axioms Reach285.Geo.vec_injective
#print axioms Reach285.Geo.sq_nonneg
#print axioms Reach285.Geo.sq_zero
#print axioms Reach285.Geo.ip_add_left
#print axioms Reach285.Geo.ip_add_right
#print axioms Reach285.Geo.ip_sub_left
#print axioms Reach285.Geo.ip_sub_right
#print axioms Reach285.Geo.ip_scale_left
#print axioms Reach285.Geo.ip_scale_right
#print axioms Reach285.Geo.ip_symm
#print axioms Reach285.Geo.ip_zero_left
#print axioms Reach285.Geo.ip_zero_right
#print axioms Reach285.Geo.sq_add
#print axioms Reach285.Geo.sq_sub
#print axioms Reach285.Geo.sq_scale
#print axioms Reach285.Geo.R_pos
#print axioms Reach285.Geo.Q_pos
#print axioms Reach285.Geo.pos_next
#print axioms Reach285.Geo.clock_next
#print axioms Reach285.Geo.child_pos_start
#print axioms Reach285.Geo.child_pos_end
#print axioms Reach285.Geo.child_clock_start
#print axioms Reach285.Geo.child_clock_end
#print axioms Reach285.Geo.digit_unique
#print axioms Reach285.Geo.decode_digits
#print axioms Reach285.Geo.decode_child
#print axioms Reach285.Geo.lemma5
#print axioms Reach285.Geo.lemma5_clock
#print axioms Reach285.Geo.adjacent_decode

-- CoordinateBounds
#print axioms Reach285.Geo.good_root
#print axioms Reach285.Geo.radix_large
#print axioms Reach285.Geo.good_child
#print axioms Reach285.Geo.good_frame

-- Directions
#print axioms Reach285.Geo.vec_zeroDigit
#print axioms Reach285.Geo.digit_card
#print axioms Reach285.Geo.ip_digit_bound
#print axioms Reach285.Geo.fibreIndex_eq
#print axioms Reach285.Geo.best_exists
#print axioms Reach285.Geo.best_bound
#print axioms Reach285.Geo.count_le_best
#print axioms Reach285.Geo.count_bound
#print axioms Reach285.Geo.count_pos

-- GeometricEnergy
#print axioms Reach285.Geo.energy_add
#print axioms Reach285.Geo.ordinary_energy
#print axioms Reach285.Geo.sq_sum_le
#print axioms Reach285.Geo.sq_add_bound
#print axioms Reach285.Geo.sq_sum_zero
#print axioms Reach285.Geo.macro_bound
#print axioms Reach285.Geo.Ends.equation9
#print axioms Reach285.Geo.Ends.child_error
#print axioms Reach285.Geo.Ends.YR_range
#print axioms Reach285.Geo.Ends.smallYL
#print axioms Reach285.Geo.Ends.smallYR
#print axioms Reach285.Geo.Ends.abs_le_square
#print axioms Reach285.Geo.Ends.cross_bound
#print axioms Reach285.Geo.Ends.square_error_bound
#print axioms Reach285.Geo.Ends.small_direction_energy
#print axioms Reach285.Geo.Ends.virtual_step
#print axioms Reach285.Geo.Ends.same_candidate

-- GraphShape
#print axioms Reach285.RecGraph.place_start
#print axioms Reach285.RecGraph.place_finish
#print axioms Reach285.RecGraph.length_pos
#print axioms Reach285.RecGraph.layer_start
#print axioms Reach285.RecGraph.layer_finish
#print axioms Reach285.RecGraph.time_start
#print axioms Reach285.RecGraph.time_finish
#print axioms Reach285.RecGraph.time_le
#print axioms Reach285.RecGraph.layer_le
#print axioms Reach285.RecGraph.layer_zero
#print axioms Reach285.RecGraph.layer_last
#print axioms Reach285.RecGraph.place_start_unique
#print axioms Reach285.RecGraph.place_finish_unique
#print axioms Reach285.RecGraph.ParentArc.time_step
#print axioms Reach285.RecGraph.ParentArc.layer_step

-- GraphCoordinates
#print axioms Reach285.RecGraph.physical_eq_iff
#print axioms Reach285.RecGraph.actual_start
#print axioms Reach285.RecGraph.actual_finish
#print axioms Reach285.RecGraph.pos_cancel
#print axioms Reach285.RecGraph.decode_child_initial
#print axioms Reach285.RecGraph.logical_decode
#print axioms Reach285.RecGraph.physical_decode
#print axioms Reach285.RecGraph.actual_bound

-- GraphArcs
#print axioms Reach285.RecGraph.base_input_step
#print axioms Reach285.RecGraph.base_public_step
#print axioms Reach285.RecGraph.Public.layer_step
#print axioms Reach285.RecGraph.Private.layer_step
#print axioms Reach285.RecGraph.base_public_kind
#print axioms Reach285.RecGraph.base_input_kind
#print axioms Reach285.RecGraph.Public.kind
#print axioms Reach285.RecGraph.Private.kind
#print axioms Reach285.RecGraph.public_kind
#print axioms Reach285.RecGraph.input_kind
#print axioms Reach285.RecGraph.ownership
#print axioms Reach285.RecGraph.arc_layer
#print axioms Reach285.RecGraph.no_loop

-- GraphBudget
#print axioms Reach285.RecGraph.R_cast
#print axioms Reach285.RecGraph.Q_cast
#print axioms Reach285.RecGraph.card_box
#print axioms Reach285.RecGraph.boxOf_injective
#print axioms Reach285.RecGraph.actual_strict_bound
#print axioms Reach285.RecGraph.physicalBox_injective
#print axioms Reach285.RecGraph.physical_card
#print axioms Reach285.RecGraph.weight_leaf
#print axioms Reach285.RecGraph.parent_card_le
#print axioms Reach285.RecGraph.weight_fork
#print axioms Reach285.RecGraph.budget_arith
#print axioms Reach285.RecGraph.weight_budget
#print axioms Reach285.RecGraph.fits_leaf_budget
#print axioms Reach285.RecGraph.lemma8_root

-- GraphLocal
#print axioms Reach285.RecGraph.Private.velocity
#print axioms Reach285.RecGraph.private_witness_unique
#print axioms Reach285.RecGraph.graph_on
#print axioms Reach285.RecGraph.graph_simple
#print axioms Reach285.RecGraph.local_order

-- GraphTrace
#print axioms Reach285.RecGraph.key_start
#print axioms Reach285.RecGraph.key_finish
#print axioms Reach285.RecGraph.Public.step
#print axioms Reach285.RecGraph.Private.step
#print axioms Reach285.RecGraph.arc_step
#print axioms Reach285.RecGraph.Step.layer_step
#print axioms Reach285.RecGraph.projL_layer
#print axioms Reach285.RecGraph.projB_layer
#print axioms Reach285.RecGraph.projR_layer
#print axioms Reach285.RecGraph.Step.projectL
#print axioms Reach285.RecGraph.Step.projectB
#print axioms Reach285.RecGraph.Step.projectR

-- TraceSegments
#print axioms Reach285.RecGraph.ordinary_point
#print axioms Reach285.RecGraph.ordinary_leaf
#print axioms Reach285.RecGraph.Step.classify
#print axioms Reach285.RecGraph.Trace.classify
#print axioms Reach285.RecGraph.Trace.ordinary
#print axioms Reach285.RecGraph.Trace.entranceL
#print axioms Reach285.RecGraph.Trace.exitL
#print axioms Reach285.RecGraph.Trace.entranceB
#print axioms Reach285.RecGraph.Trace.exitB
#print axioms Reach285.RecGraph.Trace.entranceR
#print axioms Reach285.RecGraph.Trace.exitR

-- TraceEnergy
#print axioms Reach285.RecGraph.E_add
#print axioms Reach285.RecGraph.Ordinary.energy
#print axioms Reach285.RecGraph.Bridge.child_points
#print axioms Reach285.RecGraph.Bridge.ordinaryL
#print axioms Reach285.RecGraph.Bridge.ordinaryR
#print axioms Reach285.RecGraph.Bridge.left_err
#print axioms Reach285.RecGraph.Bridge.right_err
#print axioms Reach285.RecGraph.Bridge.weighted
#print axioms Reach285.RecGraph.sum_err
#print axioms Reach285.RecGraph.sum_E
#print axioms Reach285.RecGraph.ordinary_chain

-- MacroEnergy
#print axioms Reach285.RecGraph.sum_split
#print axioms Reach285.RecGraph.macro_chain
#print axioms Reach285.RecGraph.Trace.virtual_start
#print axioms Reach285.RecGraph.Trace.virtual_finish
#print axioms Reach285.RecGraph.lemma6

-- WalkBridge
#print axioms Reach285.RecGraph.run_layers
#print axioms Reach285.RecGraph.ofRun
#print axioms Reach285.RecGraph.source_ne_sink
#print axioms Reach285.RecGraph.decode_on
#print axioms Reach285.RecGraph.decode_step
#print axioms Reach285.RecGraph.walk_to_trace
#print axioms Reach285.RecGraph.root_zero_trace

-- LogicalSuccess
#print axioms Reach285.RecGraph.success_logical
#print axioms Reach285.RecGraph.reachable_rtc
#print axioms Reach285.RecGraph.logicalArc_graph
#print axioms Reach285.RecGraph.lemma7_forward

-- LogicalSupport
#print axioms Reach285.RecGraph.public_left
#print axioms Reach285.RecGraph.leaf_arc
#print axioms Reach285.RecGraph.success_leaf
#print axioms Reach285.RecGraph.base_raw_success
#print axioms Reach285.RecGraph.prodMass_pos_factor
#print axioms Reach285.RecGraph.fork_raw_support
#print axioms Reach285.RecGraph.input_support

-- ZeroRecovery
#print axioms Reach285.RecGraph.lemma6_any_bridges
#print axioms Reach285.RecGraph.zero_positions
#print axioms Reach285.RecGraph.Bridge.zero_velocity
#print axioms Reach285.RecGraph.Bridge.zero_parent_initial
#print axioms Reach285.RecGraph.Bridge.matching_zero

-- MixedCopies
#print axioms Reach285.RecGraph.coherentA
#print axioms Reach285.RecGraph.coherentB
#print axioms Reach285.RecGraph.goodCopiesA
#print axioms Reach285.RecGraph.goodCopiesB
#print axioms Reach285.RecGraph.MixedStep.geometry
#print axioms Reach285.RecGraph.lemma7_leaf_reverse

-- MixedSegments
#print axioms Reach285.RecGraph.MixedStep.classify
#print axioms Reach285.RecGraph.MixedClass.projectL
#print axioms Reach285.RecGraph.MixedClass.projectB
#print axioms Reach285.RecGraph.MixedClass.projectR

-- MixedPaths
#print axioms Reach285.RecGraph.liftL_group
#print axioms Reach285.RecGraph.liftR_group
#print axioms Reach285.RecGraph.MixedTrace.left_group
#print axioms Reach285.RecGraph.MixedTrace.right_group
#print axioms Reach285.RecGraph.MixedClass.keepL
#print axioms Reach285.RecGraph.MixedClass.keepR
#print axioms Reach285.RecGraph.MixedTrace.enterL
#print axioms Reach285.RecGraph.MixedTrace.exitL
#print axioms Reach285.RecGraph.MixedTrace.enterB
#print axioms Reach285.RecGraph.MixedTrace.exitB
#print axioms Reach285.RecGraph.MixedTrace.enterR
#print axioms Reach285.RecGraph.MixedTrace.exitR

-- ReverseSuccess
#print axioms Reach285.RecGraph.lemma7_mixed

-- GraphCorrectness
#print axioms Reach285.RecGraph.coherent_singleton
#print axioms Reach285.RecGraph.good_singleton
#print axioms Reach285.RecGraph.decode_mixed
#print axioms Reach285.RecGraph.walk_to_mixed
#print axioms Reach285.RecGraph.lemma7_reverse
#print axioms Reach285.RecGraph.lemma7
#print axioms Reach285.RecGraph.input_graph_correct

-- RecursiveSamples
#print axioms Reach285.RecGraph.fullLaw_law
#print axioms Reach285.RecGraph.support_sum
#print axioms Reach285.RecGraph.dirCardPos
#print axioms Reach285.RecGraph.graphSamples_expectation
#print axioms Reach285.RecGraph.H0_pos
#print axioms Reach285.RecGraph.d0
#print axioms Reach285.RecGraph.r0
#print axioms Reach285.RecGraph.q0
#print axioms Reach285.RecGraph.F0

-- Schedule
#print axioms Reach285.Schedule.stopped_or_live
#print axioms Reach285.Schedule.not_stopped_live
#print axioms Reach285.Schedule.w_pos
#print axioms Reach285.Schedule.prefix_zero
#print axioms Reach285.Schedule.prefix_succ
#print axioms Reach285.Schedule.prefix_nonneg
#print axioms Reach285.Schedule.prefix_pos
#print axioms Reach285.Schedule.prefix_mono
#print axioms Reach285.Schedule.w_antitone_pow
#print axioms Reach285.Schedule.Z_pos
#print axioms Reach285.Schedule.exists_cut
#print axioms Reach285.Schedule.cut_le
#print axioms Reach285.Schedule.cut_ge
#print axioms Reach285.Schedule.cut_spec
#print axioms Reach285.Schedule.cut_min
#print axioms Reach285.Schedule.advance_antitone
#print axioms Reach285.Schedule.left_valid
#print axioms Reach285.Schedule.right_valid
#print axioms Reach285.Schedule.w_advance_le
#print axioms Reach285.Schedule.w_advance_gt
#print axioms Reach285.Schedule.prefix_advance
#print axioms Reach285.Schedule.left_shrink
#print axioms Reach285.Schedule.right_shrink
#print axioms Reach285.Schedule.lemma9_shrink
#print axioms Reach285.Schedule.root_valid
#print axioms Reach285.Schedule.root_Z
#print axioms Reach285.Schedule.live_Z_lower
#print axioms Reach285.Schedule.limit_succ
#print axioms Reach285.Schedule.root_limit
#print axioms Reach285.Schedule.branch_limits
#print axioms Reach285.Schedule.limit_final
#print axioms Reach285.Schedule.lemma9_stop

-- TreeNumerics
#print axioms Reach285.RecGraph.pow_two_mul
#print axioms Reach285.RecGraph.pow_two_double
#print axioms Reach285.RecGraph.mul_powers3
#print axioms Reach285.RecGraph.mul_powers2
#print axioms Reach285.RecGraph.denom_left
#print axioms Reach285.RecGraph.denom_right
#print axioms Reach285.RecGraph.parent_min
#print axioms Reach285.RecGraph.candidates_pos
#print axioms Reach285.RecGraph.fibre_slots
#print axioms Reach285.RecGraph.mul_cancel_bound
#print axioms Reach285.RecGraph.candidates_bound

-- RecursionTree
#print axioms Reach285.RecGraph.root_good
#print axioms Reach285.RecGraph.GoodNode.live_depth
#print axioms Reach285.RecGraph.GoodNode.left_loss
#print axioms Reach285.RecGraph.GoodNode.right_loss
#print axioms Reach285.RecGraph.GoodNode.left_good
#print axioms Reach285.RecGraph.GoodNode.right_good
#print axioms Reach285.RecGraph.GoodNode.W_lower
#print axioms Reach285.RecGraph.GoodNode.W_parent
#print axioms Reach285.RecGraph.GoodNode.W_26
#print axioms Reach285.RecGraph.GoodNode.base_eq
#print axioms Reach285.RecGraph.GoodNode.base_ge
#print axioms Reach285.RecGraph.GoodNode.left_budget
#print axioms Reach285.RecGraph.GoodNode.right_budget
#print axioms Reach285.RecGraph.GoodNode.left_exact
#print axioms Reach285.RecGraph.GoodNode.right_exact
#print axioms Reach285.RecGraph.Plan.good
#print axioms Reach285.RecGraph.Plan.depth_bound
#print axioms Reach285.RecGraph.Plan.fits
#print axioms Reach285.RecGraph.root_height
#print axioms Reach285.RecGraph.root_fits

-- ConcreteSamples
#print axioms Reach285.RecGraph.Plan.input_height
#print axioms Reach285.RecGraph.root_tree_height
#print axioms Reach285.RecGraph.nRoot_ge_two
#print axioms Reach285.RecGraph.root_vertex_bound
#print axioms Reach285.RecGraph.root_source_ne_sink
#print axioms Reach285.RecGraph.root_samples_expectation

-- PrefixNumerics
#print axioms Reach285.RecGraph.cast_pow_two
#print axioms Reach285.RecGraph.growth_bound_nat
#print axioms Reach285.RecGraph.growth_pos
#print axioms Reach285.RecGraph.growth_ge_one
#print axioms Reach285.RecGraph.count_cast_pos
#print axioms Reach285.RecGraph.d_cast_pos
#print axioms Reach285.RecGraph.F_cast_pos
#print axioms Reach285.RecGraph.growth_bound
#print axioms Reach285.RecGraph.growth_exponent
#print axioms Reach285.RecGraph.two_pow_mono
#print axioms Reach285.RecGraph.two_pow_pos
#print axioms Reach285.RecGraph.boundRatio_pos
#print axioms Reach285.RecGraph.boundRatio_succ
#print axioms Reach285.RecGraph.boundRatio_advance
#print axioms Reach285.RecGraph.Node.W_pos
#print axioms Reach285.RecGraph.GoodNode.W_lower_real
#print axioms Reach285.RecGraph.GoodNode.left_exact_real
#print axioms Reach285.RecGraph.GoodNode.right_exact_real
#print axioms Reach285.RecGraph.left_ratio
#print axioms Reach285.RecGraph.right_ratio_early
#print axioms Reach285.RecGraph.right_ratio_late
#print axioms Reach285.RecGraph.nat_le_pow_two
#print axioms Reach285.RecGraph.short_width_bound
#print axioms Reach285.RecGraph.additive_bound
#print axioms Reach285.RecGraph.root_info_ok
#print axioms Reach285.RecGraph.prefix_left
#print axioms Reach285.RecGraph.prefix_right

-- LeafNumerics
#print axioms Reach285.RecGraph.Plan.all_prefixes
#print axioms Reach285.RecGraph.root_all_prefixes
#print axioms Reach285.RecGraph.boundRatio_upper
#print axioms Reach285.RecGraph.boundRatio_stopped
#print axioms Reach285.RecGraph.last_before_bound
#print axioms Reach285.RecGraph.last_round_bound
#print axioms Reach285.RecGraph.width_poly
#print axioms Reach285.RecGraph.prelude_bound
#print axioms Reach285.RecGraph.GoodNode.W_32
#print axioms Reach285.RecGraph.GoodNode.base_lower
#print axioms Reach285.RecGraph.GoodNode.base_pos
#print axioms Reach285.RecGraph.leaf_prefix_ratio
#print axioms Reach285.RecGraph.leaf_last_ratio
#print axioms Reach285.RecGraph.leaf_error_bound

-- RelabelHardness
#print axioms Reach285.RecGraph.mixture_reindex
#print axioms Reach285.RecGraph.info_reindex
#print axioms Reach285.RecGraph.relabel_budget
#print axioms Reach285.RecGraph.relabel_obs
#print axioms Reach285.RecGraph.relabel_Hu
#print axioms Reach285.RecGraph.Hu_error_mono

-- TreeHardness
#print axioms Reach285.RecGraph.group_card0
#print axioms Reach285.RecGraph.Ainfo_eq
#print axioms Reach285.RecGraph.Binfo_eq
#print axioms Reach285.RecGraph.mesh_pos
#print axioms Reach285.RecGraph.leafError_pos
#print axioms Reach285.RecGraph.errorBudget_nonneg
#print axioms Reach285.RecGraph.errorBudget_leaf
#print axioms Reach285.RecGraph.Plan.leaf_hu
#print axioms Reach285.RecGraph.family_fork_Hu
#print axioms Reach285.RecGraph.fork_Hu
#print axioms Reach285.RecGraph.Plan.hu
#print axioms Reach285.RecGraph.root_Hu
#print axioms Reach285.RecGraph.errorBudget_closed
#print axioms Reach285.RecGraph.errorBudget_upper

-- RootError
#print axioms Reach285.RecGraph.mesh_eq
#print axioms Reach285.RecGraph.three_pow_bound
#print axioms Reach285.RecGraph.scaled_error
#print axioms Reach285.RecGraph.leaf_scaled
#print axioms Reach285.RecGraph.mesh_scaled
#print axioms Reach285.RecGraph.root_error_small
#print axioms Reach285.RecGraph.root_Hu_small

-- AlternatingEmbed
#print axioms Reach285.AltEmbed.readCut_encode
#print axioms Reach285.AltEmbed.readWord_encode
#print axioms Reach285.AltEmbed.prevWord_encode
#print axioms Reach285.AltEmbed.send_code
#print axioms Reach285.AltEmbed.rounds_trace
#print axioms Reach285.AltEmbed.decode_encode
#print axioms Reach285.AltEmbed.decode_trace

-- DeterministicLaw
#print axioms Reach285.Deterministic.atom_law
#print axioms Reach285.Deterministic.push_atom
#print axioms Reach285.Deterministic.atom_pair
#print axioms Reach285.Deterministic.rectLaw_atom
#print axioms Reach285.Deterministic.identity_run
#print axioms Reach285.Deterministic.unit_law
#print axioms Reach285.Deterministic.push_tagged_snd
#print axioms Reach285.Deterministic.law_unit

-- EmbedBudget
#print axioms Reach285.AltEmbed.fullKernel_law
#print axioms Reach285.AltEmbed.budget_prefix
#print axioms Reach285.AltEmbed.hist_zero_card
#print axioms Reach285.AltEmbed.budget_zero
#print axioms Reach285.AltEmbed.decode_obs
#print axioms Reach285.AltEmbed.alternating_bound

-- GraphHardPair
#print axioms Reach285.RecGraph.graph_traceLaw
#print axioms Reach285.RecGraph.graph_hardPair

-- FinalProof
#print axioms Reach285.RecGraph.root_hardPair
#print axioms Reach285.RecGraph.hardAt_root
#print axioms Reach285.v7Root
#print axioms solution
