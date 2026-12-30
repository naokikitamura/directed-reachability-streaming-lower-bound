import Reach285.OrFamily

/-! Information accounting for the selector/checker composition in v7
pp.8–9. In the zero experiment the central inputs are independent of the
selector inputs given the analyst's context. These lemmas concern the
whole record, not its conditional law given an old transcript. -/
namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling

namespace SelectBudget
variable {V Y C T : Type} [Fintype V] [Fintype Y] [Fintype C] [Fintype T]

/-- Chain rule for two independent input blocks in each fixed context.
The second term uses the full first input in the analyst's conditioning. -/
theorem blocks_chain (ν : V → ℝ) (a : V → Y → ℝ) (b : V → C → ℝ)
    (K : V → Y × C → T → ℝ) (_hν : ∀ v, 0 ≤ ν v)
    (ha : ∀ v, IsLaw (a v)) (hb : ∀ v, IsLaw (b v))
    (hK : ∀ v x, IsLaw (K v x)) :
    condInfoBits ν (fun v (x : Y × C) => a v x.1 * b v x.2) K =
      condInfoBits ν a (fun v y => mixture (b v) (fun c => K v (y,c))) +
      condInfoBits (fun t : V × Y => ν t.1 * a t.1 t.2) (fun t => b t.1)
        (fun t c => K t.1 (t.2,c)) := by
  unfold condInfoBits
  have he (v : V) := infoBits_chain (a v) (fun _ : Y => b v) (fun y c => K v (y,c))
    (ha v).nonneg (fun _ => (hb v).nonneg) (fun y c => (hK v (y,c)).nonneg)
  simp_rw [he, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [condInfoBits,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

/-- In particular, privately mixing the auxiliary block cannot increase
the information about the remaining block. -/
theorem marginal_budget (ν : V → ℝ) (a : V → Y → ℝ) (b : V → C → ℝ)
    (K : V → Y × C → T → ℝ) (hν : ∀ v, 0 ≤ ν v)
    (ha : ∀ v, IsLaw (a v)) (hb : ∀ v, IsLaw (b v))
    (hK : ∀ v x, IsLaw (K v x)) :
    condInfoBits ν a (fun v y => mixture (b v) (fun c => K v (y,c))) ≤
      condInfoBits ν (fun v (x : Y × C) => a v x.1 * b v x.2) K := by
  rw [blocks_chain ν a b K hν ha hb hK]
  apply le_add_of_nonneg_right
  unfold condInfoBits
  exact Finset.sum_nonneg fun t _ =>
    mul_nonneg (mul_nonneg (hν t.1) ((ha t.1).nonneg t.2))
      ((hb t.1).info_nonneg (fun c => hK t.1 (t.2,c)))

/-- The A-side comparison may reveal the entire independent central
block in its public randomness. The remaining conditional information
still fits in the original joint information budget. -/
theorem revealed_budget (ν : V → ℝ) (a : V → Y → ℝ) (b : V → C → ℝ)
    (K : V → Y × C → T → ℝ) (hν : ∀ v, 0 ≤ ν v)
    (ha : ∀ v, IsLaw (a v)) (hb : ∀ v, IsLaw (b v))
    (hK : ∀ v x, IsLaw (K v x)) :
    condInfoBits (fun t : V × Y => ν t.1 * a t.1 t.2) (fun t => b t.1)
      (fun t c => K t.1 (t.2,c)) ≤
      condInfoBits ν (fun v (x : Y × C) => a v x.1 * b v x.2) K := by
  rw [blocks_chain ν a b K hν ha hb hK]
  apply le_add_of_nonneg_left
  unfold condInfoBits
  exact Finset.sum_nonneg fun v _ =>
    mul_nonneg (hν v) ((ha v).info_nonneg (fun y => (hb v).mix (fun c => hK v (y,c))))

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]

/-- The early comparison on A can omit the already active coordinate.
Keeping a uniformly selected index (including indices producing a
constant trace) gives a divisor equal to the whole index-set size. -/
theorem subset_info_sum (ν : V → ℝ) (μ : V → ι → D → ℝ)
    (K : V → (ι → D) → T → ℝ) (hν : ∀ v, 0 ≤ ν v) (hμ : ∀ v i, IsLaw (μ v i))
    (hK : ∀ v x, IsLaw (K v x)) (s : Finset ι) :
    ∑ i ∈ s, jointCondInfo (coordinateJoint (productJoint ν μ K) i) ≤
      jointCondInfo (productJoint ν μ K) := by
  apply le_trans _ (coordinate_info_sum ν μ K hν hμ hK)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
  intro i _ _
  apply jointCondInfo_nonneg
  rw [coordinateJoint_eq]
  exact fun t => mul_nonneg (hν t.2.1) (mul_nonneg ((hμ t.2.1 i).nonneg t.1)
    ((insertedChannel_law (hμ t.2.1) (hK t.2.1) i t.1).nonneg t.2.2))

/-- Early B-side average: use all d*t positions, after independently
mixing the selector array inside the channel (never revealing it). -/
theorem early_budget (ν : V → ℝ) (μ : V → ι → D → ℝ) (a : V → Y → ℝ)
    (K : V → (ι → D) × Y → T → ℝ) (hν : ∀ v, 0 ≤ ν v)
    (hμ : ∀ v i, IsLaw (μ v i)) (ha : ∀ v, IsLaw (a v))
    (hK : ∀ v x, IsLaw (K v x)) {M : ℝ}
    (hM : condInfoBits ν (fun v (x : (ι → D) × Y) => prodMass (μ v) x.1 * a v x.2) K ≤ M) :
    (∑ i, jointCondInfo (coordinateJoint
      (productJoint ν μ (fun v x => mixture (a v) (fun y => K v (x,y)))) i)) /
      Fintype.card ι ≤ M / Fintype.card ι := by
  let L := fun v x => mixture (a v) (fun y => K v (x,y))
  have hL (v : V) (x : ι → D) : IsLaw (L v x) := (ha v).mix (fun y => hK v (x,y))
  apply coordinate_info_average ν μ L hν hμ hL
  unfold productJoint
  rw [jointCondInfo_kernel ν (fun v => prodMass (μ v)) L hν
    (fun v => prodLaw (hμ v)) hL]
  exact (marginal_budget ν (fun v => prodMass (μ v)) a K hν
    (fun v => prodLaw (hμ v)) ha hK).trans hM

/-- Omission of an already active selector may depend on the context.
The index is still sampled over the entire index set: the omitted term
is zero, not a resampling of the index. -/
theorem except_budget (ν : V → ℝ) (μ : V → ι → D → ℝ)
    (K : V → (ι → D) → T → ℝ) (hν : ∀ v, 0 ≤ ν v)
    (hμ : ∀ v i, IsLaw (μ v i)) (hK : ∀ v x, IsLaw (K v x))
    (bad : V → ι) {M : ℝ}
    (hM : condInfoBits ν (fun v => prodMass (μ v)) K ≤ M) :
    (∑ i, ∑ v, ν v * (if i = bad v then 0 else
      infoBits (μ v i) (insertedChannel (μ v) (K v) i))) / Fintype.card ι ≤
      M / Fintype.card ι := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply le_trans _ hM
  unfold condInfoBits
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hν v)
  calc
    _ ≤ ∑ i, infoBits (μ v i) (insertedChannel (μ v) (K v) i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      split
      · exact (hμ v i).info_nonneg (insertedChannel_law (hμ v) (hK v) i)
      · rfl
    _ ≤ _ := by
      simp only [inserted_info]
      exact sum_infoBits_le (A := fun _ : ι => D) _ _
        (fun i => (hμ v i).nonneg) (fun x => (hK v x).nonneg)


variable {G H W J : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype W] [Fintype J]

/-- Late B-side accounting: after correction only the t entries of the
fixed, true group may be used in the average. Crucially the product
prior is used for the entire record (T,D,Z,J), not after revealing T. -/
theorem late_budget (ν : V → ℝ) (μ : V → G × H → D → ℝ)
    (K : V → (G × H → D) → T × Bool × W × J → ℝ)
    (hν : IsLaw ν) (hμ : ∀ v i, IsLaw (μ v i)) (hK : ∀ v x, IsLaw (K v x))
    (g : G)
    {truePrefix : (G × H → D) × V × T × W → ℝ}
    (ht : IsLaw truePrefix)
    (hp : IsLaw (productJoint ν μ K))
    (hdom : ∀ u, simSlice (productJoint ν μ K) true u ≤ JointInfo.condThird truePrefix u)
    (pad : V × T → W)
    (hpad : ∀ u v w, w ≠ pad v → simSlice (productJoint ν μ K) false (u,v,w) = 0)
    {w : Nat} (hw : Fintype.card J ≤ 2^w) {Mc Mj : ℝ}
    (hMc : jointCondInfo (JointInfo.dropLast (productJoint ν μ K)) ≤ Mc)
    (hMj : jointCondInfo truePrefix ≤ Mj) (hmono : Mc ≤ Mj) :
    (∑ x : H, jointCondInfo (coordinateJoint (productJoint ν μ K) (g,x))) /
      Fintype.card H ≤ (2 * Mj + ((w : ℝ) + 1) + 1) / Fintype.card H := by
  let f : H ↪ G × H := ⟨fun x => (g,x),fun _ _ h => congrArg Prod.snd h⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ = ∑ i ∈ Finset.univ.map f, jointCondInfo (coordinateJoint (productJoint ν μ K) i) := by
      rw [Finset.sum_map]
      rfl
    _ ≤ jointCondInfo (productJoint ν μ K) :=
      subset_info_sum ν μ K hν.nonneg hμ hK _
    _ ≤ _ := correction_information_budget hp ht hdom pad hpad hw hMc hMj hmono

/-- Direct sum over just the true group, which can itself depend on the
analyst's context. Every fixed context uses the original independent
prior, before any communication. -/
theorem chosen_group_budget (ν : V → ℝ) (μ : V → G × H → D → ℝ)
    (K : V → (G × H → D) → T → ℝ)
    (hν : ∀ v, 0 ≤ ν v) (hμ : ∀ v i, IsLaw (μ v i)) (hK : ∀ v x, IsLaw (K v x))
    (g : V → G) :
    (∑ x : H, condInfoBits ν (fun v => μ v (g v,x))
      (fun v => insertedChannel (μ v) (K v) (g v,x))) ≤
      jointCondInfo (productJoint ν μ K) := by
  unfold productJoint
  rw [jointCondInfo_kernel ν (fun v => prodMass (μ v)) K hν
    (fun v => prodLaw (hμ v)) hK]
  unfold condInfoBits
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hν v)
  let f : H ↪ G × H := ⟨fun x => (g v,x),fun _ _ h => congrArg Prod.snd h⟩
  calc
    _ = ∑ i ∈ Finset.univ.map f, infoBits (μ v i) (insertedChannel (μ v) (K v) i) := by
      rw [Finset.sum_map]
      rfl
    _ ≤ ∑ i, infoBits (μ v i) (insertedChannel (μ v) (K v) i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      exact fun i _ _ => (hμ v i).info_nonneg (insertedChannel_law (hμ v) (hK v) i)
    _ ≤ _ := by
      simp only [inserted_info]
      exact sum_infoBits_le (A := fun _ : G × H => D) _ _
        (fun i => (hμ v i).nonneg) (fun x => (hK v x).nonneg)

/-- Equation (2), late side, at the information-law level. The selected
group is allowed to depend on F without requiring all groups to use the
same conditional transcript after the correction. -/
theorem late_chosen_group_budget (ν : V → ℝ) (μ : V → G × H → D → ℝ)
    (K : V → (G × H → D) → T × Bool × W × J → ℝ)
    (hν : IsLaw ν) (hμ : ∀ v i, IsLaw (μ v i)) (hK : ∀ v x, IsLaw (K v x))
    (g : V → G)
    {truePrefix : (G × H → D) × V × T × W → ℝ}
    (ht : IsLaw truePrefix)
    (hp : IsLaw (productJoint ν μ K))
    (hdom : ∀ u, simSlice (productJoint ν μ K) true u ≤ JointInfo.condThird truePrefix u)
    (pad : V × T → W)
    (hpad : ∀ u v w, w ≠ pad v → simSlice (productJoint ν μ K) false (u,v,w) = 0)
    {w : Nat} (hw : Fintype.card J ≤ 2^w) {Mc Mj : ℝ}
    (hMc : jointCondInfo (JointInfo.dropLast (productJoint ν μ K)) ≤ Mc)
    (hMj : jointCondInfo truePrefix ≤ Mj) (hmono : Mc ≤ Mj) :
    (∑ x : H, condInfoBits ν (fun v => μ v (g v,x))
      (fun v => insertedChannel (μ v) (K v) (g v,x))) /
      Fintype.card H ≤ (2 * Mj + ((w : ℝ) + 1) + 1) / Fintype.card H :=
  div_le_div_of_nonneg_right
    ((chosen_group_budget ν μ K hν.nonneg hμ hK g).trans
      (correction_information_budget hp ht hdom pad hpad hw hMc hMj hmono)) (by positivity)

end SelectBudget
end
end Reach285
