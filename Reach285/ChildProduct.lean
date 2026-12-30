import Reach285.HardnessProperty
import Reach285.Independent

/-! Split off exactly one coordinate of a finite independent product.
The other coordinates, and *only* those coordinates, can be sampled by
a private decoder. No division by the mass of the external child is
needed, including on null input atoms. -/
namespace Reach285
noncomputable section

namespace ChildProduct
open Independent

variable {ι A Y : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype Y]

abbrev Others (ι : Type) (i : ι) (A : Type) := {j : ι // j ≠ i} → A

def merge (i : ι) (a : A) (w : Others ι i A) : ι → A :=
  (Equiv.funSplitAt i A).symm (a,w)

omit [Fintype ι] [Fintype A] in
theorem merge_self (i : ι) (a : A) (w : Others ι i A) : merge i a w i = a := by
  exact congrArg Prod.fst ((Equiv.funSplitAt i A).apply_symm_apply (a,w))

omit [Fintype ι] [Fintype A] in
theorem merge_other (i : ι) (a : A) (w : Others ι i A) (j : {j // j ≠ i}) :
    merge i a w j.1 = w j := by
  exact congrFun (congrArg Prod.snd ((Equiv.funSplitAt i A).apply_symm_apply (a,w))) j

omit [Fintype ι] [Fintype A] in
theorem merge_split (i : ι) (x : ι → A) : merge i (x i) (fun j => x j.1) = x :=
  (Equiv.funSplitAt i A).symm_apply_apply x

def restMass (μ : ι → A → ℝ) (i : ι) (w : Others ι i A) : ℝ :=
  ∏ j : {j : ι // j ≠ i}, μ j.1 (w j)

theorem restMass_law {μ : ι → A → ℝ} (hμ : ∀ j, IsLaw (μ j)) (i : ι) :
    IsLaw (restMass μ i) := by
  constructor
  · exact fun w => Finset.prod_nonneg fun j _ => (hμ j.1).nonneg (w j)
  · unfold restMass
    rw [← Fintype.prod_sum]
    simp only [(hμ _).mass, Finset.prod_const_one]

omit [Fintype A] in
theorem prodMass_split (μ : ι → A → ℝ) (i : ι) (x : ι → A) :
    prodMass μ x = μ i (x i) * restMass μ i (fun j => x j.1) := by
  unfold prodMass restMass
  rw [← Finset.prod_erase_mul Finset.univ (fun j => μ j (x j)) (Finset.mem_univ i)]
  rw [mul_comm]
  congr 1
  exact Finset.prod_subtype (Finset.univ.erase i) (by simp) _

omit [Fintype A] in
theorem prodMass_merge (μ : ι → A → ℝ) (i : ι) (a : A) (w : Others ι i A) :
    prodMass μ (merge i a w) = μ i a * restMass μ i w := by
  rw [prodMass_split μ i,merge_self]
  simp only [restMass,merge_other]

/-- Reindex a product expectation by the chosen coordinate and the others. -/
theorem split_expect (μ : ι → A → ℝ) (i : ι) (f : (ι → A) → ℝ) :
    ∑ x, prodMass μ x * f x =
      ∑ a, μ i a * (∑ w, restMass μ i w * f (merge i a w)) := by
  rw [← Equiv.sum_comp (Equiv.funSplitAt i A).symm]
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun w _ => ?_
  change prodMass μ (merge i a w) * f (merge i a w) = _
  rw [prodMass_merge,mul_assoc]

/-- The channel induced by putting an external input in the chosen
coordinate and sampling the other coordinates. Defined on every input,
including a coordinate value with zero marginal probability. -/
def insertedChannel (μ : ι → A → ℝ) (K : (ι → A) → Y → ℝ) (i : ι) (a : A) (y : Y) : ℝ :=
  ∑ w, restMass μ i w * K (merge i a w) y

theorem insertedChannel_law {μ : ι → A → ℝ} (hμ : ∀ j, IsLaw (μ j))
    {K : (ι → A) → Y → ℝ} (hK : ∀ x, IsLaw (K x)) (i : ι) (a : A) :
    IsLaw (insertedChannel μ K i a) := by
  exact ⟨fun y => Finset.sum_nonneg fun w _ =>
    mul_nonneg ((restMass_law hμ i).nonneg w) ((hK _).nonneg y),
    mixture_sum _ _ (restMass_law hμ i).mass (fun w => (hK _).mass)⟩

variable [DecidableEq A]

omit [Fintype Y] in
theorem inserted_marg (μ : ι → A → ℝ) (K : (ι → A) → Y → ℝ) (i : ι) (a : A) (y : Y) :
    marg (fun x => prodMass μ x * K x y) i a = μ i a * insertedChannel μ K i a y := by
  classical
  unfold marg
  rw [Finset.sum_filter]
  simp only [← mul_ite_zero]
  rw [split_expect μ i]
  simp only [merge_self, mul_ite_zero, Finset.sum_ite_irrel]
  -- extract the unique chosen coordinate
  simp [insertedChannel]

omit [Fintype Y] [DecidableEq A] in
theorem inserted_mix (μ : ι → A → ℝ) (K : (ι → A) → Y → ℝ) (i : ι) :
    mixture (μ i) (insertedChannel μ K i) = mixture (prodMass μ) K := by
  funext y
  exact (split_expect μ i (fun x => K x y)).symm

/-- The channel from actual local sampling has exactly the information of
the earlier coordLaw (defined by division and zero on null rows). -/
theorem inserted_info (μ : ι → A → ℝ) (K : (ι → A) → Y → ℝ) (i : ι) :
    infoBits (μ i) (insertedChannel μ K i) = infoBits (μ i) (coordLaw μ K i) := by
  unfold infoBits
  rw [inserted_mix,coordLaw_output]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : μ i a = 0
  · simp [h]
  · have hk : insertedChannel μ K i a = coordLaw μ K i a := by
      funext y
      apply mul_left_cancel₀ h
      exact (inserted_marg μ K i a y).symm.trans (coordLaw_mul (A := fun _ : ι => A) μ K i a y).symm
    rw [hk]

variable {V : Type} [Fintype V]

def productJoint (ν : V → ℝ) (μ : V → ι → A → ℝ) (K : V → (ι → A) → Y → ℝ) :
    (ι → A) × V × Y → ℝ :=
  fun t => ν t.2.1 * (prodMass (μ t.2.1) t.1 * K t.2.1 t.1 t.2.2)

def coordinateJoint (p : (ι → A) × V × Y → ℝ) (i : ι) :
    A × V × Y → ℝ :=
  fun t => marg (fun x => p (x,t.2.1,t.2.2)) i t.1

omit [Fintype Y] [Fintype V] in
theorem coordinateJoint_eq (ν : V → ℝ) (μ : V → ι → A → ℝ)
    (K : V → (ι → A) → Y → ℝ) (i : ι) :
    coordinateJoint (productJoint ν μ K) i =
      fun t => ν t.2.1 * (μ t.2.1 i t.1 * insertedChannel (μ t.2.1) (K t.2.1) i t.1 t.2.2) := by
  funext t
  simp only [coordinateJoint,productJoint,marg]
  rw [← Finset.mul_sum]
  exact congrArg (ν t.2.1 * ·) (inserted_marg (μ t.2.1) (K t.2.1) i t.1 t.2.2)

theorem coordinate_info_sum (ν : V → ℝ) (μ : V → ι → A → ℝ)
    (K : V → (ι → A) → Y → ℝ)
    (hν : ∀ v, 0 ≤ ν v) (hμ : ∀ v i, IsLaw (μ v i)) (hK : ∀ v x, IsLaw (K v x)) :
    ∑ i, jointCondInfo (coordinateJoint (productJoint ν μ K) i) ≤
      jointCondInfo (productJoint ν μ K) := by
  have hc (i : ι) : jointCondInfo (coordinateJoint (productJoint ν μ K) i) =
      condInfoBits ν (fun v => μ v i) (fun v => insertedChannel (μ v) (K v) i) := by
    rw [coordinateJoint_eq]
    exact jointCondInfo_kernel (U := A) (V := V) (W := Y) ν (fun v => μ v i)
      (fun v => insertedChannel (μ v) (K v) i) hν (fun v => hμ v i)
      (fun v a => insertedChannel_law (hμ v) (hK v) i a)
  have hwhole : jointCondInfo (productJoint ν μ K) =
      condInfoBits ν (fun v => prodMass (μ v)) K :=
    jointCondInfo_kernel ν (fun v => prodMass (μ v)) K hν
      (fun v => ⟨prodMass_nonneg _ (fun i => (hμ v i).nonneg),
        prodMass_sum _ (fun i => (hμ v i).mass)⟩) hK
  rw [hwhole]
  simp only [hc]
  have he (i : ι) : condInfoBits ν (fun v => μ v i)
      (fun v => insertedChannel (μ v) (K v) i) =
      condInfoBits ν (fun v => μ v i) (fun v => coordLaw (μ v) (K v) i) := by
    simp only [condInfoBits,inserted_info]
  simp_rw [he]
  exact sum_condInfoBits_le (A := fun _ : ι => A) ν μ K hν (fun v i => (hμ v i).nonneg)
    (fun v x => (hK v x).nonneg)

theorem coordinate_info_average (ν : V → ℝ) (μ : V → ι → A → ℝ)
    (K : V → (ι → A) → Y → ℝ)
    (hν : ∀ v, 0 ≤ ν v) (hμ : ∀ v i, IsLaw (μ v i)) (hK : ∀ v x, IsLaw (K v x))
    {M : ℝ} (hM : jointCondInfo (productJoint ν μ K) ≤ M) :
    (∑ i, jointCondInfo (coordinateJoint (productJoint ν μ K) i)) / Fintype.card ι ≤
      M / Fintype.card ι :=
  div_le_div_of_nonneg_right ((coordinate_info_sum ν μ K hν hμ hK).trans hM) (by positivity)

end ChildProduct

end
end Reach285
