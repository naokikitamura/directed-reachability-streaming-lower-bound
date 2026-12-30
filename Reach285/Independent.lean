import Reach285.InfoChain

/-! The direct-sum inequality for a finite family of independent coordinates.
    The proof uses posterior relative entropy and a comparison with the product
    of posterior marginals. All statements include zero-mass atoms. -/
namespace Reach285
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

def posterior (μ : X → ℝ) (K : X → Y → ℝ) (y : Y) (x : X) : ℝ :=
  μ x * K x y / mixture μ K y

omit [Fintype Y] in
theorem posterior_sum (μ : X → ℝ) (K : X → Y → ℝ) {y : Y} (h : 0 < mixture μ K y) :
    ∑ x, posterior μ K y x = 1 := by
  simp only [posterior, ← Finset.sum_div]
  exact div_self h.ne'

theorem infoBits_posterior (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) :
    infoBits μ K = ∑ y, mixture μ K y * klBits (posterior μ K y) μ := by
  simp only [infoBits, klBits, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl ?_
  intro x _
  rcases (hμ x).eq_or_lt with hx | hx
  · simp [posterior, ← hx]
  rcases (hK x y).eq_or_lt with hy | hy
  · simp [posterior, ← hy]
  have hm := mixture_pos μ K hμ hK hx hy
  have he : posterior μ K y x / μ x = K x y / mixture μ K y := by
    rw [posterior, div_right_comm, mul_div_cancel_left₀ _ hx.ne']
  rw [he, ← mul_assoc, ← mul_assoc, posterior, mul_div_cancel₀ _ hm.ne']

namespace Independent

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

def prodMass (μ : ∀ i, A i → ℝ) (x : ∀ i, A i) : ℝ := ∏ i, μ i (x i)

def marg (p : (∀ i, A i) → ℝ) (i : ι) (a : A i) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => x i = a), p x

omit [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem prodMass_nonneg (μ : ∀ i, A i → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (x : ∀ i, A i) :
    0 ≤ prodMass μ x := Finset.prod_nonneg fun i _ => hμ i _

omit [∀ i, DecidableEq (A i)] in
theorem prodMass_sum (μ : ∀ i, A i → ℝ) (hμ1 : ∀ i, ∑ a, μ i a = 1) :
    ∑ x, prodMass μ x = 1 := by
  unfold prodMass
  rw [← Fintype.prod_sum μ]
  simp [hμ1]

theorem marg_pos (p : (∀ i, A i) → ℝ) (hp : ∀ x, 0 ≤ p x) {x : ∀ i, A i}
    (hx : 0 < p x) (i : ι) : 0 < marg p i (x i) := by
  exact (Finset.sum_pos_iff_of_nonneg (fun z _ => hp z)).mpr
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hx⟩

theorem marg_mean (p : (∀ i, A i) → ℝ) (i : ι) (f : A i → ℝ) :
    ∑ a, marg p i a * f a = ∑ x, p x * f (x i) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun x => x i) (fun x => p x * f (x i))]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [marg, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

theorem marg_sum (p : (∀ i, A i) → ℝ) (i : ι) : ∑ a, marg p i a = ∑ x, p x := by
  simpa only [mul_one] using marg_mean p i (fun _ => 1)

theorem klBits_prod_decomp (p : (∀ i, A i) → ℝ) (μ : ∀ i, A i → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∀ x, 0 < p x → ∀ i, 0 < μ i (x i)) :
    klBits p (prodMass μ) = klBits p (prodMass (marg p)) +
      ∑ i, klBits (marg p i) (μ i) := by
  simp only [klBits, ← Finset.sum_div, ← add_div]
  have hm (i : ι) : ∑ a, marg p i a * Real.log (marg p i a / μ i a) =
      ∑ x, p x * Real.log (marg p i (x i) / μ i (x i)) :=
    marg_mean p i (fun a => Real.log (marg p i a / μ i a))
  simp only [hm]
  rw [Finset.sum_comm (f := fun i x => p x * Real.log (marg p i (x i) / μ i (x i))),
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro x _
  rcases (hp x).eq_or_lt with hx | hx
  · simp [← hx]
  have hu := hs x hx
  have hv := marg_pos p hp hx
  have pu : 0 < prodMass μ x := Finset.prod_pos fun i _ => hu i
  have pv : 0 < prodMass (marg p) x := Finset.prod_pos fun i _ => hv i
  rw [← Finset.mul_sum, ← mul_add, Real.log_div hx.ne' pu.ne', Real.log_div hx.ne' pv.ne',
    prodMass, prodMass, Real.log_prod (fun i _ => (hu i).ne'),
    Real.log_prod (fun i _ => (hv i).ne')]
  simp only [fun i => Real.log_div (hv i).ne' (hu i).ne', Finset.sum_sub_distrib]
  ring

theorem klBits_prod_ge_sum (p : (∀ i, A i) → ℝ) (μ : ∀ i, A i → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hs : ∀ x, 0 < p x → ∀ i, 0 < μ i (x i)) :
    ∑ i, klBits (marg p i) (μ i) ≤ klBits p (prodMass μ) := by
  rw [klBits_prod_decomp p μ hp hs]
  apply le_add_of_nonneg_left
  apply klBits_nonneg _ _ hp (prodMass_nonneg _ (fun _ _ => Finset.sum_nonneg fun x _ => hp x))
    hp1 (prodMass_sum _ (fun i => (marg_sum p i).trans hp1))
  exact fun x hx => Finset.prod_pos fun i _ => marg_pos p hp hx i

/-- Marginal transcript channel conditional on one coordinate. Its row is set
    to zero on null atoms. Only the values on support enter the information. -/
def coordLaw (μ : ∀ i, A i → ℝ) (K : (∀ i, A i) → Y → ℝ) (i : ι) (a : A i) (y : Y) : ℝ :=
  marg (fun x => prodMass μ x * K x y) i a / μ i a

omit [Fintype Y] in
theorem coordLaw_mul (μ : ∀ i, A i → ℝ) (K : (∀ i, A i) → Y → ℝ)
    (i : ι) (a : A i) (y : Y) :
    μ i a * coordLaw μ K i a y = marg (fun x => prodMass μ x * K x y) i a := by
  unfold coordLaw
  by_cases h : μ i a = 0
  · rw [h, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    have hz : prodMass μ x = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [(Finset.mem_filter.mp hx).2, h])
    rw [hz, zero_mul]
  exact mul_div_cancel₀ _ h

omit [Fintype Y] in
theorem coordLaw_output (μ : ∀ i, A i → ℝ) (K : (∀ i, A i) → Y → ℝ)
    (i : ι) : mixture (μ i) (coordLaw μ K i) = mixture (prodMass μ) K := by
  funext y
  simp only [mixture, coordLaw_mul, marg_sum]

omit [Fintype Y] in
theorem coordLaw_posterior (μ : ∀ i, A i → ℝ) (K : (∀ i, A i) → Y → ℝ)
    (i : ι) (y : Y) :
    posterior (μ i) (coordLaw μ K i) y = marg (posterior (prodMass μ) K y) i := by
  funext a
  simp only [posterior, coordLaw_output, coordLaw_mul, marg, ← Finset.sum_div]

omit [Fintype Y] in
theorem coordLaw_nonneg (μ : ∀ i, A i → ℝ) (K : (∀ i, A i) → Y → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hK : ∀ x y, 0 ≤ K x y) (i : ι) (a : A i) (y : Y) :
    0 ≤ coordLaw μ K i a y :=
  div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (prodMass_nonneg μ hμ x) (hK x y))
    (hμ i a)

/-- Superadditivity for all coordinates of an arbitrary finite product.
    The observed transcript has the same law in each summand. -/
theorem sum_infoBits_le (μ : ∀ i, A i → ℝ) (K : (∀ i, A i) → Y → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hK : ∀ x y, 0 ≤ K x y) :
    ∑ i, infoBits (μ i) (coordLaw μ K i) ≤ infoBits (prodMass μ) K := by
  have hpost (i : ι) := infoBits_posterior _ _ (hμ i) (coordLaw_nonneg μ K hμ hK i)
  have hp := prodMass_nonneg μ hμ
  rw [infoBits_posterior _ _ hp hK]
  simp only [hpost, coordLaw_output, coordLaw_posterior]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum ?_
  intro y _
  rw [← Finset.mul_sum]
  rcases (mixture_nonneg _ _ hp hK y).eq_or_lt with hy | hy
  · simp [← hy]
  apply mul_le_mul_of_nonneg_left _ hy.le
  apply klBits_prod_ge_sum _ _ (fun x => div_nonneg (mul_nonneg (hp x) (hK x y)) hy.le)
    (posterior_sum _ _ hy)
  intro x hx i
  rcases (hμ i (x i)).eq_or_lt with hi | hi
  · have hz : prodMass μ x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi.symm
    simp [hz] at hx
  exact hi

/-- Conditional version: independence is required for each fixed context,
    with no conditioning on the other realized coordinates on the left. -/
theorem sum_condInfoBits_le {Θ : Type} [Fintype Θ] (ν : Θ → ℝ)
    (μ : Θ → ∀ i, A i → ℝ) (K : Θ → (∀ i, A i) → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hμ : ∀ t i a, 0 ≤ μ t i a) (hK : ∀ t x y, 0 ≤ K t x y) :
    ∑ i, condInfoBits ν (fun t => μ t i) (fun t => coordLaw (μ t) (K t) i) ≤
      condInfoBits ν (fun t => prodMass (μ t)) K := by
  unfold condInfoBits
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum ?_
  intro t _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_infoBits_le _ _ (hμ t) (hK t)) (hν t)

theorem prodMass_marg (μ : ∀ i, A i → ℝ) (hμ1 : ∀ i, ∑ a, μ i a = 1)
    (i : ι) (a : A i) : marg (prodMass μ) i a = μ i a := by
  let g := Function.update μ i (fun b => if b = a then μ i b else 0)
  have he (x : ∀ j, A j) : (if x i = a then prodMass μ x else 0) = ∏ j, g j (x j) := by
    by_cases hx : x i = a
    · rw [if_pos hx]
      refine Finset.prod_congr rfl ?_
      intro j _
      by_cases hj : j = i
      · subst j
        simp [g, hx]
      · simp [g, hj]
    · rw [if_neg hx]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [g, hx])).symm
  rw [marg, Finset.sum_filter]
  simp only [he]
  rw [← Fintype.prod_sum g, Finset.prod_eq_single i]
  · simp [g]
  · intro j _ hj
    simp [g, hj, hμ1]
  · simp

theorem coordLaw_sum (μ : ∀ i, A i → ℝ) (K : (∀ i, A i) → Y → ℝ)
    (hμ1 : ∀ i, ∑ a, μ i a = 1) (hK1 : ∀ x, ∑ y, K x y = 1)
    {i : ι} {a : A i} (ha : 0 < μ i a) : ∑ y, coordLaw μ K i a y = 1 := by
  simp only [coordLaw, marg, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hK1, mul_one]
  exact (div_eq_iff ha.ne').mpr (by rw [one_mul]; exact prodMass_marg μ hμ1 i a)

/-- A w-bit transcript has at most w bits of total coordinate information,
    including when the input is independent only conditionally on Θ. -/
theorem sum_condInfoBits_le_width {Θ : Type} [Fintype Θ] (ν : Θ → ℝ)
    (μ : Θ → ∀ i, A i → ℝ) (K : Θ → (∀ i, A i) → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hν1 : ∑ t, ν t = 1)
    (hμ : ∀ t i a, 0 ≤ μ t i a) (hμ1 : ∀ t i, ∑ a, μ t i a = 1)
    (hK : ∀ t x y, 0 ≤ K t x y) (hK1 : ∀ t x, ∑ y, K t x y = 1)
    {w : Nat} (hcard : Fintype.card Y ≤ 2^w) :
    ∑ i, condInfoBits ν (fun t => μ t i) (fun t => coordLaw (μ t) (K t) i) ≤ (w : ℝ) :=
  (sum_condInfoBits_le ν μ K hν hμ hK).trans
    (condInfoBits_le_width ν (fun t => prodMass (μ t)) K hν hν1
      (fun t => prodMass_nonneg _ (hμ t)) (fun t => prodMass_sum _ (hμ1 t)) hK hK1 hcard)

end Independent
end
end Reach285
