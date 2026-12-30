import Reach285.KL

/-! Finite log-sum, entropy and information bounds for a stochastic kernel.
    Logarithms in the first two inequalities are natural. Entropy and information
    use bits. No implicit positive lower bound on atom probabilities is assumed. -/
namespace Reach285
noncomputable section

variable {X Y : Type}

/-- The finite log-sum inequality, including the case of zero total left mass. -/
theorem log_sum_ineq (s : Finset Y) (p q : Y → ℝ)
    (hp : ∀ y ∈ s, 0 ≤ p y) (hq : ∀ y ∈ s, 0 ≤ q y)
    (hs : ∀ y ∈ s, 0 < p y → 0 < q y) :
    (∑ y ∈ s, p y) * Real.log ((∑ y ∈ s, p y) / (∑ y ∈ s, q y)) ≤
      ∑ y ∈ s, p y * Real.log (p y / q y) := by
  rcases (Finset.sum_nonneg hp).eq_or_lt with hzero | hpos
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hzero.symm
    rw [← hzero, zero_mul]
    exact Finset.sum_nonneg fun y hy => by simp [hz y hy]
  obtain ⟨y, hy, hpy⟩ := (Finset.sum_pos_iff_of_nonneg hp).mp hpos
  have hqpos := (Finset.sum_pos_iff_of_nonneg hq).mpr ⟨y, hy, hs y hy hpy⟩
  have h := Finset.sum_le_sum (s := s) fun i hi =>
    kl_tangent (hp i hi) (hq i hi) (hs i hi) (div_pos hpos hqpos)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    mul_div_cancel₀ _ hqpos.ne', add_sub_cancel_right] at h
  exact h

variable [Fintype Y]

/-- Finite Jensen for log. Values of f outside the support may be zero. -/
theorem weighted_log_le_log (p f : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hf : ∀ y, 0 < p y → 0 < f y) :
    ∑ y, p y * Real.log (f y) ≤ Real.log (∑ y, p y * f y) := by
  have hq (y : Y) : 0 ≤ p y * f y := by
    rcases (hp y).eq_or_lt with h | h
    · simp [← h]
    · exact (mul_pos h (hf y h)).le
  have h := log_sum_ineq Finset.univ p (fun y => p y * f y)
    (fun y _ => hp y) (fun y _ => hq y) (fun y _ hy => mul_pos hy (hf y hy))
  have he (y : Y) : p y * Real.log (p y / (p y * f y)) = -(p y * Real.log (f y)) := by
    rcases (hp y).eq_or_lt with hy | hy
    · simp [← hy]
    · rw [← div_div, div_self hy.ne', one_div, Real.log_inv, mul_neg]
  simpa only [hp1, one_div, Real.log_inv, one_mul, he, Finset.sum_neg_distrib, neg_le_neg_iff]
    using h

def entropyBits (p : Y → ℝ) : ℝ :=
  -(∑ y, p y * Real.log (p y)) / Real.log 2

theorem entropyBits_nonneg (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) :
    0 ≤ entropyBits p := by
  apply div_nonneg _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  apply neg_nonneg.mpr
  apply Finset.sum_nonpos
  intro y _
  have hy : p y ≤ 1 :=
    (Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ y)).trans_eq hp1
  exact mul_nonpos_of_nonneg_of_nonpos (hp y) (Real.log_nonpos (hp y) hy)

theorem entropyBits_le_log_card (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1) :
    entropyBits p ≤ Real.log (Fintype.card Y) / Real.log 2 := by
  have h := log_sum_ineq Finset.univ p (fun _ => 1) (fun y _ => hp y)
    (fun _ _ => zero_le_one) (fun _ _ _ => zero_lt_one)
  simp only [hp1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, one_div,
    Real.log_inv, one_mul, div_one] at h
  exact div_le_div_of_nonneg_right (neg_le.mp h) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

variable [Fintype X]

/-- Output distribution of a channel under input distribution μ. -/
def mixture (μ : X → ℝ) (K : X → Y → ℝ) (y : Y) : ℝ := ∑ x, μ x * K x y

/-- Mutual information as expected relative entropy from the output distribution. -/
def infoBits (μ : X → ℝ) (K : X → Y → ℝ) : ℝ :=
  ∑ x, μ x * klBits (K x) (mixture μ K)

omit [Fintype Y] in
theorem mixture_nonneg (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) (y : Y) :
    0 ≤ mixture μ K y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hK x y)

theorem mixture_sum (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ1 : ∑ x, μ x = 1) (hK1 : ∀ x, ∑ y, K x y = 1) :
    ∑ y, mixture μ K y = 1 := by
  unfold mixture
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hK1, mul_one, hμ1]

omit [Fintype Y] in
theorem mixture_pos (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) {x : X} {y : Y}
    (hx : 0 < μ x) (hy : 0 < K x y) : 0 < mixture μ K y :=
  (Finset.sum_pos_iff_of_nonneg (fun i _ => mul_nonneg (hμ i) (hK i y))).mpr
    ⟨x, Finset.mem_univ x, mul_pos hx hy⟩

theorem infoBits_nonneg (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hK : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, ∑ y, K x y = 1) :
    0 ≤ infoBits μ K := by
  apply Finset.sum_nonneg
  intro x _
  rcases (hμ x).eq_or_lt with h | h
  · simp [← h]
  exact mul_nonneg h.le (klBits_nonneg _ _ (hK x) (mixture_nonneg μ K hμ hK)
    (hK1 x) (mixture_sum μ K hμ1 hK1) (fun _ => mixture_pos μ K hμ hK h))

theorem infoBits_eq_entropy_sub (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y) :
    infoBits μ K = entropyBits (mixture μ K) - ∑ x, μ x * entropyBits (K x) := by
  have he (x : X) (y : Y) :
      μ x * (K x y * Real.log (K x y / mixture μ K y)) =
        μ x * (K x y * Real.log (K x y)) - μ x * K x y * Real.log (mixture μ K y) := by
    rcases (hμ x).eq_or_lt with hx | hx
    · simp [← hx]
    rcases (hK x y).eq_or_lt with hy | hy
    · simp [← hy]
    rw [Real.log_div hy.ne' (mixture_pos μ K hμ hK hx hy).ne']
    ring
  have hm : ∑ x, ∑ y, μ x * K x y * Real.log (mixture μ K y) =
      ∑ y, mixture μ K y * Real.log (mixture μ K y) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, mixture]
  simp only [infoBits, klBits, entropyBits, ← mul_div_assoc, ← Finset.sum_div,
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, he, Finset.sum_sub_distrib, hm]
  ring

theorem infoBits_le_log_card (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hK : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, ∑ y, K x y = 1) :
    infoBits μ K ≤ Real.log (Fintype.card Y) / Real.log 2 := by
  rw [infoBits_eq_entropy_sub μ K hμ hK]
  exact (sub_le_self _ (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hμ x) (entropyBits_nonneg _ (hK x) (hK1 x)))).trans
    (entropyBits_le_log_card _ (mixture_nonneg μ K hμ hK) (mixture_sum μ K hμ1 hK1))

theorem infoBits_le_width (μ : X → ℝ) (K : X → Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hK : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, ∑ y, K x y = 1)
    {w : Nat} (hcard : Fintype.card Y ≤ 2^w) : infoBits μ K ≤ (w : ℝ) := by
  refine (infoBits_le_log_card μ K hμ hμ1 hK hK1).trans ?_
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), ← Real.log_pow]
  rcases Nat.eq_zero_or_pos (Fintype.card Y) with hz | hp
  · rw [hz, Nat.cast_zero, Real.log_zero, Real.log_pow]
    exact mul_nonneg (by positivity) (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hcard)

end
end Reach285
