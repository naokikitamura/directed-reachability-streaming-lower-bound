import Reach285.OutputGap

/-! Finite relative entropy in bits. Every inequality involving KL here assumes
    support domination explicitly, since Lean's real log and division are total. -/
namespace Reach285
noncomputable section

variable {Y : Type} [Fintype Y]

def klBits (p q : Y → ℝ) : ℝ :=
  (∑ y, p y * Real.log (p y / q y)) / Real.log 2

theorem kl_tangent {p q b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) (hb : 0 < b) :
    p * Real.log b + p - q * b ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with he | hp'
  · subst p
    simpa using (mul_nonneg hq hb.le)
  have hq' := hs hp'
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (mul_pos hq' hb) hp')) hp
  rw [Real.log_div (mul_pos hq' hb).ne' hp'.ne', Real.log_mul hq'.ne' hb.ne',
    mul_sub p (q * b / p), mul_div_cancel₀ _ hp'.ne'] at h
  rw [Real.log_div hp'.ne' hq'.ne']
  linarith

theorem klBits_nonneg (p q : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hp1 : ∑ y, p y = 1) (hq1 : ∑ y, q y = 1) (hs : ∀ y, 0 < p y → 0 < q y) :
    0 ≤ klBits p q := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    kl_tangent (hp y) (hq y) (hs y) (show (0:ℝ) < 1 by norm_num)
  simp only [Real.log_one, mul_zero, zero_add, mul_one, Finset.sum_sub_distrib,
    hp1, hq1, sub_self] at h
  exact div_nonneg h (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

theorem hellinger_term_le_kl {p q : ℝ} (hp : 0 ≤ p) (hq0 : 0 ≤ q) (hs : 0 < p → 0 < q) :
    p - Real.sqrt (p * q) ≤ p * Real.log (p / q) / 2 := by
  rcases hp.eq_or_lt with he | hp'
  · subst p
    simp
  have hq := hs hp'
  have hm : p * Real.sqrt (q / p) = Real.sqrt (p * q) := by
    calc
      _ = Real.sqrt (p * p) * Real.sqrt (q / p) := by rw [Real.sqrt_mul_self hp]
      _ = _ := by rw [← Real.sqrt_mul (mul_nonneg hp hp), mul_assoc, mul_div_cancel₀ _ hp'.ne']
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (div_pos hq hp'))) hp
  rw [Real.log_sqrt (div_nonneg hq0 hp), Real.log_div hq.ne' hp'.ne', mul_sub p (Real.sqrt _),
    hm] at h
  rw [Real.log_div hp'.ne' hq.ne']
  linarith

/-- The right-hand distribution need not be normalized for this inequality. -/
theorem hellingerSq_le_kl (p q : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hp1 : ∑ y, p y = 1) (hs : ∀ y, 0 < p y → 0 < q y) :
    1 - ∑ y, Real.sqrt (p y * q y) ≤ Real.log 2 * klBits p q / 2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun y _ => hellinger_term_le_kl (hp y) (hq y) (hs y)
  rw [Finset.sum_sub_distrib, hp1, ← Finset.sum_div] at h
  rw [klBits, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  exact h

end
end Reach285
