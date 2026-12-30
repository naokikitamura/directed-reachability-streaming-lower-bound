import Reach285.OutputGap

/-! Fix the public random seed after taking the two input distributions.
    This only preserves a gap in transcript laws, not pointwise correctness. -/
namespace Reach285.OutputGap

variable {X X₀ X₁ R Y : Type*} [Fintype R] [Nonempty R] [DecidableEq Y]

/-- Expand the random transcript law as a uniform mixture of deterministic laws. -/
theorem law_mul_card [Fintype X] (μ : X → ℝ) (f : X → R → Y) (y : Y) :
    law μ f y * (Fintype.card R : ℝ) =
      ∑ r, law μ (fun x (_ : Unit) => f x r) y := by
  have hr : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := R)).ne'
  unfold law
  rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  have h (r : R) :
      ((Finset.univ.filter fun _ : Unit => f x r = y).card : ℝ) / Fintype.card Unit =
        if f x r = y then 1 else 0 := by
    by_cases he : f x r = y <;> simp [he]
  simp only [h]
  rw [← Finset.mul_sum, mul_assoc, div_mul_cancel₀ _ hr, ← Finset.sum_filter]
  simp

variable [Fintype X₀] [Fintype X₁] [Fintype Y]

/-- Convexity of the half-L1 distance under the same uniform mixture on both sides. -/
theorem tv_mul_card_le_sum (μ₀ : X₀ → ℝ) (μ₁ : X₁ → ℝ) (f : X₀ → R → Y) (g : X₁ → R → Y) :
    tv (law μ₀ f) (law μ₁ g) * (Fintype.card R : ℝ) ≤
      ∑ r, tv (law μ₀ (fun x (_ : Unit) => f x r)) (law μ₁ (fun x (_ : Unit) => g x r)) := by
  unfold tv
  rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum ?_
  intro y _
  have hr : 0 ≤ (Fintype.card R : ℝ) := by positivity
  rw [← abs_of_nonneg hr, ← abs_mul, sub_mul, law_mul_card, law_mul_card,
    ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- One seed, common to the two input laws, retains a strict separation. -/
theorem tv_fix (μ₀ : X₀ → ℝ) (μ₁ : X₁ → ℝ) (f : X₀ → R → Y) (g : X₁ → R → Y)
    {δ : ℝ} (h : δ < tv (law μ₀ f) (law μ₁ g)) :
    ∃ r : R, δ < tv (law μ₀ (fun x (_ : Unit) => f x r))
      (law μ₁ (fun x (_ : Unit) => g x r)) := by
  by_contra! hsmall
  have hr : 0 < (Fintype.card R : ℝ) := by exact_mod_cast (Fintype.card_pos (α := R))
  apply (not_le_of_gt (mul_lt_mul_of_pos_right h hr))
  refine (tv_mul_card_le_sum μ₀ μ₁ f g).trans ?_
  calc
    _ ≤ ∑ _ : R, δ := Finset.sum_le_sum fun r _ => hsmall r
    _ = _ := by simp [mul_comm]

end Reach285.OutputGap
