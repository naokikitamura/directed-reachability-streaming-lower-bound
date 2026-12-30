import Reach285.Pinsker
import Reach285.Reweight

/-! v7 p.5. Compare the zero laws after changing Bob's distribution. -/
namespace Reach285
noncomputable section
open OutputGap
variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]

theorem tv_positive_part {p q : T → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    tv p q = ∑ i, max (p i - q i) 0 := by
  have he (i : T) : |p i - q i| = 2 * max (p i - q i) 0 - (p i - q i) := by
    rcases le_total (p i - q i) 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  simp only [tv, he, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.mass, hq.mass]
  ring

theorem move_atom {a a' b b' : ℝ} (ha' : 0 ≤ a') (hb : 0 ≤ b) :
    max (a*b - a'*b) 0 ≤ max (a*b - a*b') 0 + max (a*b' - a'*b') 0 := by
  apply max_le _ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  rcases le_total a a' with h | h
  · exact le_trans (sub_nonpos.mpr (mul_le_mul_of_nonneg_right h hb))
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  rcases le_total b b' with g | g
  · have he := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr h)
    linarith only [he, le_max_right (a*b-a*b') 0, le_max_left (a*b'-a'*b') 0]
  · have he := mul_le_mul_of_nonneg_left g ha'
    linarith only [he, le_max_left (a*b-a*b') 0, le_max_left (a*b'-a'*b') 0]

theorem move_rect {μ₀ μ₁ : X → ℝ} {ν ν' : Y → ℝ} {P : X → Y → T}
    (h₀ : IsLaw μ₀) (h₁ : IsLaw μ₁) (hν : IsLaw ν) (hν' : IsLaw ν')
    (hP : Rectangular P) :
    tv (rectLaw μ₀ ν P) (rectLaw μ₁ ν P) ≤
    tv (rectLaw μ₀ ν P) (rectLaw μ₀ ν' P) + tv (rectLaw μ₀ ν' P) (rectLaw μ₁ ν' P) := by
  rw [tv_positive_part (h₀.rect hν P) (h₁.rect hν P),
    tv_positive_part (h₀.rect hν P) (h₀.rect hν' P),
    tv_positive_part (h₀.rect hν' P) (h₁.rect hν' P), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [rectLaw_factor hP]
  exact move_atom (massOn_nonneg h₁.nonneg _) (massOn_nonneg hν.nonneg _)

theorem move_via_both {μ : Bool → X → ℝ} {ν ν' νboth : Y → ℝ} {P : X → Y → T}
    (hμ : ∀ z, IsLaw (μ z)) (hν : IsLaw ν) (hν' : IsLaw ν')
    (hP : Rectangular P) :
    tv (rectLaw (μ false) ν P) (rectLaw (μ true) ν P) ≤
      tv (rectLaw (μ false) ν P) (rectLaw (μ false) νboth P) +
      tv (rectLaw (μ false) ν' P) (rectLaw (μ false) νboth P) +
      tv (rectLaw (μ false) ν' P) (rectLaw (μ true) ν' P) := by
  apply (move_rect (hμ _) (hμ _) hν hν' hP).trans
  apply add_le_add_left
  rw [tv_symm (rectLaw _ ν' P) (rectLaw _ νboth P)]
  exact tv_triangle _ _ _

theorem tv_mix_le {μ : X → ℝ} (hμ : IsLaw μ) (p q : X → T → ℝ) :
    tv (mixture μ p) (mixture μ q) ≤ ∑ i, μ i * tv (p i) (q i) := by
  unfold tv mixture
  simp only [← mul_div_assoc, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro t _
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
  simp only [← mul_sub, abs_mul, abs_of_nonneg (hμ.nonneg _)]

/-- Jensen under density change. The cost bound is taken under the original
law, with no pointwise information assumption at the forced sites. -/
theorem average_cost {μ ν f c : X → ℝ} {D C L : ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hdom : ∀ i, ν i ≤ D * μ i) 
    (hf : ∀ i, (f i)^2 ≤ C * c i) (hL : ∑ i, μ i * c i ≤ L) :
    ∑ i, ν i * f i ≤ Real.sqrt (C * (D * L)) := by
  calc
    _ ≤ Reweight.mean ν (fun i => |f i|) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hν.nonneg i)
    _ ≤ _ := (Reweight.mean_abs_le hν.nonneg hν.mass f).trans (Real.sqrt_le_sqrt (by
      calc
        _ ≤ ∑ i, C * (D * (μ i * c i)) := by
          apply Finset.sum_le_sum
          intro i _
          exact (mul_le_mul (hdom i) (hf i) (sq_nonneg _) (mul_nonneg hD (hμ.nonneg i))).trans_eq
            (by ring)
        _ ≤ _ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hD) hC))

end
end Reach285
