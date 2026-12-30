import Reach285.OutputGap

/-! Hellinger estimates for finite probability distributions, v7 p.4.
The support can contain zeros. -/
namespace Reach285
noncomputable section
open OutputGap
variable {Y : Type} [Fintype Y]

structure IsLaw (p : Y → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ p y
  mass : ∑ y, p y = 1

def hellingerSq (p q : Y → ℝ) : ℝ := 1 - ∑ y, Real.sqrt (p y * q y)

def hellinger (p q : Y → ℝ) : ℝ := Real.sqrt (hellingerSq p q)

variable {p q r : Y → ℝ}

theorem hellingerSq_comm (p q : Y → ℝ) : hellingerSq p q = hellingerSq q p := by
  unfold hellingerSq
  congr 1
  exact Finset.sum_congr rfl fun y _ => by rw [mul_comm]

theorem root_diff_sq (hp : IsLaw p) (hq : IsLaw q) :
    (∑ y, (Real.sqrt (p y) - Real.sqrt (q y))^2) = 2 * hellingerSq p q := by
  have he (y : Y) : (Real.sqrt (p y) - Real.sqrt (q y))^2 =
      p y + q y - 2 * Real.sqrt (p y * q y) := by
    rw [sub_sq, Real.sq_sqrt (hp.nonneg y), Real.sq_sqrt (hq.nonneg y),
      Real.sqrt_mul (hp.nonneg y)]
    ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.mass, hq.mass,
    ← Finset.mul_sum, hellingerSq]
  ring

theorem hellingerSq_nonneg (hp : IsLaw p) (hq : IsLaw q) : 0 ≤ hellingerSq p q := by
  have h : 0 ≤ ∑ y, (Real.sqrt (p y) - Real.sqrt (q y))^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [root_diff_sq hp hq] at h
  linarith

theorem hellinger_squared (hp : IsLaw p) (hq : IsLaw q) :
    hellinger p q ^ 2 = hellingerSq p q := Real.sq_sqrt (hellingerSq_nonneg hp hq)

theorem tv_sq_le_two_hellingerSq (p q : Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y)
    (hp1 : ∑ y, p y = 1) (hq1 : ∑ y, q y = 1) :
    (OutputGap.tv p q)^2 ≤ 2 * (1 - ∑ y, Real.sqrt (p y * q y)) := by
  let f := fun y => |Real.sqrt (p y) - Real.sqrt (q y)|
  let g := fun y => Real.sqrt (p y) + Real.sqrt (q y)
  have hfg (y : Y) : f y * g y = |p y - q y| := by
    have hg : 0 ≤ g y := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc
      _ = |(Real.sqrt (p y) - Real.sqrt (q y)) * g y| := by rw [abs_mul, abs_of_nonneg hg]
      _ = _ := by unfold g; rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (hp y), Real.sq_sqrt (hq y)]
  have hgg : ∑ y, g y ^ 2 ≤ 4 := by
    calc
      _ ≤ ∑ y, (2 * p y + 2 * q y) := by
        refine Finset.sum_le_sum fun y _ => ?_
        dsimp [g]
        nlinarith [Real.sq_sqrt (hp y), Real.sq_sqrt (hq y),
          sq_nonneg (Real.sqrt (p y) - Real.sqrt (q y))]
      _ = 4 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hq1]; norm_num
  have hff : ∑ y, f y ^ 2 = 2 * hellingerSq p q := by
    simp only [f, sq_abs]
    exact root_diff_sq ⟨hp,hp1⟩ ⟨hq,hq1⟩
  have hcs := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g).trans
    (mul_le_mul_of_nonneg_left hgg (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simp only [hfg, hff] at hcs
  change (tv p q)^2 ≤ 2 * hellingerSq p q
  unfold tv
  linarith

theorem hellinger_triangle (hp : IsLaw p) (hq : IsLaw q) (hr : IsLaw r) :
    hellinger p r ≤ hellinger p q + hellinger q r := by
  let a := fun y => Real.sqrt (p y) - Real.sqrt (q y)
  let b := fun y => Real.sqrt (q y) - Real.sqrt (r y)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have ha : ∑ y, a y ^ 2 = 2 * hellingerSq p q := root_diff_sq hp hq
  have hb : ∑ y, b y ^ 2 = 2 * hellingerSq q r := root_diff_sq hq hr
  have hab : ∑ y, a y * b y ≤ 2 * hellinger p q * hellinger q r := by
    rw [ha, hb, ← hellinger_squared hp hq, ← hellinger_squared hq hr] at hcs
    apply le_of_sq_le_sq _ (by unfold hellinger; positivity)
    exact hcs.trans_eq (by ring)
  have he (y : Y) : (Real.sqrt (p y) - Real.sqrt (r y))^2 =
      a y ^ 2 + b y ^ 2 + 2 * (a y * b y) := by dsimp [a,b]; ring
  have hs := root_diff_sq hp hr
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb] at hs
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [add_sq, hellinger_squared hp hq, hellinger_squared hq hr]
  linarith

theorem hellinger_cut_paste (p₀₀ p₁₀ p₀₁ p₁₁ : Y → ℝ)
    (h : ∀ y, p₀₀ y * p₁₁ y = p₁₀ y * p₀₁ y) :
    hellinger p₀₀ p₁₁ = hellinger p₁₀ p₀₁ := by
  simp only [hellinger, hellingerSq, h]

end
end Reach285
