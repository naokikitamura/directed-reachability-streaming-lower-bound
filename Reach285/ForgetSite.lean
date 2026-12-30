import Reach285.FairSites
import Reach285.Marginal
import Reach285.Hellinger

/-!
The experiment chooses the auxiliary site uniformly and then conditions on
its event. Observations of the original sample may include the original
position, marks, randomness, and transcript, but not the auxiliary index.
-/
namespace Reach285.Reweight
noncomputable section
open Reach285.OutputGap

variable {d : Nat} {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq Y]

abbrev Draw (d : Nat) := Coord (d+1) → Bool

def original (u : A → ℝ) (s : A × Draw d) : ℝ := u s.1 * fair (Coord (d+1)) s.2

def reweighted (u : A → ℝ) (h : A → Site (d+1)) (s : A × Draw d) : ℝ :=
  u s.1 * weighted (fair _) (inactiveEvent (h s.1)) s.2

def conditioned (u : A → ℝ) (h : A → Site (d+1)) (s : (A × Draw d) × Site d) : ℝ :=
  u s.1.1 * (fair _ s.1.2 * (32 * inactiveEvent (h s.1.1) s.2 s.1.2)) / (d:ℝ)^2

omit [Fintype A] in
theorem sum_conditioned (u : A → ℝ) (h : A → Site (d+1)) (s : A × Draw d) :
    ∑ x, conditioned u h (s,x) = reweighted u h s := by
  unfold reweighted conditioned
  dsimp only
  rw [weighted_eq_mixture, ← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]

omit [Fintype A] in
/-- Conditioning is carried out separately at each position, preserving
the product of the old mixing mass and the uniform auxiliary mass. -/
theorem aux_mass (u : A → ℝ) (h : A → Site (d+1)) (a : A) (x : Site d) :
    ∑ w, conditioned u h ((a,w),x) = u a / (d:ℝ)^2 := by
  unfold conditioned
  dsimp only
  rw [← Finset.sum_div, ← Finset.mul_sum, conditioned_mass (inactive_moments _), mul_one]

theorem original_law {u : A → ℝ} (hu : IsLaw u) : IsLaw (original (d := d) u) := by
  constructor
  · intro s
    exact mul_nonneg (hu.nonneg _) (fair_nonneg _)
  · unfold original
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, fair_mass, mul_one, hu.mass]

theorem conditioned_law {u : A → ℝ} (hu : IsLaw u) (hd : 0 < d) (h : A → Site (d+1)) :
    IsLaw (conditioned u h) := by
  constructor
  · intro s
    have hE : 0 ≤ inactiveEvent (h s.1.1) s.2 s.1.2 := by
      rw [inactiveEvent, marked_is_indicator]
      split <;> norm_num
    exact div_nonneg (mul_nonneg (hu.nonneg _) (mul_nonneg (fair_nonneg _)
      (mul_nonneg (by norm_num) hE))) (sq_nonneg _)
  · rw [Fintype.sum_prod_type]
    simp only [sum_conditioned]
    rw [Fintype.sum_prod_type]
    simp only [reweighted, ← Finset.mul_sum, weighted_mass hd (inactive_moments _), mul_one,
      hu.mass]

omit [Fintype Y] in
theorem forget_conditioned (u : A → ℝ) (h : A → Site (d+1)) (f : A × Draw d → Y) :
    push (fun s : (A × Draw d) × Site d => f s.1) (conditioned u h) =
      push f (reweighted u h) := by
  funext y
  rw [push, push, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  by_cases he : f s = y <;> simp [he, sum_conditioned]

theorem tv_after_forget {u : A → ℝ} (hu : IsLaw u) (hd : 0 < d)
    (h : A → Site (d+1)) (f : A × Draw d → Y) :
    tv (push (fun s : (A × Draw d) × Site d => f s.1) (conditioned u h))
      (push f (original u)) ≤ Real.sqrt ((6*(d:ℝ)+25)/(d:ℝ)^2) / 2 := by
  rw [forget_conditioned]
  apply (tv_push f _ _).trans
  unfold reweighted original
  rw [tv_joint u hu.nonneg (fun a => weighted (fair _) (inactiveEvent (h a)))
    (fun _ => fair (Coord (d+1)))]
  calc
    _ ≤ ∑ a, u a * (Real.sqrt ((6*(d:ℝ)+25)/(d:ℝ)^2) / 2) :=
      Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (inactive_reweight hd (h a)).2.2 (hu.nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hu.mass, one_mul]

/-- Include the auxiliary position in an observation, only after paying for
the change of measure. -/
def revealed (u : A → ℝ) (h : A → Site (d+1)) (f : A × Draw d → Y) : Y × Site d → ℝ :=
  push (fun s : (A × Draw d) × Site d => (f s.1,s.2)) (conditioned u h)

theorem forget_revealed (u : A → ℝ) (h : A → Site (d+1)) (f : A × Draw d → Y) :
    push Prod.fst (revealed u h f) =
      push (fun s : (A × Draw d) × Site d => f s.1) (conditioned u h) := by
  funext y
  have he (z : Y × Site d) : revealed u h f z =
      ∑ s : (A × Draw d) × Site d, if (f s.1,s.2) = z then conditioned u h s else 0 :=
    Finset.sum_filter ..
  rw [push]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [push, Finset.sum_filter]

/-- Two answers may use different observations. The original experiment
does not disclose the auxiliary site; the last TV on the right does. -/
theorem compare_revealed {u : A → ℝ} (hu : IsLaw u) (hd : 0 < d)
    (h : A → Site (d+1)) (f g : A × Draw d → Y) :
    tv (push f (original u)) (push g (original u)) ≤
      Real.sqrt (6*(d:ℝ)+25) / d + tv (revealed u h f) (revealed u h g) := by
  let p := push f (original u)
  let q := push g (original u)
  let r := push Prod.fst (revealed u h f)
  let s := push Prod.fst (revealed u h g)
  have h₁ : tv r p ≤ Real.sqrt (6*(d:ℝ)+25) / d / 2 := by
    unfold r p
    rw [forget_revealed]
    have hh := tv_after_forget hu hd h f
    rwa [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)] at hh
  have h₂ : tv s q ≤ Real.sqrt (6*(d:ℝ)+25) / d / 2 := by
    unfold s q
    rw [forget_revealed]
    have hh := tv_after_forget hu hd h g
    rwa [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)] at hh
  have h₃ : tv r s ≤ tv (revealed u h f) (revealed u h g) := tv_push Prod.fst _ _
  have h₄ : tv p q ≤ tv r p + tv r s + tv s q := by
    have hi (y : Y) : |p y - q y| ≤ |r y - p y| + |r y - s y| + |s y - q y| := by
      have hleft := abs_sub_le (p y) (r y) (s y)
      rw [abs_sub_comm (p y) (r y)] at hleft
      exact (abs_sub_le (p y) (s y) (q y)).trans (add_le_add_left hleft _)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hi y)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
    unfold tv
    linarith only [hs]
  apply h₄.trans
  linarith only [h₁,h₂,h₃]

end
end Reach285.Reweight
