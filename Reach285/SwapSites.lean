import Reach285.Matching
import Reach285.FairSites

/-! v7, p. 5. The old active site is represented by its two ranks among
the rows and columns still available after the swap. The same public seed
can be retained in either order. -/
namespace Reach285.Reweight
noncomputable section
open Matching

variable {d : Nat}

/-- The ranks of the old active coordinates when the new site is active. -/
def reverseIndex (h : Site (d+1)) (k : Site d) : Site d :=
  (k.1.predAbove h.1, k.2.predAbove h.2)

theorem inactive_reverseIndex (h : Site (d+1)) (k : Site d) :
    inactive (inactive h k) (reverseIndex h k) = h :=
  Prod.ext (Fin.succAbove_succAbove_predAbove ..) (Fin.succAbove_succAbove_predAbove ..)

theorem reverseIndex_twice (h : Site (d+1)) (k : Site d) :
    reverseIndex (inactive h k) (reverseIndex h k) = k :=
  Prod.ext (Fin.predAbove_predAbove_succAbove ..) (Fin.predAbove_predAbove_succAbove ..)

def swapSites (d : Nat) : Equiv.Perm (Site (d+1) × Site d) where
  toFun z := (inactive z.1 z.2, reverseIndex z.1 z.2)
  invFun z := (inactive z.1 z.2, reverseIndex z.1 z.2)
  left_inv _ := Prod.ext (inactive_reverseIndex ..) (reverseIndex_twice ..)
  right_inv _ := Prod.ext (inactive_reverseIndex ..) (reverseIndex_twice ..)

theorem sum_swapSites (F : Site (d+1) → Site d → ℝ) :
    ∑ h, ∑ k, F (inactive h k) (reverseIndex h k) = ∑ h, ∑ k, F h k := by
  have he := Equiv.sum_comp (swapSites d) (fun z => F z.1 z.2)
  conv_lhs at he => rw [Fintype.sum_prod_type]
  conv_rhs at he => rw [Fintype.sum_prod_type]
  exact he

/-- Swap the actual sites, for arbitrary test functions on the original labels. -/
theorem swapSites_uniform (d : Nat) (F : Site (d+1) → Site (d+1) → ℝ) :
    ∑ h, ∑ k : Site d, F (inactive h k) h / ((d+1:ℝ)^2 * d^2) =
    ∑ h, ∑ k : Site d, F h (inactive h k) / ((d+1:ℝ)^2 * d^2) := by
  simpa only [inactive_reverseIndex] using
    (sum_swapSites (d := d) (fun h k => F h (inactive h k) / ((d+1:ℝ)^2 * d^2)))

variable {Θ : Type} [Fintype Θ]

theorem swapSites_seed (d : Nat) (ν : Θ → ℝ) (F : Θ → Site (d+1) → Site (d+1) → ℝ) :
    ∑ t, ν t * (∑ h, ∑ k : Site d, F t (inactive h k) h / ((d+1:ℝ)^2 * d^2)) =
    ∑ t, ν t * (∑ h, ∑ k : Site d, F t h (inactive h k) / ((d+1:ℝ)^2 * d^2)) := by
  exact Finset.sum_congr rfl fun t _ => congrArg (ν t * ·) (swapSites_uniform d (F t))

/-- The independent draw supplies every matrix coin, including a redundant
one at the active site. The context may contain the active site and seed. -/
abbrev Extra (d : Nat) := Coord (d+1) → Bool

def withExtra (d : Nat) (ν : Θ → ℝ) (z : Θ × Extra d) : ℝ :=
  ν z.1 * fair _ z.2

theorem withExtra_law (d : Nat) {ν : Θ → ℝ} (hν : IsLaw ν) : IsLaw (withExtra d ν) := by
  constructor
  · intro z
    exact mul_nonneg (hν.nonneg _) (fair_nonneg _)
  · rw [Fintype.sum_prod_type]
    simp only [withExtra, ← Finset.mul_sum, fair_mass, mul_one, hν.mass]

/-- For any answer and a fixed inactive position, forcing the extra entry
to be zero has cost exactly a factor of two. -/
theorem inactive_zero_mass (h : Site (d+1)) (k : Site d) (z : Bool) :
    ∑ w : Extra d, fair _ w * (if matrixBit h z w (inactive h k) = false then (2:ℝ) else 0) =
      1 := by
  have hn : inactive h k ≠ h := fun he => (inactive_ne h k).1 (congrArg Prod.fst he)
  let i : Coord (d+1) := .inr (.inr (inactive h k))
  have he (w : Extra d) : (if matrixBit h z w (inactive h k) = false then (2:ℝ) else 0) =
      2 * marked {i} w := by
    simp [matrixBit, hn, marked_is_indicator, i]
  simp only [he]
  change mean (fair _) (fun w => 2 * marked {i} w) = 1
  rw [mean_scale, mean_marked, Finset.card_singleton]
  norm_num

/-- A law on exactly the trials consumed by Matching.average_switch_gap. -/
def forceZero (ν : Θ → ℝ) (active : Θ → Site (d+1)) (z : Bool)
    (r : Trial (Θ × Extra d) d) : ℝ :=
  let h := active r.1.1
  let k : Site d := (r.2.1,r.2.2.1)
  trialLaw d (withExtra d ν) r * (if matrixBit h z r.1.2 (inactive h k) = false then 2 else 0)

theorem forceZero_le (hd : 0 < d) {ν : Θ → ℝ} (hν : IsLaw ν)
    (active : Θ → Site (d+1)) (z : Bool) (r : Trial (Θ × Extra d) d) :
    forceZero ν active z r ≤ 2 * trialLaw d (withExtra d ν) r := by
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by split <;> norm_num)
    ((trialLaw_isLaw hd (withExtra_law d hν)).nonneg r)

omit [Fintype Θ] in
/-- The marginal on the seed, location pair, and marks is unchanged. -/
theorem forceZero_marginal (ν : Θ → ℝ) (active : Θ → Site (d+1)) (z : Bool)
    (t : Θ) (k : Fin d × Fin d × Config d) :
    ∑ w : Extra d, forceZero ν active z ((t,w),k) = trialLaw d ν (t,k) := by
  have he (w : Extra d) : forceZero ν active z ((t,w),k) =
      trialLaw d ν (t,k) * (fair _ w *
        (if matrixBit (active t) z w (inactive (active t) (k.1,k.2.1)) = false then 2 else 0)) := by
    simp only [forceZero, trialLaw, withExtra]
    ring
  simp only [he, ← Finset.mul_sum, inactive_zero_mass, mul_one]

theorem forceZero_law (hd : 0 < d) {ν : Θ → ℝ} (hν : IsLaw ν)
    (active : Θ → Site (d+1)) (z : Bool) :
    IsLaw (forceZero ν active z) := by
  constructor
  · intro r
    exact mul_nonneg ((trialLaw_isLaw hd (withExtra_law d hν)).nonneg r)
      (by split <;> norm_num)
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Eq.trans ?_ (trialLaw_isLaw hd hν).mass
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun t _ => forceZero_marginal ν active z t k

/-- The previously unused active coin is exchanged with the newly inactive
matrix coin. All other bits, in particular every mark, stay unchanged. -/
def swapMatrix (h y : Site (d+1)) : Equiv.Perm (Extra d) where
  toFun w i := w (Equiv.swap (.inr (.inr h)) (.inr (.inr y)) i)
  invFun w i := w (Equiv.swap (.inr (.inr h)) (.inr (.inr y)) i)
  left_inv w := by funext i; simp
  right_inv w := by funext i; simp

theorem swapMatrix_event {h y : Site (d+1)} (hne : y ≠ h) (w : Extra d) :
    matrixBit y false (swapMatrix h y w) h = matrixBit h false w y := by
  simp [matrixBit, hne, Ne.symm hne, swapMatrix]

theorem swapMatrix_eq {h y : Site (d+1)} (hne : y ≠ h) (w : Extra d)
    (hz : matrixBit h false w y = false) :
    matrixBit y false (swapMatrix h y w) = matrixBit h false w := by
  funext v
  by_cases hh : v = h
  · rw [hh, swapMatrix_event hne, hz]
    simp [matrixBit]
  by_cases hy : v = y
  · rw [hy, hz]
    simp [matrixBit]
  have h₁ : (Sum.inr (Sum.inr v) : Coord (d+1)) ≠ .inr (.inr h) := by simpa
  have h₂ : (Sum.inr (Sum.inr v) : Coord (d+1)) ≠ .inr (.inr y) := by simpa
  simp [matrixBit,hh,hy,swapMatrix,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- Conditional expectation of an arbitrary test of the entire zero matrix
experiment, with h active and y forced to zero. -/
def twoZeros (h y : Site (d+1)) (f : (Site (d+1) → Bool) → ℝ) : ℝ :=
  ∑ w : Extra d, fair _ w * (if matrixBit h false w y = false then
    2 * f (matrixBit h false w) else 0)

theorem twoZeros_swap {h y : Site (d+1)} (hne : y ≠ h) (f : (Site (d+1) → Bool) → ℝ) :
    twoZeros y h f = twoZeros h y f := by
  unfold twoZeros
  rw [← Equiv.sum_comp (swapMatrix h y) (fun w => fair _ w *
    (if matrixBit y false w h = false then 2 * f (matrixBit y false w) else 0))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [swapMatrix_event hne]
  split
  · rename_i hz
    rw [swapMatrix_eq hne w hz]
    rfl
  · rfl

/-- Full exchange symmetry for any statistic of the two sites and the
matrix with both entries zero. No corresponding claim for answer one. -/
theorem swapSites_twoZeros (d : Nat)
    (F : Site (d+1) → Site (d+1) → (Site (d+1) → Bool) → ℝ) :
    ∑ h, ∑ k : Site d, twoZeros h (inactive h k) (F (inactive h k) h) / ((d+1:ℝ)^2*d^2) =
    ∑ h, ∑ k : Site d, twoZeros h (inactive h k) (F h (inactive h k)) / ((d+1:ℝ)^2*d^2) := by
  refine Eq.trans ?_ (swapSites_uniform d (fun h y => twoZeros h y (F h y)))
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
  have hn : inactive h k ≠ h := fun he => (inactive_ne h k).1 (congrArg Prod.fst he)
  rw [twoZeros_swap hn]

end
end Reach285.Reweight
