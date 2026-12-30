import Reach285.MatrixCost
import Reach285.Matching

/-!
v7 p.5. At the probed inactive row and column, force both marks to A
and both free bits to one. The four fair choices cost a factor of 16,
even when the numerical indices of the row and column coincide.
-/
namespace Reach285.ForceBits
noncomputable section
open Reweight Matching OutputGap

variable {d : Nat} {F Y : Type} [Fintype F] [Fintype Y]

abbrev Context (F : Type) (d : Nat) := F × Config d × Config d

def baseline (d : Nat) (ν : F → ℝ) (t : Context F d) : ℝ :=
  ν t.1 * (prior d t.2.1 * prior d t.2.2)

theorem baseline_law {ν : F → ℝ} (hν : IsLaw ν) (d : Nat) : IsLaw (baseline d ν) := by
  constructor
  · intro u
    exact mul_nonneg (hν.nonneg _) (mul_nonneg ((prior_law d).nonneg _) ((prior_law d).nonneg _))
  · simp only [baseline, Fintype.sum_prod_type, ← Finset.mul_sum, (prior_law d).mass,
      mul_one, hν.mass]

def selected (s : Site d) (x : Config d) : ℝ :=
  if probe s.1 s.2 x = (true,true) then 4 * prior d x else 0

theorem selected_average (s : Site d) (f : Config d → ℝ) :
    ∑ x, selected s x * f x = ∑ x, prior d x * f (put s.1 s.2 (true,true) x) := by
  have he := pairChannel_joint (fun x (_ : Unit) => f x) s.1 s.2 (true,true) ()
  simp only [TwoSite.unif, pairChannel, mixture, Finset.sum_filter, ← mul_ite_zero] at he
  simp only [selected, ite_mul, zero_mul, mul_assoc, ← mul_ite_zero, ← Finset.mul_sum]
  linarith only [he]

theorem selected_law (s : Site d) : IsLaw (selected s) := by
  constructor
  · intro x
    unfold selected
    split
    · exact mul_nonneg (by norm_num) ((prior_law d).nonneg _)
    · exact le_rfl
  · simpa only [mul_one, (prior_law d).mass] using selected_average s (fun _ => 1)

def forced (d : Nat) (ν : F → ℝ) (u : Context F d × Site d) : ℝ :=
  ν u.1.1 * (selected u.2 u.1.2.1 * selected u.2 u.1.2.2) / (d:ℝ)^2

omit [Fintype F] in
theorem forced_eq (ν : F → ℝ) (u : Context F d × Site d) :
    forced d ν u =
    if probe u.2.1 u.2.2 u.1.2.1 = (true,true) ∧ probe u.2.1 u.2.2 u.1.2.2 = (true,true)
    then 16 * randomSite d (baseline d ν) u else 0 := by
  unfold forced selected randomSite baseline
  by_cases hm : probe u.2.1 u.2.2 u.1.2.1 = (true,true) <;>
    by_cases hx : probe u.2.1 u.2.2 u.1.2.2 = (true,true) <;> simp [hm,hx]
  ring

theorem forced_le (hd : 0 < d) {ν : F → ℝ} (hν : IsLaw ν) (u : Context F d × Site d) :
    forced d ν u ≤ 16 * randomSite d (baseline d ν) u := by
  rw [forced_eq]
  split
  · exact le_rfl
  · exact mul_nonneg (by norm_num) ((randomSite_law hd (baseline_law hν d)).nonneg _)

theorem forced_law (hd : 0 < d) {ν : F → ℝ} (hν : IsLaw ν) : IsLaw (forced d ν) := by
  constructor
  · intro u
    exact div_nonneg (mul_nonneg (hν.nonneg _) (mul_nonneg ((selected_law _).nonneg _)
      ((selected_law _).nonneg _))) (sq_nonneg _)
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    have he (s : Site d) : ∑ t, forced d ν (t,s) = 1 / (d:ℝ)^2 := by
      simp only [forced, Fintype.sum_prod_type, ← Finset.sum_div, ← Finset.mul_sum,
        (selected_law s).mass, hν.mass, mul_one]
    simp only [he, Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    field_simp

/-- The same probability law can be sampled by overwriting just the
tested positions, with the rest of the marks and free bits untouched. -/
def overwrite (u : Context F d × Site d) : Context F d × Site d :=
  let p := put u.2.1 u.2.2 (true,true)
  ((u.1.1, p u.1.2.1, p u.1.2.2), u.2)

theorem forced_average (ν : F → ℝ) (f : Context F d × Site d → ℝ) :
    ∑ u, forced d ν u * f u =
    ∑ u, randomSite d (baseline d ν) u * f (overwrite u) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (fun u : Context F d × Site d =>
    randomSite d (baseline d ν) u * f (overwrite u)), Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [forced, randomSite, baseline, overwrite, Fintype.sum_prod_type,
    div_mul_eq_mul_div, mul_assoc, ← Finset.sum_div, ← Finset.mul_sum, selected_average]

theorem forced_matrix_average (hd : 0 < d) {ν : F → ℝ} (hν : IsLaw ν)
    {K : Context F d → MatrixIn d → Y → ℝ} (hK : ∀ t x, IsLaw (K t x))
    {S : ℝ} (hS : condInfoBits (baseline d ν) (fun _ => matrixPrior d) K ≤ S) :
    ∑ u, forced d ν u * tv (entryChannel K u false) (entryChannel K u true) ≤
      Real.sqrt (32 * Real.log 2 * S) / d :=
  matrix_average hd (baseline_law hν d) (forced_law hd hν) (forced_le hd hν) hK hS

theorem overwrite_matrix_average (hd : 0 < d) {ν : F → ℝ} (hν : IsLaw ν)
    {K : Context F d → MatrixIn d → Y → ℝ} (hK : ∀ t x, IsLaw (K t x))
    {S : ℝ} (hS : condInfoBits (baseline d ν) (fun _ => matrixPrior d) K ≤ S) :
    ∑ u, randomSite d (baseline d ν) u *
      tv (entryChannel K (overwrite u) false) (entryChannel K (overwrite u) true) ≤
      Real.sqrt (32 * Real.log 2 * S) / d := by
  rw [← forced_average ν (fun u => tv (entryChannel K u false) (entryChannel K u true))]
  exact forced_matrix_average hd hν hK hS

end
end Reach285.ForceBits
