import Reach285.SplitDraw

/-! Matrix bits on the entire G×G array. The eligible probes only range
over the square excluding the active row and column. There is no need to
reveal the other entries prematurely. -/
namespace Reach285
noncomputable section
open Reweight Matching Independent OutputGap

theorem matrixPrior_fair (G : Nat) (b : MatrixIn G) :
    matrixPrior G b = fair _ b := rfl

def setEntry {G : Nat} (s : Site G) (z : Bool) (b : MatrixIn G) : MatrixIn G :=
  fun t => if t = s then z else b t

def exchangeEntry {G : Nat} (s : Site G) : Equiv.Perm (Bool × MatrixIn G) where
  toFun r := (r.2 s, setEntry s r.1 r.2)
  invFun r := (r.2 s, setEntry s r.1 r.2)
  left_inv r := by
    apply Prod.ext
    · simp [setEntry]
    · funext v; by_cases h : v = s <;> simp [setEntry,h]
  right_inv r := by
    apply Prod.ext
    · simp [setEntry]
    · funext v; by_cases h : v = s <;> simp [setEntry,h]

theorem resample_entry {G : Nat} (s : Site G) (f : MatrixIn G → ℝ) :
    ∑ z, fairBit z * (∑ b, matrixPrior G b * f (setEntry s z b)) =
      ∑ b, matrixPrior G b * f b := by
  have he := Equiv.sum_comp (exchangeEntry s)
    (fun r : Bool × MatrixIn G => fairBit r.1 * (matrixPrior G r.2 * f r.2))
  change (∑ r : Bool × MatrixIn G, fairBit r.1 * (matrixPrior G r.2 *
    f (setEntry s r.1 r.2))) = _ at he
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum] at he
  rw [he, ← Finset.sum_mul, fairBit_law.mass, one_mul]

theorem entry_overwrite {G : Nat} (s : Site G) (z : Bool) (f : MatrixIn G → ℝ) :
    ∑ b, matrixPrior G b * f (setEntry s z b) =
      ∑ b, matrixPrior G b * (if b s = z then 2 * f b else 0) := by
  have he := resample_entry s (fun b => if b s = z then f b else 0)
  have hh (v : Bool) (b : MatrixIn G) : setEntry s v b s = v := by simp [setEntry]
  simp only [hh, mul_ite_zero] at he
  have hsum (v : Bool) :
      (∑ b, if v = z then matrixPrior G b * f (setEntry s v b) else 0) =
      if v = z then ∑ b, matrixPrior G b * f (setEntry s v b) else 0 := by
    by_cases hv : v = z <;> simp [hv]
  simp only [hsum, mul_ite_zero, Fintype.sum_ite_eq'] at he
  have h2 : (∑ b, matrixPrior G b * (if b s = z then 2 * f b else 0)) =
      2 * ∑ b, matrixPrior G b * (if b s = z then f b else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by split <;> ring
  rw [h2]
  -- Keep the indicator in the outer sum so that the two values collapse.
  simp only [fairBit] at he
  have he' : (1/2:ℝ) * (∑ b, matrixPrior G b * f (setEntry s z b)) =
      ∑ b, matrixPrior G b * (if b s = z then f b else 0) := by
    simpa only [mul_ite_zero] using he
  linarith

theorem entryChannel_overwrite {G : Nat} {Θ Y : Type} [Fintype Θ]
    (K : Θ → MatrixIn G → Y → ℝ) (u : Θ × Site G) (z : Bool) :
    entryChannel K u z = mixture (matrixPrior G) (fun b => K u.1 (setEntry u.2 z b)) := by
  funext y
  rw [entryChannel, coordLaw, marg, Finset.sum_filter, mixture, entry_overwrite u.2 z (fun b => K u.1 b y)]
  have hh : (∑ b, matrixPrior G b * (if b u.2 = z then 2 * K u.1 b y else 0)) =
      2 * ∑ b, if b u.2 = z then matrixPrior G b * K u.1 b y else 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by split <;> ring
  rw [hh]
  unfold matrixPrior fairBit
  ring

theorem matrix_probe_bound {d : Nat} {Θ Y : Type} [Fintype Θ] [Fintype Y]
    (h : Θ → Site (d+1)) {ν : Θ → ℝ} (hν : IsLaw ν)
    {K : Θ → MatrixIn (d+1) → Y → ℝ} (hK : ∀ t b, IsLaw (K t b)) :
    ∑ r, randomSite d ν r * infoBits fairBit
        (entryChannel K (r.1,inactive (h r.1) r.2)) ≤
      condInfoBits ν (fun _ => matrixPrior (d+1)) K / (d:ℝ)^2 := by
  rw [randomSite_average ν (fun t i => infoBits fairBit (entryChannel K (t,inactive (h t) i))),
    Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  unfold condInfoBits
  simp only [← Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hν.nonneg t)
  have hi : Function.Injective (inactive (h t)) := by
    intro s₁ s₂ he
    exact Prod.ext (Fin.succAbove_right_injective (congrArg Prod.fst he))
      (Fin.succAbove_right_injective (congrArg Prod.snd he))
  let g := fun i : Site (d+1) => infoBits fairBit (entryChannel K (t,i))
  have hg i : 0 ≤ g i := fairBit_law.info_nonneg (entryChannel_law hK (t,i))
  calc
    _ = ∑ i ∈ Finset.univ.image (inactive (h t)), g i :=
      (Finset.sum_image (fun _ _ _ _ he => hi he)).symm
    _ ≤ ∑ i, g i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hg i)
    _ ≤ _ := sum_infoBits_le (A := fun _ : Site (d+1) => Bool) (fun _ => fairBit)
      (K t) (fun _ => fairBit_law.nonneg) (fun x => (hK t x).nonneg)

theorem matrix_probe_average {d : Nat} {Θ Y : Type} [Fintype Θ] [Fintype Y]
    (hd : 0 < d) (h : Θ → Site (d+1)) {ν : Θ → ℝ} {ρ : Θ × Site d → ℝ}
    (hν : IsLaw ν) (hρ : IsLaw ρ) (hdom : ∀ r, ρ r ≤ 16*randomSite d ν r)
    {K : Θ → MatrixIn (d+1) → Y → ℝ} (hK : ∀ t b, IsLaw (K t b))
    {S : ℝ} (hS : condInfoBits ν (fun _ => matrixPrior (d+1)) K ≤ S) :
    ∑ r, ρ r * tv (entryChannel K (r.1,inactive (h r.1) r.2) false)
      (entryChannel K (r.1,inactive (h r.1) r.2) true) ≤
      Real.sqrt (32 * Real.log 2 * S) / d := by
  have hs := (matrix_probe_bound h hν hK).trans (div_le_div_of_nonneg_right hS (sq_nonneg (d:ℝ)))
  have hc : 0 ≤ 2 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le
  refine (average_cost (randomSite_law hd hν) hρ (by norm_num) hc hdom
    (fun r => fairBit_information _ (entryChannel_law hK (r.1,inactive (h r.1) r.2))) hs).trans_eq ?_
  rw [show 2 * Real.log 2 * (16 * (S / (d:ℝ)^2)) = 32 * Real.log 2 * S / (d:ℝ)^2 by ring,
    Real.sqrt_div' _ (sq_nonneg (d:ℝ)), Real.sqrt_sq (by positivity)]

end
end Reach285
