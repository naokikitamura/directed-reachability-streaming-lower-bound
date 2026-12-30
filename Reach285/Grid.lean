import Reach285.Resample
import Reach285.Hellinger

/-! An alternative to the logarithmic quantizer of v7, p. 7, when η = 1/N.
Rounding each local ratio down on a grid of mesh 1/N², up to N, costs
at most 3m+1 bits per party for N = 2^m. A ratio larger than N gives code 0,
also used for ratios below 1/N². Both cases have zero acceptance probability.
The final bit is Alice's decision with probability computed from both codes. -/
namespace Reach285.Correction
noncomputable section
open OutputGap

abbrev Code (N : Nat) := Fin (N^3 + 1)

def encode (N : Nat) (u : ℝ) : Code N :=
  if h : u ≤ N then
    ⟨⌊u*(N:ℝ)^2⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le (by
      push_cast
      rw [show (N:ℝ)^3 = (N:ℝ)*(N:ℝ)^2 by ring]
      exact mul_le_mul_of_nonneg_right h (sq_nonneg _)))⟩
  else 0

def decode {N : Nat} (i : Code N) : ℝ := (i.val : ℝ) / (N:ℝ)^2

def accept {N : Nat} (i j : Code N) : ℝ := min 1 (decode i * decode j)

theorem code_fits (m : Nat) : Fits (Code (2^m)) (3*m + 1) := by
  rw [Fits, Fintype.card_fin, ← pow_mul, Nat.mul_comm m 3, pow_succ]
  have h := Nat.two_pow_pos (3*m)
  omega

theorem correction_fits (m : Nat) : Fits (Code (2^m) × Code (2^m) × Bool) (8*m + 64) := by
  have h := (code_fits m).pair ((code_fits m).pair (show Fits Bool 1 by simp [Fits]))
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

variable {N : Nat} {u v : ℝ}

theorem decode_nonneg (i : Code N) : 0 ≤ decode i := by
  unfold decode
  positivity

theorem decode_le (hN : 0 < N) (hu : 0 ≤ u) : decode (encode N u) ≤ u := by
  rw [encode]
  split
  · exact (div_le_iff₀ (by positivity : 0 < (N:ℝ)^2)).mpr
      (Nat.floor_le (mul_nonneg hu (sq_nonneg _)))
  · simpa [decode] using hu

theorem quant_error (hN : 0 < N) (hu : u ≤ N) :
    u - decode (encode N u) ≤ (1/(N:ℝ))^2 := by
  rw [encode, dif_pos hu, decode, div_pow, one_pow]
  apply sub_le_iff_le_add.mpr
  rw [← add_div]
  apply (le_div_iff₀ (by positivity : 0 < (N:ℝ)^2)).mpr
  rw [add_comm]
  exact (Nat.lt_floor_add_one _).le

theorem accept_nonneg (i j : Code N) : 0 ≤ accept i j :=
  le_min zero_le_one (mul_nonneg (decode_nonneg i) (decode_nonneg j))

theorem accept_le (hN : 0 < N) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    accept (encode N u) (encode N v) ≤ min 1 (u*v) :=
  min_le_min le_rfl (mul_le_mul (decode_le hN hu) (decode_le hN hv) (decode_nonneg _) hu)

theorem accept_error (hN : 0 < N) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (bu : inBand (1/N) u) (bv : inBand (1/N) v) :
    min 1 (u*v) ≤ accept (encode N u) (encode N v) + 2*(1/N) := by
  have hu' : u ≤ N := by simpa using bu.2
  have hv' : v ≤ N := by simpa using bv.2
  have h₁ := mul_le_mul (quant_error hN hu') hv' hv (sq_nonneg _)
  have h₂ := mul_le_mul (quant_error hN hv') ((decode_le hN hu).trans hu')
    (decode_nonneg _) (sq_nonneg _)
  have h₃ : (1/(N:ℝ))^2 * N = 1/N := by field_simp
  have h₄ : 0 < 1/(N:ℝ) := by positivity
  unfold accept
  rcases le_total 1 (decode (encode N u) * decode (encode N v)) with h | h
  · rw [min_eq_left h]
    linarith [min_le_left 1 (u*v)]
  · rw [min_eq_right h]
    linarith [min_le_right 1 (u*v)]

theorem accept_le_one (i j : Code N) : accept i j ≤ 1 := min_le_left _ _

variable {α β τ : Type} [Fintype α] [Fintype β] {P : α → β → τ}
  {μ μ' : α → ℝ} {ν ν' : β → ℝ}

/-- Fixed public data and central inputs are suppressed. The two codewords
depend on separate consistency predicates, and neither uses the other word. -/
def rate (d : RectSplit P) (N : Nat) (μ μ' : α → ℝ) (ν ν' : β → ℝ) (t : τ) : ℝ :=
  accept (encode N (localRatio μ μ' (d.left t))) (encode N (localRatio ν ν' (d.right t)))

theorem rate_le_overlap (d : RectSplit P) (hN : 0 < N)
    (hμ : IsLaw μ) (hν : IsLaw ν) (hμ' : IsLaw μ') (hν' : IsLaw ν') (t : τ) :
    rectLaw μ' ν' P t * rate d N μ μ' ν ν' t ≤ min (rectLaw μ ν P t) (rectLaw μ' ν' P t) := by
  rw [← d.overlap hμ.nonneg hν.nonneg hμ'.nonneg hν'.nonneg t]
  exact mul_le_mul_of_nonneg_left
    (accept_le hN (localRatio_nonneg hμ.nonneg hμ'.nonneg _)
      (localRatio_nonneg hν.nonneg hν'.nonneg _))
    (rectLaw_nonneg hμ'.nonneg hν'.nonneg _ _)

/-- Equation (3) for the grid rule, with a loss of 4/N. -/
theorem grid_mass [Fintype τ] (d : RectSplit P) (hN : 0 < N)
    (hμ : IsLaw μ) (hν : IsLaw ν) (hμ' : IsLaw μ') (hν' : IsLaw ν') :
    1 - tv (rectLaw μ ν P) (rectLaw μ' ν' P) - 4*(1/N) ≤
      ∑ t, rectLaw μ' ν' P t * rate d N μ μ' ν ν' t := by
  have hu t := localRatio_nonneg hμ.nonneg hμ'.nonneg (d.left t)
  have hv t := localRatio_nonneg hν.nonneg hν'.nonneg (d.right t)
  exact accepted_mass (by positivity)
    (rectLaw_normalized hμ.mass hν.mass P) (rectLaw_normalized hμ'.mass hν'.mass P)
    (rectLaw_nonneg hμ'.nonneg hν'.nonneg P) hu hv (fun t => accept_nonneg _ _)
    (d.expected_left_ratio_le μ' hμ.nonneg hν'.nonneg hμ.mass hν'.mass)
    (d.expected_right_ratio_le ν' hμ'.nonneg hν.nonneg hμ'.mass hν.mass)
    (d.overlap hμ.nonneg hν.nonneg hμ'.nonneg hν'.nonneg)
    (fun t => accept_error hN (hu t) (hv t))

/-- Pointwise domination after independently redrawing each party's state
and running any continuation indexed by the retained transcript t. -/
theorem grid_continuation {Z : Type*} (d : RectSplit P) (hN : 0 < N)
    (hμ : IsLaw μ) (hν : IsLaw ν) (hμ' : IsLaw μ') (hν' : IsLaw ν')
    (k : τ → α → β → Z) (t : τ) (z : Z) :
    (rectLaw μ' ν' P t * rate d N μ μ' ν ν' t) *
      rectLaw (resample μ (d.left t)) (resample ν (d.right t)) (k t) z ≤
      rectLaw μ ν (fun x y => (P x y, k (P x y) x y)) (t,z) :=
  d.accepted_le hμ.nonneg hν.nonneg
    (a := fun r => rectLaw μ' ν' P r * rate d N μ μ' ν ν' r)
    (fun r => (rate_le_overlap d hN hμ hν hμ' hν' r).trans (min_le_left _ _)) k t z

end
end Reach285.Correction
