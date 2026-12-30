import Reach285.Switch

/-! Finite Pinsker inequality in bits, including zero-mass atoms.
A rational minorant of ln x is proved by repeated square roots. -/
namespace Reach285
noncomputable section
open OutputGap

namespace LogBound

def minor (x : ℝ) : ℝ := (x-1)*(5*x+1)/(2*x*(x+2))
def err (x : ℝ) : ℝ := (x-1)^2/x

theorem minor_square {x : ℝ} (hx : 0 < x) : minor (x^2) ≤ 2 * minor x := by
  have he : 2 * minor x - minor (x^2) =
      (x-1)^4*(5*x+2)/(2*x^2*(x+2)*(x^2+2)) := by
    unfold minor
    field_simp
    ring
  rw [← sub_nonneg, he]
  positivity

theorem err_square {x : ℝ} (hx : 0 < x) : 4 * err x ≤ err (x^2) := by
  have he : err (x^2) - 4 * err x = (x-1)^4/x^2 := by
    unfold err
    field_simp
    ring
  rw [← sub_nonneg, he]
  positivity

theorem initial {x : ℝ} (hx : 0 < x) : minor x - Real.log x ≤ err x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  have he : err x - (minor x + x⁻¹ - 1) = (x-1)^2*(2*x+1)/(2*x*(x+2)) := by
    unfold minor err
    field_simp
    ring
  have hn : 0 ≤ (x-1)^2*(2*x+1)/(2*x*(x+2)) := by positivity
  linarith

theorem scaled (n : Nat) {x : ℝ} (hx : 0 < x) :
    2^n * (minor x - Real.log x) ≤ err x := by
  induction n generalizing x with
  | zero => simpa using initial hx
  | succ n ih =>
    have hy := Real.sqrt_pos.mpr hx
    have hm := minor_square hy
    have he := err_square hy
    rw [Real.sq_sqrt hx.le] at hm he
    have hi := ih hy
    rw [Real.log_sqrt hx.le] at hi
    rw [pow_succ]
    linarith only [hi, he, mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 2^n by positivity)]

theorem minor_le_log {x : ℝ} (hx : 0 < x) : minor x ≤ Real.log x := by
  by_contra! h
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (err x / (minor x - Real.log x))
    (show (1:ℝ) < 2 by norm_num)
  exact (not_lt_of_ge (scaled n hx)) ((div_lt_iff₀ (sub_pos.mpr h)).mp hn)

end LogBound

/-- At zero left mass the proof does not divide by p. -/
theorem pinsker_atom {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 < p → 0 < q) (v : ℝ) :
    p - q + 2*v*|p-q| - (2/3)*v^2*(p+2*q) ≤ p * Real.log (p/q) := by
  rcases hp.eq_or_lt with he | h
  · subst p
    rw [zero_sub, abs_neg, abs_of_nonneg hq, zero_mul]
    nlinarith only [hq, mul_nonneg hq (sq_nonneg (4*v-3))]
  have hk := hs h
  have hc := mul_le_mul_of_nonneg_left (LogBound.minor_le_log (div_pos h hk)) hp
  have he : p * LogBound.minor (p/q) = p - q + 3*(p-q)^2/(2*(p+2*q)) := by
    unfold LogBound.minor
    field_simp
    ring
  rw [he] at hc
  apply le_trans _ hc
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  have hsq := sq_nonneg (3 * |p-q| - 2*v*(p+2*q))
  nlinarith only [hsq, sq_abs (p-q)]

variable {Y : Type} [Fintype Y] {p q : Y → ℝ}

theorem pinsker_bits (hp : IsLaw p) (hq : IsLaw q) (hs : ∀ y, 0 < p y → 0 < q y) :
    tv p q ^ 2 ≤ Real.log 2 * klBits p q / 2 := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    pinsker_atom (hp.nonneg y) (hq.nonneg y) (hs y) (tv p q)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.mass, hq.mass] at he
  rw [klBits, mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  unfold tv at *
  linarith

theorem tv_nonneg (p q : Y → ℝ) : 0 ≤ tv p q := by
  unfold tv
  exact div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

theorem tv_symm (p q : Y → ℝ) : tv p q = tv q p := by
  unfold tv
  exact congrArg (fun x : ℝ => x/2) (Finset.sum_congr rfl (fun i _ => abs_sub_comm _ _))

theorem tv_triangle (p q r : Y → ℝ) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  rw [← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => abs_sub_le _ _ _)) (by norm_num)

def fairBit : Bool → ℝ := fun _ => 1/2

theorem fairBit_law : IsLaw fairBit := by
  constructor
  · intro b; norm_num [fairBit]
  · norm_num [Fintype.sum_bool, fairBit]

/-- v7 p.5, conditioning on F=f. The two conditional transcript laws may
have disjoint supports. Only the mixture must dominate each one. -/
theorem fairBit_information (K : Bool → Y → ℝ) (hK : ∀ b, IsLaw (K b)) :
    tv (K false) (K true) ^ 2 ≤ 2 * Real.log 2 * infoBits fairBit K := by
  let m := mixture fairBit K
  have hm : IsLaw m := fairBit_law.mix hK
  have hk (b : Bool) := pinsker_bits (hK b) hm fun _ hy =>
    mixture_pos fairBit K fairBit_law.nonneg (fun u => (hK u).nonneg)
      (x := b) (by norm_num [fairBit]) hy
  have ht := tv_triangle (K false) m (K true)
  rw [tv_symm m (K true)] at ht
  have hu := pow_le_pow_left₀ (tv_nonneg _ _) ht 2
  have hI : infoBits fairBit K = 1/2 * klBits (K true) m + 1/2 * klBits (K false) m := by
    rw [infoBits, Fintype.sum_bool]
    rfl
  rw [hI]
  nlinarith only [hk false, hk true, hu, sq_nonneg (tv (K false) m - tv (K true) m)]

end
end Reach285
