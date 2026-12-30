import Reach285.RecursiveSamples

/-! Symbolic fixed powers from pp.16–17. On the chosen dyadic
subsequence the floors in (11) are exact: no loss per descent. -/
namespace Reach285.RecGraph
noncomputable section
open Geo

def aLoss : Nat := 6+32768+35876
def bLoss : Nat := 6+35876

theorem pow_two_mul (i j : Nat) : (2:Nat)^i * 2^j = 2^(i+j) :=
  (pow_add 2 i j).symm

theorem pow_two_double (i : Nat) : (2:Nat)^i + 2^i = 2^(i+1) := by
  rw [pow_succ,Nat.mul_two]

theorem mul_powers3 (m x y i j l : Nat)
    (hm : m = 2^i) (hx : x = 2^j) (hy : y = 2^l) :
    m*x*y = 2^(i+j+l) := by
  rw [hm,hx,hy,← pow_add,← pow_add]

theorem mul_powers2 (m x i j : Nat) (hm : m = 2^i) (hx : x = 2^j) :
    m*x = 2^(i+j) := by rw [hm,hx,← pow_add]

theorem denom_left : 64*d H0*F H0 = 2^aLoss :=
  mul_powers3 64 (d H0) (F H0) 6 32768 35876 (by decide) d0 F0

theorem denom_right : 64*F H0 = 2^bLoss :=
  mul_powers2 64 (F H0) 6 35876 (by decide) F0

theorem parent_min : 32*d H0 = 2^(5+32768) :=
  mul_powers2 32 (d H0) 5 32768 (by decide) d0

/-- The largest inner-product fibre in every direction, with a common
number of candidates chosen by the minimum of the fibre sizes. -/
def candidates0 : Nat := candidateCount H0_pos 128

theorem candidates_pos : 0 < candidates0 := count_pos H0_pos

theorem fibre_slots : 128*H0^2+1 ≤ 2^520 := by
  have he : 128*H0^2 = 2^519 := by
    change 2^7*(2^256)^2 = 2^519
    rw [← pow_mul,← pow_add]
  have h1 : 1 ≤ (2:Nat)^519 := Nat.one_le_pow 519 2 (by decide)
  calc
    128*H0^2+1 = 2^519+1 := congrArg (· + 1) he
    _ ≤ 2^519+2^519 := Nat.add_le_add_left h1 _
    _ = 2^520 := pow_two_double 519

theorem mul_cancel_bound {a b t p : Nat} (h : a ≤ b*t) (hb : b ≤ p)
    {c : Nat} (he : p*c = a) (hp : 0 < p) : c ≤ t := by
  have hh := h.trans (Nat.mul_le_mul_right t hb)
  rw [← he] at hh
  exact Nat.le_of_mul_le_mul_left hh hp

theorem candidates_bound : 2^32248 ≤ candidates0 := by
  have h := count_bound (p := 128) H0_pos
  have hd : H0^128 = (2:Nat)^32768 := d0
  have he := (pow_two_mul 520 32248).trans hd.symm
  exact mul_cancel_bound h fibre_slots he (Nat.pow_pos (by decide : 0 < (2:Nat)))

end
end Reach285.RecGraph
