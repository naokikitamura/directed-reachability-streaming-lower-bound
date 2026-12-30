import Reach285.InputSize

/-!
Communication budgets on the v7 subsequence. All constants are fixed before
the threshold is chosen. The argument is in natural numbers throughout,
including the conversion of the official logSize and the pass-counter width.
-/
namespace Reach285
open AtlasA

/-- A dyadic interval estimate used to absorb a polynomial into 2^k. -/
theorem square_le_two_pow (j : Nat) (hj : 6 ≤ j) : (j+1)^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2]
    have h : (j+1+1)^2 ≤ (j+1)^2 * 2 := by nlinarith
    exact h.trans (Nat.mul_le_mul_right 2 ih)

/-- Explicit (deliberately coarse) threshold for an arbitrary monomial. -/
theorem monomial_le_two_pow (A d k : Nat) (hk : 2^(A+d+6) ≤ k) : A*k^d ≤ 2^k := by
  have hk0 : k ≠ 0 := (lt_of_lt_of_le (Nat.pow_pos (by decide)) hk).ne'
  have hj : A+d+6 ≤ k.log2 := (Nat.le_log2 hk0).mpr hk
  have hpow : 2^k.log2 ≤ k := (Nat.le_log2 hk0).mp le_rfl
  have he : A + (k.log2+1)*d ≤ k := by
    calc
      _ ≤ (k.log2+1)*A + (k.log2+1)*d :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
      _ = (k.log2+1)*(A+d) := (Nat.mul_add ..).symm
      _ ≤ (k.log2+1)^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ 2^k.log2 := square_le_two_pow _ (by omega)
      _ ≤ k := hpow
  calc
    A*k^d ≤ 2^A * (2^(k.log2+1))^d :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_log2_self.le d)
    _ = 2^(A+(k.log2+1)*d) := by rw [Nat.pow_add 2 A, Nat.pow_mul 2 _ d]
    _ ≤ 2^k := Nat.pow_le_pow_right (by decide) he

/-- Closure under the operations used in the budget, without having to
expand the coefficients of the resulting polynomial. -/
def PolyBound (f : Nat → Nat) : Prop := ∃ A d : Nat, ∀ k ≥ 1, f k ≤ A*k^d

namespace PolyBound
variable {f g : Nat → Nat}

theorem const (c : Nat) : PolyBound (fun _ => c) :=
  ⟨c, 0, by intro k _; simp⟩

theorem linear : PolyBound (fun k => k) :=
  ⟨1, 1, by intro k _; simp⟩

theorem add (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun k => f k + g k) := by
  obtain ⟨A,d,ha⟩ := hf
  obtain ⟨B,e,hb⟩ := hg
  refine ⟨A+B,d+e,?_⟩
  intro k hk
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((ha k hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))))
    ((hb k hk).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))))

theorem mul (hf : PolyBound f) (hg : PolyBound g) : PolyBound (fun k => f k * g k) := by
  obtain ⟨A,d,ha⟩ := hf
  obtain ⟨B,e,hb⟩ := hg
  refine ⟨A*B,d+e,?_⟩
  intro k hk
  rw [pow_add, mul_mul_mul_comm A B]
  exact Nat.mul_le_mul (ha k hk) (hb k hk)

theorem pow (hf : PolyBound f) (e : Nat) : PolyBound (fun k => f k ^ e) := by
  obtain ⟨A,d,ha⟩ := hf
  refine ⟨A^e,d*e,?_⟩
  intro k hk
  rw [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (ha k hk) _

theorem eventually_le_two_pow (hf : PolyBound f) :
    ∃ k₀ : Nat, ∀ k ≥ k₀, f k ≤ 2^k := by
  obtain ⟨A,d,ha⟩ := hf
  refine ⟨2^(A+d+6), ?_⟩
  intro k hk
  exact (ha k (le_trans (Nat.pow_pos (by decide)) hk)).trans (monomial_le_two_pow A d k hk)

end PolyBound

/-- Remove the single factor n in the space budget. No lower bound on P,
S, C or K is required. -/
theorem record_scale (K P C n L a : Nat) (hn : 1 ≤ n) :
    3*L+3 + 2*P * (K*(C*n*L^a+1)+4*L+(P+1).log2+7) ≤
    n * (3*L+3 + 2*P * (K*(C*L^a+1)+4*L+(P+1)+7)) := by
  have hm (z : Nat) := Nat.le_mul_of_pos_left z hn
  calc
    _ ≤ n*(3*L+3) + 2*P * (K*(C*n*L^a+n*1)+n*(4*L)+n*(P+1)+n*7) :=
      Nat.add_le_add (hm _) (Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl (hm 1))) (hm _))
          ((Nat.log2_le_self _).trans (hm _))) (hm _)))
    _ = _ := by ring

/-- Simultaneous round and bit estimates, specialized to the actual logSize.
The final estimate allows the v7 budget of n * 2^(8192*k) bits. -/
theorem public_budget (C a b K : Nat) :
    ∃ k₀ : Nat, ∀ k ≥ k₀,
      let n := 2^(393216*k)
      let S := C*n*logSize n^a
      let P := C*logSize n^b
      2*P+1 ≤ 2^k ∧
      3*logSize n+3 + 2*P*(K*(S+1)+4*logSize n+(P+1).log2+7) ≤ n*2^(8192*k) := by
  let L := fun k : Nat => 393216*k+1
  let passes := fun k => C*(L k)^b
  let space := fun k => C*(L k)^a
  have hL : PolyBound L :=
    ((PolyBound.const 393216).mul PolyBound.linear).add (PolyBound.const 1)
  have hP : PolyBound passes := (PolyBound.const C).mul (hL.pow b)
  have hS : PolyBound space := (PolyBound.const C).mul (hL.pow a)
  have hR : PolyBound (fun k => 2*passes k+1) :=
    ((PolyBound.const 2).mul hP).add (PolyBound.const 1)
  have hW : PolyBound (fun k => K*(space k+1)+4*L k+(passes k+1)+7) :=
    ((((PolyBound.const K).mul (hS.add (PolyBound.const 1))).add
      ((PolyBound.const 4).mul hL)).add (hP.add (PolyBound.const 1))).add (PolyBound.const 7)
  have hB : PolyBound (fun k => 3*L k+3 + 2*passes k*(K*(space k+1)+4*L k+(passes k+1)+7)) :=
    (((PolyBound.const 3).mul hL).add (PolyBound.const 3)).add
      (((PolyBound.const 2).mul hP).mul hW)
  obtain ⟨r,hr⟩ := hR.eventually_le_two_pow
  obtain ⟨s,hs⟩ := hB.eventually_le_two_pow
  refine ⟨max 1 (max r s), ?_⟩
  intro k hk
  dsimp only
  rw [logSize_two_pow (show 0 < 393216*k by omega)]
  refine ⟨hr k (by omega), ?_⟩
  apply (record_scale K (passes k) C _ (L k) a (Nat.pow_pos (by decide))).trans
  exact Nat.mul_le_mul_left _ ((hs k (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega)))

end Reach285
