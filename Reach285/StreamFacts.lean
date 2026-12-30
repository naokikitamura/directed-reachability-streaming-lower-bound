import Definitions.Def_TCS500_A_Streams

/-! Local lemmas about the actual TCS-6556 machine. -/
namespace Reach285
open AtlasA AtlasA.Stream
attribute [local instance] Classical.propDecidable

theorem edgeBits_append {n : Nat} (a b : List (Fin n × Fin n)) :
    edgeBits (a ++ b) = edgeBits a ++ edgeBits b := by
  simp [edgeBits]

/-- The left endmarker and Alice's bits do not depend on Bob's block. -/
theorem symbol_first (a b : Bits) (i : Nat) (h : i ≤ a.length) :
    symbolAt (a ++ b) i = symbolAt a i := by
  unfold symbolAt
  split
  · rfl
  · rw [List.getElem?_append_left (by omega)]

/-- Also covers Bob's right endmarker. His local cursor starts at one. -/
theorem symbol_second (a b : Bits) (i : Nat) (h : a.length < i) :
    symbolAt (a ++ b) i = symbolAt b (↑(i - a.length : Nat)) := by
  unfold symbolAt
  rw [if_neg (by omega), if_neg (by omega), List.getElem?_append_right (by omega)]
  rw [show (i : Int).toNat - 1 - a.length = (↑(i - a.length : Nat) : Int).toNat - 1 by omega]

theorem step_done {M : Machine} (p x : Bits) (coin : Bool) (s : St M)
    (hd : s.done = true) : step p x coin s = s := by
  simp [step, hd]

theorem done_stable {M : Machine} {p x : Bits} {c : Nat → Bool} {t : Nat}
    (hd : (atTime M p x c t).done = true) (u : Nat) :
    atTime M p x c (t + u) = atTime M p x c t := by
  induction u with
  | zero => rfl
  | succ u ih => rw [Nat.add_succ, atTime, ih, step_done _ _ _ _ hd]

theorem allBits_length (t : Nat) : (allBits t).length = 2 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [allBits, ih, pow_succ, Nat.mul_two]

/-- Exactly the finite expression inside AtlasA.Stream.prob. -/
noncomputable def successAt (M : Machine) (p x : Bits) (ok : Bits → Prop) (t : Nat) : ℝ :=
  (((allBits t).countP fun c => decide (
    let r := atTime M p x (fun i => c.getD i false) t
    r.done = true ∧ ok r.out.reverse)) : ℝ) / 2^t

theorem exists_successAt {M : Machine} {p x : Bits} {ok : Bits → Prop}
    (hp : (2:ℝ)/3 ≤ prob M p x ok) :
    ∃ t, (7:ℝ)/12 < successAt M p x ok t := by
  by_contra h
  have hu : sSup (Set.range (successAt M p x ok)) ≤ (7:ℝ)/12 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨t, rfl⟩
    exact le_of_not_gt (fun ht => h ⟨t, ht⟩)
  change prob M p x ok ≤ (7:ℝ)/12 at hu
  linarith

end Reach285
