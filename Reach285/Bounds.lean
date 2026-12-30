import Reach285.Window

/-! Bounds on the other fields of the official stream machine. -/
namespace Reach285
open AtlasA AtlasA.Stream
variable {M : Machine}

/-- This invariant does not require a space bound or termination. -/
def Positions (a b : Nat) (s : St M) : Prop :=
  0 ≤ s.par ∧ s.par ≤ (a : Int) + 1 ∧ s.cursor ≤ b + 1 ∧ 1 ≤ s.passes

theorem step_positions {p x : Bits} {s : St M} (hs : Positions p.length x.length s)
    (coin : Bool) : Positions p.length x.length (step p x coin s) := by
  unfold step
  split
  · exact hs
  split
  · exact hs
  · rename_i q d move w m e _
    rcases hs with ⟨_, _, hc, hp⟩
    cases move <;> simp only [Positions]
    · omega
    · omega
    · split_ifs <;> dsimp only <;> omega

theorem atTime_positions (M : Machine) (p x : Bits) (c : Nat → Bool) (t : Nat) :
    Positions p.length x.length (atTime M p x c t) := by
  induction t with
  | zero => simp [atTime, start, Positions]; omega
  | succ t ih => exact step_positions ih (c t)

theorem passBudget_pos {p x : Bits} {S P : Nat} (hr : resource M p x S P true) :
    1 ≤ P := (hr (fun _ => false) 0).2

theorem out_length_le_used (s : St M) : s.out.length ≤ used s true := by
  unfold used
  simpa only [if_true] using (Nat.le_add_left s.out.length
    (M.states.log2+1 + (List.ofFn fun i => (s.hi i - s.lo i + 1).toNat).sum *
      (M.alphabet.log2+1)))

def InWindow (S : Nat) (j : Int) : Prop := -(S : Int) ≤ j ∧ j ≤ (S : Int)

theorem tape_bounds {s : St M} {S : Nat} (hs : TapeOK s) (hu : used s true ≤ S)
    (i : Fin M.tapes) :
    InWindow S (s.h i) ∧ InWindow S (s.lo i) ∧ InWindow S (s.hi i) := by
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hs i
  have hspan := (span_le_used s i).trans hu
  unfold InWindow
  omega

/-- a and b can be common upper bounds on the two lengths for an entire family of inputs. -/
structure Bounded (S P a b : Nat) (s : St M) : Prop where
  pos : Positions a b s
  pass : s.passes ≤ P
  tapes : ∀ i, InWindow S (s.h i) ∧ InWindow S (s.lo i) ∧ InWindow S (s.hi i)
  blank : BlankOutside S s
  output : s.out.length ≤ S

theorem atTime_bounded {p x : Bits} {S P a b : Nat} (hr : resource M p x S P true)
    (ha : p.length ≤ a) (hb : x.length ≤ b) (c : Nat → Bool) (t : Nat) :
    Bounded S P a b (atTime M p x c t) := by
  refine ⟨?_, (hr c t).2, tape_bounds (atTime_tape M p x c t) (hr c t).1,
    atTime_blank hr c t, (out_length_le_used _).trans (hr c t).1⟩
  obtain ⟨h₀, h₁, h₂, h₃⟩ := atTime_positions M p x c t
  exact ⟨h₀, by omega, by omega, h₃⟩

end Reach285
