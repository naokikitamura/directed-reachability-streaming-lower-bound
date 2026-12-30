import Definitions.Def_TCS500_A_Streams

/-! A configuration can be restricted to the tape intervals in the resource counter.
    This file does not yet construct a bounded communication protocol. -/
namespace Reach285
open AtlasA AtlasA.Stream

def TapeOK {M : Machine} (s : St M) : Prop :=
  ∀ i, s.lo i ≤ 0 ∧ 0 ≤ s.hi i ∧ s.lo i ≤ s.h i ∧ s.h i ≤ s.hi i ∧
    ∀ j, (j < s.lo i ∨ s.hi i < j) → s.cells i j = 0

theorem start_tape (M : Machine) : TapeOK (start M) := by
  simp [TapeOK, start]

theorem step_tape {M : Machine} {s : St M} (hs : TapeOK s)
    (p x : Bits) (coin : Bool) : TapeOK (step p x coin s) := by
  unfold step
  split
  · exact hs
  split
  · exact hs
  · intro i
    obtain ⟨h₁,h₂,h₃,h₄,blank⟩ := hs i
    dsimp only
    refine ⟨(min_le_left _ _).trans h₁, h₂.trans (le_max_left _ _),
      min_le_right _ _, le_max_right _ _, ?_⟩
    intro j hj
    rw [if_neg (by omega)]
    exact blank j (by omega)

theorem atTime_tape (M : Machine) (p x : Bits) (c : Nat → Bool) (t : Nat) :
    TapeOK (atTime M p x c t) := by
  induction t with
  | zero => exact start_tape M
  | succ t ih => exact step_tape ih p x (c t)

theorem span_le_used {M : Machine} (s : St M) (i : Fin M.tapes) :
    (s.hi i - s.lo i + 1).toNat ≤ used s true := by
  let f := fun j => (s.hi j - s.lo j + 1).toNat
  have hmem : f i ∈ List.ofFn f := List.mem_ofFn.mpr ⟨i, rfl⟩
  have hsum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
  have hmul : (List.ofFn f).sum ≤ (List.ofFn f).sum * (M.alphabet.log2 + 1) := by
    rw [Nat.mul_succ]
    omega
  unfold used
  exact hsum.trans (hmul.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))

/-- A fixed window suffices on every execution, for every coin sequence and time. -/
theorem resource_blank {M : Machine} {p x : Bits} {S P : Nat}
    (hr : resource M p x S P true) (c : Nat → Bool) (t : Nat) (i : Fin M.tapes)
    (j : Int) (hj : j < -(S : Int) ∨ (S : Int) < j) :
    (atTime M p x c t).cells i j = 0 := by
  obtain ⟨h₁,h₂,_,_,blank⟩ := atTime_tape M p x c t i
  have hle := (span_le_used (atTime M p x c t) i).trans (hr c t).1
  exact blank j (by omega)

end Reach285
