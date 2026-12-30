import Reach285.Tape

/-! A tape on ℤ can be transmitted by a fixed window, independently of the running time. -/
namespace Reach285
open AtlasA AtlasA.Stream

variable {M : Machine}

def BlankOutside (S : Nat) (s : St M) : Prop :=
  ∀ i j, j < -(S : Int) ∨ (S : Int) < j → s.cells i j = 0

def window (S : Nat) (s : St M) : Fin M.tapes → Fin (2*S+1) → Fin (M.alphabet+1) :=
  fun i j => s.cells i ((j.val : Int) - (S : Int))

/-- An explicit total decoder. Cell zero is at index S, and both endpoints are included. -/
def unwindow (S : Nat) (w : Fin M.tapes → Fin (2*S+1) → Fin (M.alphabet+1)) :
    Fin M.tapes → Int → Fin (M.alphabet+1) :=
  fun i j => if h : j < -(S : Int) ∨ (S : Int) < j then 0
    else w i ⟨(j + (S : Int)).toNat, by omega⟩

theorem unwindow_window {S : Nat} {s : St M} (hs : BlankOutside S s) :
    unwindow (M := M) S (window S s) = s.cells := by
  funext i j
  unfold unwindow
  split
  · exact (hs i j ‹_›).symm
  · simp only [window]
    congr 1
    omega

theorem cells_eq_of_window_eq {S : Nat} {s u : St M}
    (hs : BlankOutside S s) (hu : BlankOutside S u) (h : window S s = window S u) :
    s.cells = u.cells := by
  rw [← unwindow_window hs, ← unwindow_window hu, h]

theorem atTime_blank {p x : Bits} {S P : Nat} (hr : resource M p x S P true)
    (c : Nat → Bool) (t : Nat) : BlankOutside S (atTime M p x c t) :=
  resource_blank hr c t

/-- The two executions may have unrelated inputs, random tapes, times and pass bounds. -/
theorem atTime_cells_eq {p x p' x' : Bits} {S P P' : Nat}
    (hr : resource M p x S P true) (hr' : resource M p' x' S P' true)
    {c c' : Nat → Bool} {t t' : Nat}
    (h : window S (atTime M p x c t) = window S (atTime M p' x' c' t')) :
    (atTime M p x c t).cells = (atTime M p' x' c' t').cells :=
  cells_eq_of_window_eq (atTime_blank hr c t) (atTime_blank hr' c' t') h

end Reach285
