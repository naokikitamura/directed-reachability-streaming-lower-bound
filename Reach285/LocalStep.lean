import Reach285.StreamFacts

/-!
Simulation on the two contiguous blocks of the actual stream.  No condition
on either block being nonempty is required.  A phase counts the number of
changes of the active party since the start, not the elapsed machine time.
-/
namespace Reach285
open AtlasA AtlasA.Stream

/-- Alice owns cursor zero, Bob owns the right endmarker. -/
def onBob {M : Machine} (cut : Nat) (s : St M) : Bool :=
  decide (cut < s.cursor)

/-- Alice can run the ordinary machine on her block alone. At its last bit a
read reaches the next position, and a rewind still has no effect. -/
theorem step_first {M : Machine} (p a b : Bits) (coin : Bool) (s : St M)
    (h : s.cursor ≤ a.length) :
    step p (a ++ b) coin s = step p a coin s := by
  unfold step
  rw [symbol_first a b _ h, List.length_append]
  cases M.table s.q (symbolAt p s.par) (symbolAt a s.cursor) (fun i => s.cells i (s.h i)) coin with
  | halt => rfl
  | go q pm m w moves e =>
    cases m with
    | hold => rfl
    | read =>
      simp only [Nat.min_eq_right (show s.cursor + 1 ≤ a.length + b.length + 1 by omega),
        Nat.min_eq_right (show s.cursor + 1 ≤ a.length + 1 by omega)]
    | rewind =>
      simp only [if_neg (show s.cursor ≠ a.length + b.length + 1 by omega),
        if_neg (show s.cursor ≠ a.length + 1 by omega)]

/-- Bob only needs the length of Alice's block. The dummy prefix preserves
the absolute cursor and the precise place where rewind becomes effective. -/
def bobStep {M : Machine} (p b : Bits) (cut : Nat) (coin : Bool) (s : St M) : St M :=
  step p (List.replicate cut false ++ b) coin s

theorem step_second {M : Machine} (p a b : Bits) (coin : Bool) (s : St M)
    (h : a.length < s.cursor) :
    step p (a ++ b) coin s = bobStep p b a.length coin s := by
  unfold bobStep step
  rw [symbol_second a b _ h,
    symbol_second (List.replicate a.length false) b s.cursor (by simpa using h)]
  simp only [List.length_append, List.length_replicate]

/-- All changes of the cursor and pass number allowed by the transition table. -/
theorem step_cursor_cases {M : Machine} (p x : Bits) (coin : Bool) (s : St M) :
    let r := step p x coin s
    (r.cursor = s.cursor ∧ r.passes = s.passes) ∨
    (r.cursor = min (x.length + 1) (s.cursor + 1) ∧ r.passes = s.passes) ∨
    (s.cursor = x.length + 1 ∧ r.cursor = 0 ∧ r.passes = s.passes + 1) := by
  unfold step
  split
  · exact .inl ⟨rfl, rfl⟩
  split
  · exact .inl ⟨rfl, rfl⟩
  · rename_i q pm m w moves e _
    cases m with
    | hold => exact .inl ⟨rfl, rfl⟩
    | read => exact .inr (.inl ⟨rfl, rfl⟩)
    | rewind =>
      by_cases h : s.cursor = x.length + 1
      · exact .inr (.inr ⟨h, by simp only [if_pos h], by simp only [if_pos h]⟩)
      · exact .inl ⟨by simp only [if_neg h], by simp only [if_neg h]⟩

def phase {M : Machine} (cut : Nat) (s : St M) : Nat :=
  2 * (s.passes - 1) + if onBob cut s then 1 else 0

theorem phase_start (M : Machine) (cut : Nat) : phase cut (start M) = 0 := by
  simp [phase, onBob, start]

theorem phase_step {M : Machine} (p a b : Bits) (coin : Bool) (s : St M)
    (hp : 1 ≤ s.passes) :
    let r := step p (a ++ b) coin s
    phase a.length r = phase a.length s + if onBob a.length r = onBob a.length s then 0 else 1 := by
  have hc := step_cursor_cases p (a ++ b) coin s
  rw [List.length_append] at hc
  dsimp only [phase]
  cases hb : onBob a.length s <;> cases hb' : onBob a.length (step p (a ++ b) coin s) <;>
    simp only [onBob, decide_eq_false_iff_not, decide_eq_true_eq] at hb hb' <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, if_true, if_false] <;> omega

/-- A bound on the number of phases, independent of the run time. -/
theorem phase_lt {M : Machine} {s : St M} {P : Nat} (cut : Nat)
    (hp : 1 ≤ s.passes) (hP : s.passes ≤ P) :
    phase cut s < 2 * P := by
  unfold phase
  split <;> omega

/-- Even phases belong to Alice and odd phases to Bob. -/
theorem phase_mod_two {M : Machine} (cut : Nat) (s : St M) :
    phase cut s % 2 = if onBob cut s then 1 else 0 := by
  unfold phase
  split <;> omega

/-- The exact count of changes of the active party in the first t steps. -/
def switches (M : Machine) (p a b : Bits) (c : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let atSide := fun i => onBob a.length (atTime M p (a ++ b) c i)
    switches M p a b c t + if atSide (t+1) = atSide t then 0 else 1

theorem switches_eq_phase (M : Machine) (p a b : Bits) (c : Nat → Bool) (t : Nat) :
    switches M p a b c t = phase a.length (atTime M p (a ++ b) c t) ∧
    1 ≤ (atTime M p (a ++ b) c t).passes := by
  induction t with
  | zero => exact ⟨(phase_start M a.length).symm, Nat.le_refl 1⟩
  | succ t ih =>
    rw [switches, atTime, ih.1]
    constructor
    · exact (phase_step p a b (c t) _ ih.2).symm
    · have hc := step_cursor_cases p (a ++ b) (c t) (atTime M p (a ++ b) c t)
      omega

/-- At most 2P contiguous blocks are active, including the initial one.
The count holds on every finite prefix, with no time bound. -/
theorem switches_bound {M : Machine} {p a b : Bits} {S P : Nat}
    (hr : resource M p (a ++ b) S P true) (c : Nat → Bool) (t : Nat) :
    switches M p a b c t + 1 ≤ 2 * P := by
  obtain ⟨he, hp⟩ := switches_eq_phase M p a b c t
  rw [he]
  exact phase_lt a.length hp (hr c t).2

theorem finalOutput_onBob {M : Machine} {p a b : Bits}
    (hf : finalOutput M p (a ++ b)) (c : Nat → Bool) (t : Nat) :
    let s := atTime M p (a ++ b) c t
    (s.done = true ∨ s.out ≠ []) → onBob a.length s = true := by
  intro s h
  have he : s.cursor = (a ++ b).length + 1 := hf c t h
  unfold onBob
  rw [he, List.length_append]
  exact decide_eq_true (by omega)

end Reach285
