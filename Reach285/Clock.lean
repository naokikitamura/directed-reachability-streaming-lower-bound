import Reach285.Block
import Reach285.Adaptive

/-! Public random tables for the two-block simulation. A row is indexed by
the phase and its column counts steps since the most recent handoff.
The indices are selected from the observed history alone. Even after a halt,
the formal continuation of the computation consumes fresh positions. -/
namespace Reach285
open AtlasA AtlasA.Stream

def clock (M : Machine) (p a b : Bits) (c : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t+1 =>
    if onBob a.length (atTime M p (a ++ b) c (t+1)) =
        onBob a.length (atTime M p (a ++ b) c t) then
      clock M p a b c t + 1
    else 0

theorem clock_le (M : Machine) (p a b : Bits) (c : Nat → Bool) (t : Nat) :
    clock M p a b c t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => rw [clock]; split <;> omega

theorem clock_prefix (M : Machine) (p a b : Bits) {c d : Nat → Bool} {t : Nat}
    (h : ∀ i < t, c i = d i) : clock M p a b c t = clock M p a b d t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h' : ∀ i < t, c i = d i := fun i hi => h i (by omega)
    rw [clock, clock, atTime_prefix M p (a ++ b) h, atTime_prefix M p (a ++ b) h', ih h']

theorem clock_on_block {M : Machine} (p a b : Bits) (c : Nat → Bool) (t d : Nat)
    (side : Bool) (ha : ∀ i ≤ d, blockActive a.length side (atTime M p (a ++ b) c (t+i))) :
    clock M p a b c (t+d) = clock M p a b c t + d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have he := (ha (d+1) le_rfl).2
    rw [Nat.add_succ] at he
    rw [Nat.add_succ, clock, he, (ha d (by omega)).2, if_pos rfl,
      ih (fun i hi => ha i (by omega)), Nat.add_assoc]

theorem clock_reset {M : Machine} (p a b : Bits) (c : Nat → Bool) (t d : Nat)
    (side : Bool) (hs : onBob a.length (atTime M p (a ++ b) c t) = side)
    (ha : ∀ i < d, blockActive a.length side (atTime M p (a ++ b) c (t+i)))
    (hne : onBob a.length (atTime M p (a ++ b) c (t+d)) ≠ side) :
    clock M p a b c (t+d) = 0 := by
  cases d with
  | zero => exact (hne hs).elim
  | succ d =>
    rw [Nat.add_succ] at hne
    rw [Nat.add_succ, clock, (ha d (by omega)).2, if_neg hne]

/-- The position strictly increases in lexicographic order on every execution.
No upper bound on the time to halt is used. -/
theorem phase_clock_lt (M : Machine) (p a b : Bits) (c : Nat → Bool)
    {j t : Nat} (h : j < t) :
    phase a.length (atTime M p (a ++ b) c j) < phase a.length (atTime M p (a ++ b) c t) ∨
    (phase a.length (atTime M p (a ++ b) c j) = phase a.length (atTime M p (a ++ b) c t) ∧
     clock M p a b c j < clock M p a b c t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    have hp := (switches_eq_phase M p a b c t).2
    have hle : phase a.length (atTime M p (a ++ b) c j) <
        phase a.length (atTime M p (a ++ b) c t) ∨
        (phase a.length (atTime M p (a ++ b) c j) = phase a.length (atTime M p (a ++ b) c t) ∧
         clock M p a b c j ≤ clock M p a b c t) := by
      by_cases he : j = t
      · subst j; exact .inr ⟨rfl, le_rfl⟩
      · have := ih (by omega)
        omega
    rw [clock, atTime, phase_step p a b _ _ hp]
    split <;> omega

/-- A rectangular table with one extra slot per coordinate, so that even
zero budgets admit a total query rule. -/
abbrev TableIx (P T : Nat) := Fin (2*P+1) × Fin (T+1)

def lookup {P T : Nat} (w : TableIx P T → Bool) (j i : Nat) : Bool :=
  if h : j < 2*P+1 ∧ i < T+1 then w (⟨j,h.1⟩,⟨i,h.2⟩) else false

theorem lookup_apply {P T : Nat} (w : TableIx P T → Bool) (u : TableIx P T) :
    lookup w u.1.val u.2.val = w u := by
  rw [lookup, dif_pos ⟨u.1.isLt, u.2.isLt⟩]

def pick (M : Machine) (p a b : Bits) (P T : Nat) (hist : Bits) : TableIx P T :=
  let c := fun i => hist.getD i false
  let j := phase a.length (atTime M p (a ++ b) c hist.length)
  let i := clock M p a b c hist.length
  if h : j < 2*P+1 ∧ i < T+1 then (⟨j,h.1⟩,⟨i,h.2⟩) else (0,0)

def readCoins (M : Machine) (p a b : Bits) {P T : Nat} (w : TableIx P T → Bool)
    (i : Nat) : Bool :=
  (Adaptive.read (pick M p a b P T) w T).getD i false

theorem Adaptive.getD_read {I : Type*} (q : Bits → I) (w : I → Bool) {t T : Nat}
    (ht : t < T) : (Adaptive.read q w T).getD t false = w (q (Adaptive.read q w t)) := by
  induction T with
  | zero => omega
  | succ T ih =>
    rw [Adaptive.read]
    by_cases he : t = T
    · subst t
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [Adaptive.read_length]),
        Adaptive.read_length, Nat.sub_self]
      rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [Adaptive.read_length]; omega),
        ← List.getD_eq_getElem?_getD]
      exact ih (by omega)

variable {M : Machine} {p a b : Bits} {S P T : Nat}

/-- The tentative rule recovers the actual phase and clock from a prefix.
On bounded runs the default index is never needed at a queried time. -/
theorem pick_read (hr : resource M p (a ++ b) S P true)
    (w : TableIx P T → Bool) {t : Nat} (ht : t < T) :
    let q := pick M p a b P T
    let u := q (Adaptive.read q w t)
    let c := readCoins M p a b w
    u.1.val = phase a.length (atTime M p (a ++ b) c t) ∧ u.2.val = clock M p a b c t := by
  let q := pick M p a b P T
  let hst := Adaptive.read q w t
  let c := readCoins M p a b w
  have he : ∀ i < t, hst.getD i false = c i := by
    intro i hi
    exact (Adaptive.getD_read q w hi).trans (Adaptive.getD_read q w (hi.trans ht)).symm
  have hj := phase_lt a.length (switches_eq_phase M p a b c t).2 (hr c t).2
  have hi := clock_le M p a b c t
  change (pick M p a b P T hst).1.val = phase a.length (atTime M p (a ++ b) c t) ∧
    (pick M p a b P T hst).2.val = clock M p a b c t
  have hl : hst.length = t := Adaptive.read_length q w t
  dsimp only [pick]
  rw [dif_pos (by
    rw [hl, atTime_prefix M p (a ++ b) he, clock_prefix M p a b he]
    omega)]
  dsimp only
  rw [hl, atTime_prefix M p (a ++ b) he, clock_prefix M p a b he]
  exact ⟨rfl,rfl⟩

theorem pick_fresh (hr : resource M p (a ++ b) S P true) (T : Nat) :
    Adaptive.Fresh (pick M p a b P T) T := by
  intro w t ht j hj he
  obtain ⟨hj₁, hj₂⟩ := pick_read hr w (hj.trans ht)
  obtain ⟨ht₁, ht₂⟩ := pick_read hr w ht
  rw [he, ht₁] at hj₁
  rw [he, ht₂] at hj₂
  have h := phase_clock_lt M p a b (readCoins M p a b w) hj
  omega

theorem readCoins_eq (hr : resource M p (a ++ b) S P true)
    (w : TableIx P T → Bool) {t : Nat} (ht : t < T) :
    let c := readCoins M p a b w
    c t = lookup w (phase a.length (atTime M p (a ++ b) c t)) (clock M p a b c t) := by
  obtain ⟨hj, hi⟩ := pick_read hr w ht
  dsimp only
  rw [← hj, ← hi, lookup_apply]
  exact Adaptive.getD_read (pick M p a b P T) w ht

end Reach285
