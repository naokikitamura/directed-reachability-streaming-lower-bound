import Reach285.SelectorSwitch
import Reach285.Grid

/-! Insert the bounded correction into the short block immediately after
takePrefix c. New states and acceptance coins are stored in private finite
tables, so a Rounds protocol with fixed private states can implement
conditional resampling and fresh private randomness. -/
namespace Reach285
noncomputable section
open Correction

namespace ChangeProtocol
variable {R X Z P C A B : Type}

abbrev Journal (N : Nat) := Code N × Code N × Bool
abbrev Left (N c : Nat) (P C A B X : Type) :=
  X × ((History P C A B c → Code N) × ((History P C A B c → X) × (Code N × Code N → Bool)))
abbrev Right (N c : Nat) (P C A B Z : Type) :=
  Z × ((History P C A B c → Code N) × (History P C A B c → Z))

def blank (N : Nat) : Journal N := (0,0,false)

def strip {N : Nat} {i : Nat} (t : History P (Journal N × C) A B i) :
    History P C A B i :=
  (t.1,fun j => ((t.2 j).1.2,(t.2 j).2))

def takePrefix {i : Nat} (c : Nat) (pad : C × A × B) (t : History P C A B i) :
    History P C A B c :=
  (t.1,fun j => if h : j.val < i then t.2 ⟨j.val,h⟩ else pad)

def liftHistory {N : Nat} {i : Nat} (c : Nat) (j : Journal N)
    (t : History P C A B i) : History P (Journal N × C) A B i :=
  (t.1,fun k => ((if k.val = c then j else blank N,(t.2 k).1),(t.2 k).2))

theorem strip_lift {N i : Nat} (c : Nat) (j : Journal N) (t : History P C A B i) :
    strip (liftHistory c j t) = t := rfl

theorem prefix_self {i : Nat} (pad : C × A × B) (t : History P C A B i) :
    takePrefix i pad t = t := by
  refine Prod.ext rfl ?_
  funext j
  simp [takePrefix]

theorem prefix_snoc {i c : Nat} (hc : c ≤ i) (pad : C × A × B)
    (t : History P C A B i) (m : C × A × B) :
    takePrefix c pad (t.1,Fin.snoc t.2 m) = takePrefix c pad t := by
  refine Prod.ext rfl ?_
  funext j
  have hi : j.val < i := lt_of_lt_of_le j.isLt hc
  simp only [takePrefix,dif_pos hi,dif_pos (Nat.lt_succ_of_lt hi)]
  exact Fin.snoc_castSucc (α := fun _ => C × A × B) m t.2 ⟨j.val,hi⟩

def journal {N c : Nat} (t : History P C A B c)
    (x : Left N c P C A B X) (z : Right N c P C A B Z) : Journal N :=
  (x.2.1 t,z.2.1 t,x.2.2.2 (x.2.1 t,z.2.1 t))

theorem journal_rect {N c : Nat} (t : History P C A B c) :
    Rectangular (journal (N := N) (X := X) (Z := Z) t) := by
  intro x z x' z' h
  have hr : z.2.1 t = z'.2.1 t := congrArg (fun q : Journal N => q.2.1) h
  unfold journal
  rw [← hr]

def kept {N i : Nat} (c : Nat) (t : History P (Journal N × C) A B i) : Journal N :=
  if h : c < i then (t.2 ⟨c,h⟩).1.1 else blank N

theorem kept_lift {N i : Nat} (c : Nat) (j : Journal N)
    (t : History P C A B i) (h : c < i) :
    kept c (liftHistory c j t) = j := by simp [kept,liftHistory,h]

def now {N c i : Nat} (pad : C × A × B)
    (t : History P (Journal N × C) A B i) (x : Left N c P C A B X)
    (z : Right N c P C A B Z) : Journal N :=
  if i = c then journal (takePrefix c pad (strip t)) x z else blank N

theorem now_rect {N c i : Nat} (pad : C × A × B)
    (t : History P (Journal N × C) A B i) :
    Rectangular (now (N := N) (c := c) (X := X) (Z := Z) pad t) := by
  unfold Rectangular now
  by_cases h : i = c
  · simp only [if_pos h]
    exact journal_rect (N := N) (X := X) (Z := Z) (takePrefix c pad (strip t))
  · simp only [if_neg h]
    intros; trivial

def allowed {N i : Nat} (c : Nat) (t : History P (Journal N × C) A B i) (j : Journal N) : Bool :=
  if i = c then j.2.2 else (kept c t).2.2

def shortAfter {N c : Nat} (π : Rounds R X Z P C A B) (pad : C × A × B)
    (i : Nat) (r : R) (t : History P (Journal N × C) A B i) (j : Journal N)
    (x : Left N c P C A B X) (z : Right N c P C A B Z) : C :=
  if i < c then π.short i r (strip t) x.1 z.1
  else if allowed c t j then
    π.short i r (strip t) (x.2.2.1 (takePrefix c pad (strip t))) (z.2.2 (takePrefix c pad (strip t)))
  else pad.1

theorem shortAfter_rect {N c : Nat} (π : Rounds R X Z P C A B) (pad : C × A × B)
    (i : Nat) (r : R) (t : History P (Journal N × C) A B i) (j : Journal N) :
    Rectangular (shortAfter (c := c) π pad i r t j) := by
  unfold Rectangular shortAfter
  by_cases h : i < c
  · simp only [if_pos h]
    exact (π.short_rect i r (strip t)).precomp
      (fun x : Left N c P C A B X => x.1) (fun z : Right N c P C A B Z => z.1)
  · cases ha : allowed c t j
    · simp only [if_neg h,Bool.false_eq_true,if_false]
      intros; trivial
    · simp only [if_neg h,if_true]
      exact (π.short_rect i r (strip t)).precomp
        (fun x : Left N c P C A B X => x.2.2.1 (takePrefix c pad (strip t)))
        (fun z : Right N c P C A B Z => z.2.2 (takePrefix c pad (strip t)))

def rounds (N c : Nat) (π : Rounds R X Z P C A B) (pad : C × A × B) :
    Rounds R (Left N c P C A B X) (Right N c P C A B Z) P (Journal N × C) A B where
  pre r x z := π.pre r x.1 z.1
  short i r t := addRect (now pad t) (shortAfter π pad i r t)
  sendA i r t j x :=
    if i < c then π.sendA i r (strip t) j.2 x.1
    else if allowed c t j.1 then π.sendA i r (strip t) j.2 (x.2.2.1 (takePrefix c pad (strip t)))
    else pad.2.1
  sendB i r t j z :=
    if i < c then π.sendB i r (strip t) j.2 z.1
    else if allowed c t j.1 then π.sendB i r (strip t) j.2 (z.2.2 (takePrefix c pad (strip t)))
    else pad.2.2
  pre_rect r := (π.pre_rect r).precomp Prod.fst Prod.fst
  short_rect i r t := (now_rect pad t).addRect _ (shortAfter_rect π pad i r t)

theorem width {u m : Nat} [Fintype C] (hu : Fintype.card C ≤ 2^u) :
    Fintype.card (Journal (2^m) × C) ≤ 2^(u + (8*m+64)) := by
  have h := (correction_fits m).pair (show Fits C u from hu)
  simpa only [Fits, Nat.add_comm (8*m+64) u] using h

/-- Updating a lifted history appends exactly one journal at the switch
and a blank journal everywhere else. -/
theorem lift_snoc {N i : Nat} (c : Nat) (j : Journal N) (t : History P C A B i)
    (m : C × A × B) :
    liftHistory c j (t.1,Fin.snoc t.2 m) =
      ((liftHistory c j t).1,Fin.snoc (liftHistory c j t).2
        ((if i = c then j else blank N,m.1),m.2)) := by
  refine Prod.ext rfl ?_
  funext k
  refine Fin.lastCases ?_ (fun a => ?_) k
  · simp [liftHistory]
  · simp [liftHistory]

/-- Up to and including takePrefix c, the simulator has only added blank
journal fields and executed the comparison protocol on old states. -/
theorem trace_early (N c : Nat) (π : Rounds R X Z P C A B) (pad : C × A × B)
    (i : Nat) (hi : i ≤ c) (r : R) (x : Left N c P C A B X) (z : Right N c P C A B Z) :
    (rounds N c π pad).trace i r x z = liftHistory c (blank N) (π.trace i r x.1 z.1) := by
  induction i with
  | zero =>
    refine Prod.ext rfl ?_
    funext j
    exact Fin.elim0 j
  | succ i ih =>
    have hlt : i < c := by omega
    conv_lhs => rw [Rounds.trace]
    rw [ih (Nat.le_of_lt hlt)]
    conv_rhs => rw [Rounds.trace,lift_snoc]
    simp only [rounds,addRect,now,shortAfter,if_pos hlt,if_neg (Nat.ne_of_lt hlt),strip_lift]

/-- Continue the old parent at an explicitly supplied history. The
padding branch appends a fixed C,A,B instead. -/
def resume (π : Rounds R X Z P C A B) (pad : C × A × B) (r : R)
    (x : X) (z : Z) (d : Bool) {c : Nat} (t : History P C A B c) :
    (n : Nat) → History P C A B (c+n)
  | 0 => t
  | n+1 =>
    let old := resume π pad r x z d t n
    let msg := if d then
      let q := π.short (c+n) r old x z
      (q,π.sendA (c+n) r old q x,π.sendB (c+n) r old q z)
      else pad
    (old.1,Fin.snoc old.2 msg)

theorem resume_true (π : Rounds R X Z P C A B) (pad : C × A × B) (r : R)
    (x : X) (z : Z) (c n : Nat) :
    resume π pad r x z true (π.trace c r x z) n = π.trace (c+n) r x z := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [resume,if_true,ih,Rounds.trace]; rfl

theorem resume_prefix (π : Rounds R X Z P C A B) (pad : C × A × B) (r : R)
    (x : X) (z : Z) (d : Bool) {c : Nat} (t : History P C A B c) (n : Nat) :
    takePrefix c pad (resume π pad r x z d t n) = t := by
  induction n with
  | zero => exact prefix_self pad t
  | succ n ih =>
    rw [resume,prefix_snoc (by omega),ih]

theorem resume_false (π : Rounds R X Z P C A B) (pad : C × A × B) (r : R)
    (x x' : X) (z z' : Z) {c : Nat} (t : History P C A B c) (n : Nat) :
    resume π pad r x z false t n = resume π pad r x' z' false t n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [resume,Bool.false_eq_true,if_false,ih]

/-- Exact trace through every takePrefix after the correction. The two new
states are taken from the tables at the **old** transcript only. The
parent's live continuation does not receive the journal. -/
theorem trace_late (N c : Nat) (π : Rounds R X Z P C A B) (pad : C × A × B)
    (n : Nat) (hn : 0 < n) (r : R) (x : Left N c P C A B X) (z : Right N c P C A B Z) :
    let t := π.trace c r x.1 z.1
    let j := journal t x z
    (rounds N c π pad).trace (c+n) r x z =
      liftHistory c j (resume π pad r (x.2.2.1 t) (z.2.2 t) j.2.2 t n) := by
  dsimp only
  let t := π.trace c r x.1 z.1
  let j := journal t x z
  let q := fun k => resume π pad r (x.2.2.1 t) (z.2.2 t) j.2.2 t k
  change _ = liftHistory c j (q n)
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      have he := trace_early N c π pad c le_rfl r x z
      change (rounds N c π pad).trace (c+1) r x z = _
      conv_lhs => rw [Rounds.trace]
      rw [he]
      simp only [rounds,addRect,now,shortAfter,allowed,
        lt_irrefl,if_false,strip_lift,prefix_self]
      change _ = liftHistory c j (q 1)
      unfold q
      rw [resume,lift_snoc]
      have hneq (k : Fin c) : k.val ≠ c := ne_of_lt k.isLt
      cases hj : (journal (π.trace c r x.1 z.1) x z).2.2 <;> simp [t,j,blank,liftHistory,resume,hneq,hj]
    · have hp : 0 < n := Nat.pos_of_ne_zero h
      have hlt : c < c+n := by omega
      have hne : c+n ≠ c := ne_of_gt hlt
      change (rounds N c π pad).trace ((c+n)+1) r x z = _
      conv_lhs => rw [Rounds.trace]
      rw [ih hp]
      simp only [rounds,addRect,now,shortAfter,allowed,
        if_neg hne,if_neg (Nat.not_lt_of_le (Nat.le_of_lt hlt)),strip_lift,
        kept_lift c j (q n) hlt]
      have hpre : takePrefix c pad (q n) = t := resume_prefix π pad _ _ _ _ _ n
      rw [hpre]
      unfold q
      rw [resume,lift_snoc]
      cases hj : j.2.2 <;> simp [h]

end ChangeProtocol
end
end Reach285
