import Reach285.BaseDialogue
import Reach285.CorrectionInfo

/-! The common finite multi-round protocol class for v7 p.6.
Each short dialogue is represented by a rectangular transcript with a
bounded finite alphabet. This allows at least every actual dialogue of
that bit width, so lower bounds for the class apply to those dialogues.
A whole record includes every previously completed simultaneous round. -/
namespace Reach285
noncomputable section
open OutputGap

variable {X Z P C A B : Type}

/-- Append a rectangular block selected by the old public record. -/
def addRect (p : X → Z → P) (q : P → X → Z → C) (x : X) (z : Z) : P × C :=
  (p x z,q (p x z) x z)

theorem Rectangular.addRect {p : X → Z → P} (hp : Rectangular p)
    (q : P → X → Z → C) (hq : ∀ t, Rectangular (q t)) :
    Rectangular (addRect p q) := by
  intro x z x' z' h
  have h₁ : p x z = p x' z' := congrArg Prod.fst h
  have h₂ : q (p x z) x z = q (p x' z') x' z' := congrArg Prod.snd h
  rw [← h₁] at h₂
  unfold Reach285.addRect
  rw [hp h₁,(hq (p x z)) h₂]

theorem Rectangular.map_injective {p : X → Z → P} (hp : Rectangular p)
    {f : P → C} (hf : Function.Injective f) :
    Rectangular (fun x z => f (p x z)) := by
  intro x z x' z' h
  exact congrArg f (hp (hf h))

/-- Prefix through the i-th simultaneous round. Short dialogue of round
i+1 is not part of this trace. -/
abbrev History (P C A B : Type) (i : Nat) := P × (Fin i → C × A × B)

/-- The public seed R and private states X,Z are held fixed across every
round. All messages use fixed finite alphabets; padding allows finite
stage-dependent alphabets to use a common one. -/
structure Rounds (R X Z P C A B : Type) where
  pre : R → X → Z → P
  short : (i : Nat) → R → History P C A B i → X → Z → C
  sendA : (i : Nat) → R → History P C A B i → C → X → A
  sendB : (i : Nat) → R → History P C A B i → C → Z → B
  pre_rect : ∀ r, Rectangular (pre r)
  short_rect : ∀ i r t, Rectangular (short i r t)

variable {R : Type}

namespace Rounds
variable (π : Rounds R X Z P C A B)

def trace : (i : Nat) → R → X → Z → History P C A B i
  | 0, r, x, z => (π.pre r x z,fun j => Fin.elim0 j)
  | i+1, r, x, z =>
    let old := trace i r x z
    let c := π.short i r old x z
    (old.1,Fin.snoc old.2 (c,π.sendA i r old c x,π.sendB i r old c z))

/-- Record immediately before the two messages of round i+1. -/
def before (i : Nat) (r : R) : X → Z → History P C A B i × C :=
  addRect (π.trace i r) (π.short i r)

/-- Include both final messages, without either using the other. -/
def last (i : Nat) (r : R) : X → Z → (History P C A B i × C) × A × B :=
  fun x z => let t := π.before i r x z
    (t,π.sendA i r t.1 t.2 x,π.sendB i r t.1 t.2 z)

def packLast (i : Nat) (t : (History P C A B i × C) × A × B) :
    History P C A B (i+1) :=
  (t.1.1.1, Fin.snoc t.1.1.2 (t.1.2,t.2.1,t.2.2))

theorem packLast_injective (i : Nat) :
    Function.Injective (packLast (P := P) (C := C) (A := A) (B := B) i) := by
  rintro ⟨⟨⟨p,t⟩,c⟩,a,b⟩ ⟨⟨⟨p',t'⟩,c'⟩,a',b'⟩ h
  have h₁ : p = p' := congrArg Prod.fst h
  have h₂ : Fin.snoc (α := fun _ => C × A × B) t (c,a,b) = Fin.snoc (α := fun _ => C × A × B) t' (c',a',b') := congrArg Prod.snd h
  have h₃ : t = t' := by
    funext j
    have hh := congrFun h₂ j.castSucc
    simpa using hh
  have h₄ : (c,a,b) = (c',a',b') := by
    have hh := congrFun h₂ (Fin.last i)
    simpa using hh
  exact Prod.ext (Prod.ext (Prod.ext h₁ h₃) (congrArg Prod.fst h₄))
    (Prod.ext (congrArg (fun t : C × A × B => t.2.1) h₄)
      (congrArg (fun t : C × A × B => t.2.2) h₄))

theorem prefix_succ (i : Nat) (r : R) (x : X) (z : Z) :
    π.trace (i+1) r x z = packLast i (π.last i r x z) := rfl

theorem last_rect {i : Nat} {r : R} (h : Rectangular (π.before i r)) :
    Rectangular (π.last i r) := by
  let Q := addLeft (π.before i r) (fun t x => π.sendA i r t.1 t.2 x)
  have hQ : Rectangular Q := h.addLeft _
  have h₂ := hQ.addRight (fun t z => π.sendB i r t.1.1 t.1.2 z)
  exact h₂.map_injective (Equiv.prodAssoc (History P C A B i × C) A B).injective

theorem prefix_rect (i : Nat) (r : R) : Rectangular (π.trace i r) := by
  induction i with
  | zero =>
    exact (π.pre_rect r).map_injective (f := fun p => (p,fun j : Fin 0 => Fin.elim0 j))
      (fun _ _ h => congrArg Prod.fst h)
  | succ i ih =>
    exact (π.last_rect (ih.addRect _ (π.short_rect i r))).map_injective (packLast_injective i)

theorem before_rect (i : Nat) (r : R) : Rectangular (π.before i r) :=
  (π.prefix_rect i r).addRect _ (π.short_rect i r)

def previous (i : Nat) (t : History P C A B (i+1)) : History P C A B i :=
  (t.1,fun j => t.2 j.castSucc)

theorem previous_prefix (i : Nat) (r : R) (x : X) (z : Z) :
    previous i (π.trace (i+1) r x z) = π.trace i r x z := by
  conv_lhs => rw [trace]
  simp [previous]

end Rounds

end
end Reach285
