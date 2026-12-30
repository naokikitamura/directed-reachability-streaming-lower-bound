import Reach285.BaseObservation

/-! Finite public-transcript dialogues and independent private coins.
A speaker may depend on the prefix; padding a stopped branch uses
constant messages. The last two messages are simultaneous. -/
namespace Reach285
noncomputable section
open OutputGap

variable {X Z Y M : Type}

def addChoice (P : X → Z → Y) (speaker : Y → Bool)
    (a : Y → X → M) (b : Y → Z → M) (x : X) (z : Z) : Y × M :=
  (P x z, if speaker (P x z) then a (P x z) x else b (P x z) z)

theorem Rectangular.addChoice {P : X → Z → Y} (hP : Rectangular P)
    (speaker : Y → Bool) (a : Y → X → M) (b : Y → Z → M) :
    Rectangular (addChoice P speaker a b) := by
  intro x z x' z' h
  have h₁ : P x z = P x' z' := congrArg Prod.fst h
  have h₂ := hP h₁
  have hm : (if speaker (P x z) then a (P x z) x else b (P x z) z) =
    (if speaker (P x' z') then a (P x' z') x' else b (P x' z') z') :=
      congrArg Prod.snd h
  unfold Reach285.addChoice
  rw [h₂]
  by_cases hs : speaker (P x z) = true
  · simp [hs]
  · rw [← h₁] at hm
    simpa [hs] using hm.symm

/-- The finite dialogue is a sequence of rounds of arbitrary finite
message alphabets (depending on the stage), each choosing its speaker
from the preceding public transcript. -/
inductive Dialogue (X Z : Type) : Type → Type 1 where
  | empty : Dialogue X Z Unit
  | step {Y M : Type} (p : Dialogue X Z Y) (speaker : Y → Bool)
      (a : Y → X → M) (b : Y → Z → M) : Dialogue X Z (Y × M)

def Dialogue.eval {Y : Type} (p : Dialogue X Z Y) : X → Z → Y :=
  match p with
  | .empty => fun _ _ => ()
  | .step p s a b => addChoice p.eval s a b

theorem Dialogue.rectangular {Y : Type} (p : Dialogue X Z Y) : Rectangular p.eval := by
  induction p with
  | empty => exact Rectangular.const ()
  | step p s a b ih => exact ih.addChoice s a b

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq V]

theorem push_isLaw (f : U → V) {μ : U → ℝ} (hμ : IsLaw μ) :
    IsLaw (push f μ) := by
  constructor
  · intro v
    exact Finset.sum_nonneg fun u _ => hμ.nonneg u
  · have he := Matching.push_expect f μ (fun _ => (1:ℝ))
    simpa only [mul_one,hμ.mass] using he

namespace Base
namespace Proc
open Matching

variable {d : Nat} {R A B CA CB : Type}
  [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z] [Fintype CA] [Fintype CB]

/-- Sample the private coins independently of all inputs. The decoder
can use the local raw data and public seed but not the other raw data
or the analysis-only latent mark. -/
def ofDialogue (μ : CA → ℝ) (ξ : CB → ℝ) (hμ : IsLaw μ) (hξ : IsLaw ξ)
    (decodeA : R → Config (d+1) → MatrixIn (d+1) → CA → X)
    (decodeB : R → Config (d+1) → CB → Z)
    (p : R → Dialogue X Z Y) (a : R → Y → X → A) (b : R → Y → Z → B) :
    Proc d R X Z Y A B where
  f r x m := push (decodeA r x m) μ
  g r z := push (decodeB r z) ξ
  pre r := (p r).eval
  sendA := a
  sendB := b
  f_law _r _x _m := push_isLaw _ hμ
  g_law _r _z := push_isLaw _ hξ
  rectangle r := (p r).rectangular

end Proc
end Base
end
end Reach285
