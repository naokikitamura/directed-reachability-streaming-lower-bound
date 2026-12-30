import Reach285.BaseCosts
import Reach285.MarkedLaw
import Reach285.SwapSites
import Reach285.BaseBound

/-! The common two-site experiment, with the full unforced mark array
retained as a label. No entropy is charged for the artificial inputs. -/
namespace Reach285.Base
noncomputable section
open Reweight Matching OutputGap

variable {d : Nat} {R X Z Y A B : Type}
  [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B]

abbrev Label (R : Type) (d : Nat) := Ctx R d × Site d × Config (d+1)

namespace Proc
variable (π : Proc d R X Z Y A B)

def leftFix (t : Label R d) (z : Bool) (b : MatrixIn (d+1)) : X → ℝ :=
  mixture (prior (d+1)) (fun x => π.f t.1.1
    (pin t.1.2 (inactive t.1.2 t.2.1) (true,true) (true,true) (alice t.2.2 x))
    (setEntry t.1.2 z (setEntry (inactive t.1.2 t.2.1) false b)))

def rightFix (t : Label R d) (u v : Bool) : Z → ℝ :=
  mixture (prior (d+1)) (fun x => π.g t.1.1
    (pin t.1.2 (inactive t.1.2 t.2.1) (u,u) (v,v) (bob t.2.2 x)))

def pinned (t : Label R d) (z u v : Bool) (b : MatrixIn (d+1)) : Y × A → ℝ :=
  rectLaw (π.leftFix t z b) (π.rightFix t u v) (π.transcript t.1.1)

def transfer (t : Label R d) : Transfer X Z (Y × A) where
  left z := mixture (matrixPrior (d+1)) (π.leftFix t z)
  right b := if b then π.rightFix t false true else π.rightFix t true false
  both := π.rightFix t true true
  proc := π.transcript t.1.1
  left_law z := (matrixPrior_law _).mix (fun _ => (prior_law _).mix (fun _ => π.f_law ..))
  right_law b := by cases b <;> exact (prior_law _).mix (fun _ => π.g_law ..)
  both_law := (prior_law _).mix (fun _ => π.g_law ..)
  rect := π.transcript_rect _

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem atSite_eq (t : Label R d) (b z : Bool) :
    (π.transfer t).atSite b z = mixture (matrixPrior (d+1)) (fun m => π.pinned t z (!b) b m) := by
  cases b <;>
    exact rectLaw_mix_left _ _ (π.transcript_rect _)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem middle_eq (t : Label R d) :
    (π.transfer t).middle = mixture (matrixPrior (d+1)) (fun m => π.pinned t false true true m) :=
  rectLaw_mix_left _ _ (π.transcript_rect _)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem leftFix_eq (t : Label R d) (b : MatrixIn (d+1)) :
    π.leftFix t false b =
      leftPair (π.inputA (t.1, setEntry (inactive t.1.2 t.2.1) false b))
        (shrink t.1.2 t.2.2) t.2.1.1 t.2.1.2 (true,true) := by
  funext y
  simp only [leftFix, leftPair, mixture, inputA, pin_shrink]
  exact active_ignore t.1.2 (fun x => π.f t.1.1
    (extend t.1.2 (true,true) (put t.2.1.1 t.2.1.2 (true,true) (alice (shrink t.1.2 t.2.2) x)))
    (setEntry t.1.2 false (setEntry (inactive t.1.2 t.2.1) false b)) y)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem rightFix_eq (t : Label R d) (v : Bool) :
    π.rightFix t true v =
      rightPair (π.inputB (t.1, fun _ => false)) (shrink t.1.2 t.2.2)
        t.2.1.1 t.2.1.2 (v,v) := by
  funext y
  simp only [rightFix, rightPair, mixture, inputB, pin_shrink]
  exact active_ignore t.1.2 (fun x => π.g t.1.1
    (extend t.1.2 (true,true) (put t.2.1.1 t.2.1.2 (v,v) (bob (shrink t.1.2 t.2.2) x))) y)

def switchTrial (t : Label R d) (b : MatrixIn (d+1)) : Trial (MatrixCtx R d) d :=
  ((t.1,b),t.2.1.1,t.2.1.2,shrink t.1.2 t.2.2)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem pinned_switch (t : Label R d) (b : MatrixIn (d+1)) (v : Bool) :
    π.pinned t false true v b =
    switchChannel π.inputA π.inputB (fun t => π.pre t.1.1) (fun t => π.sendA t.1.1)
      (forceMatrixContext (switchTrial t b)) v := by
  rw [pinned, π.leftFix_eq, π.rightFix_eq]
  rfl

def swapLabel (t : Label R d) : Label R d :=
  ((t.1.1,inactive t.1.2 t.2.1),reverseIndex t.1.2 t.2.1,t.2.2)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem pinned_swap (t : Label R d) (b : MatrixIn (d+1)) (u v : Bool) :
    π.pinned t false u v b = π.pinned (swapLabel t) false v u b := by
  have hr := (inactive_ne t.1.2 t.2.1).1
  have hc := (inactive_ne t.1.2 t.2.1).2
  have he : t.1.2 ≠ inactive t.1.2 t.2.1 := fun h => hr (congrArg Prod.fst h.symm)
  unfold pinned leftFix rightFix
  simp only [swapLabel,inactive_reverseIndex]
  simp only [pin_comm (Ne.symm hr) (Ne.symm hc), setEntry_comm he]

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem pinned_mixture (t : Label R d) (z u v : Bool) (b : MatrixIn (d+1)) :
    π.pinned t z u v b = mixture (prior (d+1)) (fun x => π.rawRun π.transcript t.1.1
      (pin t.1.2 (inactive t.1.2 t.2.1) (true,true) (true,true) (alice t.2.2 x),
       setEntry t.1.2 z (setEntry (inactive t.1.2 t.2.1) false b),
       pin t.1.2 (inactive t.1.2 t.2.1) (u,u) (v,v) (bob t.2.2 x))) := by
  exact (marked_rect_mixture t.2.2
    (fun x => π.f t.1.1 (pin t.1.2 (inactive t.1.2 t.2.1) (true,true) (true,true) x)
      (setEntry t.1.2 z (setEntry (inactive t.1.2 t.2.1) false b)))
    (fun x => π.g t.1.1 (pin t.1.2 (inactive t.1.2 t.2.1) (u,u) (v,v) x))
    (π.transcript_rect t.1.1)).symm

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem forced_original (t : Label R d) (z : Bool) :
    (π.transfer t).atSite false z =
    mixture (matrixPrior (d+1)) (fun b => mixture (prior (d+1)) (fun x =>
      π.rawRun π.transcript t.1.1
        (visibleA t.1.2 (put (inactive t.1.2 t.2.1).1 (inactive t.1.2 t.2.1).2 (true,true) t.2.2)
          (put (inactive t.1.2 t.2.1).1 (inactive t.1.2 t.2.1).2 (true,true) x),
         setEntry t.1.2 z (setEntry (inactive t.1.2 t.2.1) false b),
         visibleB t.1.2 (put (inactive t.1.2 t.2.1).1 (inactive t.1.2 t.2.1).2 (true,true) t.2.2)
          (put (inactive t.1.2 t.2.1).1 (inactive t.1.2 t.2.1).2 (true,true) x)))) := by
  rw [π.atSite_eq]
  apply congrArg (mixture (matrixPrior (d+1)))
  funext b
  rw [π.pinned_mixture]
  apply congrArg (mixture (prior (d+1)))
  funext x
  apply congrArg (π.rawRun π.transcript t.1.1)
  have hr := (inactive_ne t.1.2 t.2.1).1
  have hc := (inactive_ne t.1.2 t.2.1).2
  simp only [Bool.not_false, visibleA, visibleB, alice_put, bob_put, Bool.true_and, Bool.not_true, Bool.false_and]
  rw [pin_comm (Ne.symm hr) (Ne.symm hc) (true,true) (true,true),
    pin_comm (Ne.symm hr) (Ne.symm hc) (true,true) (false,false)]
  rfl

/-- The old active site is the read location after changing the active
site. Marks and free bits at that old site are forced to Alice and one. -/
def readTrial (t : Label R d) (x : Config (d+1)) :
    ForceBits.Context (Ctx R d) d × Site d :=
  (((t.1.1,inactive t.1.2 t.2.1),shrink (inactive t.1.2 t.2.1) t.2.2,
    shrink (inactive t.1.2 t.2.1) x),reverseIndex t.1.2 t.2.1)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem atSite_read [Fintype R] (t : Label R d) (z : Bool) :
    (π.transfer t).atSite true z =
      mixture (prior (d+1)) (fun x => entryChannel π.matrixRun
        ((ForceBits.overwrite (readTrial t x)).1,t.1.2) z) := by
  rw [π.atSite_eq]
  have hm (x : Config (d+1)) : entryChannel π.matrixRun
      ((ForceBits.overwrite (readTrial t x)).1,t.1.2) z =
      mixture (matrixPrior (d+1)) (fun b =>
        π.matrixRun (ForceBits.overwrite (readTrial t x)).1 (setEntry t.1.2 z b)) :=
    entryChannel_overwrite π.matrixRun _ z
  simp only [hm]
  rw [mixture_swap]
  apply congrArg (mixture (matrixPrior (d+1)))
  funext b
  rw [π.pinned_mixture]
  apply congrArg (mixture (prior (d+1)))
  funext x
  have hr := (inactive_ne t.1.2 t.2.1).1
  have hc := (inactive_ne t.1.2 t.2.1).2
  have he : t.1.2 ≠ inactive t.1.2 t.2.1 := fun h => hr (congrArg Prod.fst h.symm)
  simp only [Bool.not_true, readTrial, ForceBits.overwrite, matrixRun, pairRaw]
  apply congrArg (π.rawRun π.transcript t.1.1)
  rw [setEntry_comm he, pin_comm (Ne.symm hr) (Ne.symm hc) (true,true) (true,true),
    pin_comm (Ne.symm hr) (Ne.symm hc) (false,false) (true,true)]
  -- The marks and free bits at the overwritten pair produce (11,00).
  have hA := pin_shrink (inactive t.1.2 t.2.1) (reverseIndex t.1.2 t.2.1)
    (true,true) (true,true) (alice t.2.2 x)
  have hB := pin_shrink (inactive t.1.2 t.2.1) (reverseIndex t.1.2 t.2.1)
    (true,true) (false,false) (bob t.2.2 x)
  rw [inactive_reverseIndex] at hA hB
  rw [hA,hB,alice_put,bob_put]
  rfl

/-- Conditional cost before averaging over the shared mark and site label. -/
def switchExpectation (t : Label R d) : ℝ :=
  ∑ b, matrixPrior (d+1) b *
    switchGap π.inputA π.inputB (fun t => π.pre t.1.1) (fun t => π.sendA t.1.1)
      (forceMatrixContext (switchTrial t b))

omit [Fintype B] in
theorem first_switch (t : Label R d) :
    tv ((π.transfer t).atSite false false) ((π.transfer t).middle) ≤
      π.switchExpectation t := by
  rw [π.atSite_eq, π.middle_eq]
  refine (tv_mix_le (matrixPrior_law _) _ _).trans_eq ?_
  unfold switchExpectation
  refine Finset.sum_congr rfl fun b _ => congrArg (matrixPrior (d+1) b * ·) ?_
  simp only [Bool.not_false, π.pinned_switch]
  rfl

omit [Fintype B] in
theorem second_switch (t : Label R d) :
    tv ((π.transfer t).atSite true false) ((π.transfer t).middle) ≤
      π.switchExpectation (swapLabel t) := by
  have ha : (π.transfer t).atSite true false = (π.transfer (swapLabel t)).atSite false false := by
    rw [π.atSite_eq, π.atSite_eq]
    simp only [Bool.not_true,Bool.not_false,π.pinned_swap t]
  have hb : (π.transfer t).middle = (π.transfer (swapLabel t)).middle := by
    rw [π.middle_eq,π.middle_eq]
    simp only [π.pinned_swap t]
  rw [ha,hb]
  exact π.first_switch _

def readExpectation (t : Label R d) : ℝ :=
  ∑ x : Config (d+1), prior (d+1) x *
    tv (entryChannel π.matrixRun ((ForceBits.overwrite (readTrial t x)).1,t.1.2) false)
       (entryChannel π.matrixRun ((ForceBits.overwrite (readTrial t x)).1,t.1.2) true)

omit [Fintype B] in
theorem transfer_local_bound [Fintype R] (t : Label R d) :
    tv ((π.transfer t).atSite false false) ((π.transfer t).atSite false true) ≤
      π.switchExpectation t + π.switchExpectation (swapLabel t) + π.readExpectation t := by
  have hm := move_via_both (νboth := (π.transfer t).both) (π.transfer t).left_law
    ((π.transfer t).right_law false) ((π.transfer t).right_law true) (π.transfer t).rect
  have hr : tv ((π.transfer t).atSite true false) ((π.transfer t).atSite true true) ≤ π.readExpectation t := by
    rw [π.atSite_read,π.atSite_read]
    exact tv_mix_le (prior_law _) _ _
  exact hm.trans (add_le_add (add_le_add (π.first_switch t) (π.second_switch t)) hr)

end Proc
end
end Reach285.Base
