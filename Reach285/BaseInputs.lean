import Reach285.BaseMatrix
import Reach285.ForceBits

/-! v7 p.3: visible private input maps. Full arrays have redundant coins at
the active site; removing them gives the same stochastic experiment. -/
namespace Reach285
noncomputable section
open Reweight Matching

def visibleA {G : Nat} (h : Site G) (m x : Config G) : Config G :=
  put h.1 h.2 (true,true) (alice m x)

def visibleB {G : Nat} (h : Site G) (m x : Config G) : Config G :=
  put h.1 h.2 (true,true) (bob m x)

theorem put_extend_active {d : Nat} (h : Site (d+1)) (v u : TwoSite.Pair) (m : Config d) :
    put h.1 h.2 v (extend h u m) = extend h v m := by
  funext i
  apply Prod.ext
  · by_cases e : i = h.1
    · simp [put,extend,e]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    simp [put,extend,e,Fin.insertNth_apply_succAbove]
  · by_cases e : i = h.2
    · simp [put,extend,e]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
    simp [put,extend,e,Fin.insertNth_apply_succAbove]

theorem visibleA_shrink {d : Nat} (h : Site (d+1)) (m x : Config (d+1)) :
    visibleA h m x = extend h (true,true) (alice (shrink h m) (shrink h x)) := by
  funext i
  apply Prod.ext
  · by_cases he : i = h.1
    · simp [visibleA,put,extend,he]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    simp [visibleA,put,alice,shrink,extend,he,Fin.insertNth_apply_succAbove]
  · by_cases he : i = h.2
    · simp [visibleA,put,extend,he]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    simp [visibleA,put,alice,shrink,extend,he,Fin.insertNth_apply_succAbove]

theorem visibleB_shrink {d : Nat} (h : Site (d+1)) (m x : Config (d+1)) :
    visibleB h m x = extend h (true,true) (bob (shrink h m) (shrink h x)) := by
  funext i
  apply Prod.ext
  · by_cases he : i = h.1
    · simp [visibleB,put,extend,he]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    simp [visibleB,put,bob,shrink,extend,he,Fin.insertNth_apply_succAbove]
  · by_cases he : i = h.2
    · simp [visibleB,put,extend,he]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    simp [visibleB,put,bob,shrink,extend,he,Fin.insertNth_apply_succAbove]

def matrixFlip {G : Nat} : Equiv.Perm (MatrixIn G) where
  toFun b s := !(b s)
  invFun b s := !(b s)
  left_inv b := by funext s; simp
  right_inv b := by funext s; simp

theorem fair_split_values {G : Nat} (f : (Coord G → Bool) → ℝ) :
    (∑ w, fair _ w * f w) =
    ∑ m, prior G m * (∑ x, prior G x *
      (∑ b, matrixPrior G b * f (assemble m x (matrixFlip b)))) := by
  rw [fair_split]
  refine Finset.sum_congr rfl fun m _ => congrArg (prior G m * ·) ?_
  refine Finset.sum_congr rfl fun x _ => congrArg (prior G x * ·) ?_
  exact (Equiv.sum_comp matrixFlip (fun b => matrixPrior G b * f (assemble m x b))).symm

def leftView {G : Nat} (a : Config G) (b : MatrixIn G) : FiveLayers.Left G :=
  ⟨fun i => (a i).1, fun j => (a j).2, b⟩

def rightView {G : Nat} (a : Config G) : FiveLayers.Right G :=
  ⟨fun i => (a i).1, fun j => (a j).2⟩

theorem five_left_eq {G : Nat} (h : Site G) (m x : Config G) (b : MatrixIn G) (z : Bool) :
    FiveLayers.left h z (assemble m x (matrixFlip b)) =
      leftView (visibleA h m x) (setEntry h z b) := by
  change FiveLayers.Left.mk _ _ _ = FiveLayers.Left.mk _ _ _
  rw [FiveLayers.Left.mk.injEq]
  refine ⟨?_,?_,?_⟩
  · funext i
    by_cases he : i = h.1
    · simp [pairBits,visibleA,put,he]
    cases hm : (m i).1 <;> cases hx : (x i).1 <;>
      simp [pairBits,assemble,visibleA,put,alice,he,hm,hx]
  · funext i
    by_cases he : i = h.2
    · simp [pairBits,visibleA,put,he]
    cases hm : (m i).2 <;> cases hx : (x i).2 <;>
      simp [pairBits,assemble,visibleA,put,alice,he,hm,hx]
  · funext s
    by_cases he : s = h <;> simp [matrixBit,assemble,matrixFlip,setEntry,he]

theorem five_right_eq {G : Nat} (h : Site G) (m x : Config G) (b : MatrixIn G) :
    FiveLayers.right h (assemble m x (matrixFlip b)) = rightView (visibleB h m x) := by
  change FiveLayers.Right.mk _ _ = FiveLayers.Right.mk _ _
  rw [FiveLayers.Right.mk.injEq]
  refine ⟨?_,?_⟩
  · funext i
    by_cases he : i = h.1
    · simp [pairBits,visibleB,put,he]
    cases hm : (m i).1 <;> cases hx : (x i).1 <;>
      simp [pairBits,assemble,visibleB,put,bob,he,hm,hx]
  · funext i
    by_cases he : i = h.2
    · simp [pairBits,visibleB,put,he]
    cases hm : (m i).2 <;> cases hx : (x i).2 <;>
      simp [pairBits,assemble,visibleB,put,bob,he,hm,hx]

theorem overwrite_assemble {G : Nat} (y : Site G) (m x : Config G) (b : MatrixIn G) :
    Reweight.overwrite (needed y) (assemble m x (matrixFlip b)) =
      assemble (put y.1 y.2 (true,true) m) (put y.1 y.2 (true,true) x)
        (matrixFlip (setEntry y false b)) := by
  funext v
  rcases v with ⟨i,c⟩ | ⟨j,c⟩ | s
  · cases c <;> by_cases he : i = y.1 <;> simp [Reweight.overwrite,needed,assemble,put,he]
  · cases c <;> by_cases he : j = y.2 <;> simp [Reweight.overwrite,needed,assemble,put,he]
  · by_cases he : s = y <;> simp [Reweight.overwrite,needed,assemble,matrixFlip,setEntry,he]

end
end Reach285
