import Reach285.MixedCopies

/-! Classification of actual arc witnesses, preserving the selected raw
copy. Unlike the geometry-only Step.classify, this can be used for
the admissibility and unique-selector arguments of Lemma 7. -/
namespace Reach285.RecGraph
noncomputable section
open Geo
variable {H t : Nat} {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}

inductive MixedClass (hh : 0 < H) (S : Fibres 128 H t) (C : Set (Copy H t (.fork A B))) :
    Key H (.fork A B) → Key H (.fork A B) → Prop
  | parent (c : Copy H t (.fork A B)) (hc : c ∈ C) {x y : Parent (Dir H)} (h : ParentArc x y) :
      MixedClass hh S C (parentPoint x c.f) (parentPoint y c.f)
  | enterL (c : Copy H t (.fork A B)) (hc : c ∈ C) (g : Dir H) (k : Fin t) :
      MixedClass hh S C (parentPoint (.l1 g) c.f) (liftL g (startKey A (c.childA hh S 2 g k).f))
  | exitL (c : Copy H t (.fork A B)) (hc : c ∈ C) (g : Dir H) (k : Fin t) :
      MixedClass hh S C (liftL g (finishKey A (c.childA hh S 2 g k).f)) (parentPoint (.l4 g) c.f)
  | enterB (c : Copy H t (.fork A B)) (hc : c ∈ C) (g : Dir H) (k : Fin t) :
      MixedClass hh S C (parentPoint (.l5 g) c.f) (liftB (startKey B (c.childB S g k).f))
  | exitB (c : Copy H t (.fork A B)) (hc : c ∈ C) (g : Dir H) (k : Fin t) :
      MixedClass hh S C (liftB (finishKey B (c.childB S g k).f)) (parentPoint (.r8 g) c.f)
  | enterR (c : Copy H t (.fork A B)) (hc : c ∈ C) (g : Dir H) (k : Fin t) :
      MixedClass hh S C (parentPoint (.r9 g) c.f) (liftR g (startKey A (c.childA hh S 10 g k).f))
  | exitR (c : Copy H t (.fork A B)) (hc : c ∈ C) (g : Dir H) (k : Fin t) :
      MixedClass hh S C (liftR g (finishKey A (c.childA hh S 10 g k).f)) (parentPoint (.r12 g) c.f)
  | insideL (g : Dir H) {x y : Key H A} (h : MixedStep hh S (copiesA hh S 2 g C) x y) :
      MixedClass hh S C (liftL g x) (liftL g y)
  | insideB {x y : Key H B} (h : MixedStep hh S (copiesB S C) x y) :
      MixedClass hh S C (liftB x) (liftB y)
  | insideR (g : Dir H) {x y : Key H A} (h : MixedStep hh S (copiesA hh S 10 g C) x y) :
      MixedClass hh S C (liftR g x) (liftR g y)

theorem MixedStep.classify {C : Set (Copy H t (.fork A B))} {x y : Key H (.fork A B)}
    (h : MixedStep hh S C x y) : MixedClass hh S C x y := by
  obtain ⟨c,hc,u,v,he,rfl,rfl⟩ := h
  rcases he with h|h|h
  · cases h with
    | parent h => exact .parent c hc h
    | enterL A B g k =>
      have h := MixedClass.enterL (hh := hh) (S := S) c hc g k
      rw [← key_start hh S] at h
      exact h
    | exitL A B g k =>
      have h := MixedClass.exitL (hh := hh) (S := S) c hc g k
      rw [← key_finish hh S] at h
      exact h
    | enterB A B g k =>
      have h := MixedClass.enterB (hh := hh) (S := S) c hc g k
      rw [← key_start hh S] at h
      exact h
    | exitB A B g k =>
      have h := MixedClass.exitB (hh := hh) (S := S) c hc g k
      rw [← key_finish hh S] at h
      exact h
    | enterR A B g k =>
      have h := MixedClass.enterR (hh := hh) (S := S) c hc g k
      rw [← key_start hh S] at h
      exact h
    | exitR A B g k =>
      have h := MixedClass.exitR (hh := hh) (S := S) c hc g k
      rw [← key_finish hh S] at h
      exact h
    | insideL g k h =>
      exact MixedClass.insideL g ⟨c.childA hh S 2 g k,⟨c,hc,k,rfl⟩,_,_,Or.inl h,rfl,rfl⟩
    | insideB g k h =>
      exact MixedClass.insideB ⟨c.childB S g k,⟨c,hc,g,k,rfl⟩,_,_,Or.inl h,rfl,rfl⟩
    | insideR g k h =>
      exact MixedClass.insideR g ⟨c.childA hh S 10 g k,⟨c,hc,k,rfl⟩,_,_,Or.inl h,rfl,rfl⟩
  · cases h with
    | insideL a g k h =>
      exact MixedClass.insideL g ⟨c.childA hh S 2 g k,⟨c,hc,k,rfl⟩,_,_,Or.inr (Or.inl h),rfl,rfl⟩
    | insideB a g k h =>
      exact MixedClass.insideB ⟨c.childB S g k,⟨c,hc,g,k,rfl⟩,_,_,Or.inr (Or.inl h),rfl,rfl⟩
    | insideR a g k h =>
      exact MixedClass.insideR g ⟨c.childA hh S 10 g k,⟨c,hc,k,rfl⟩,_,_,Or.inr (Or.inl h),rfl,rfl⟩
  · cases h with
    | insideL a g k h =>
      exact MixedClass.insideL g ⟨c.childA hh S 2 g k,⟨c,hc,k,rfl⟩,_,_,Or.inr (Or.inr h),rfl,rfl⟩
    | insideB a g k h =>
      exact MixedClass.insideB ⟨c.childB S g k,⟨c,hc,g,k,rfl⟩,_,_,Or.inr (Or.inr h),rfl,rfl⟩
    | insideR a g k h =>
      exact MixedClass.insideR g ⟨c.childA hh S 10 g k,⟨c,hc,k,rfl⟩,_,_,Or.inr (Or.inr h),rfl,rfl⟩

theorem MixedClass.projectL {C : Set (Copy H t (.fork A B))} {x y : Key H (.fork A B)}
    (h : MixedClass hh S C x y) (h1 : 2 ≤ layer (.fork A B) x.1)
    (h2 : layer (.fork A B) x.1 < length A+2) :
    ∃ g, x = liftL g (projL x) ∧ y = liftL g (projL y) ∧
      MixedStep hh S (copiesA hh S 2 g C) (projL x) (projL y) := by
  cases h with
  | insideL g h => exact ⟨g,rfl,rfl,h⟩
  | parent c hc he => cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at h1 h2 <;> omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at h1 h2; omega

theorem MixedClass.projectB {C : Set (Copy H t (.fork A B))} {x y : Key H (.fork A B)}
    (h : MixedClass hh S C x y) (h1 : length A+5 ≤ layer (.fork A B) x.1)
    (h2 : layer (.fork A B) x.1 < length A+5+length B) :
    MixedStep hh S (copiesB S C) (projB x) (projB y) := by
  cases h with
  | insideB h => exact h
  | insideL g h =>
    rename_i x y
    have := layer_le A x.1
    simp [liftL,layer] at h1
    omega
  | parent c hc he => cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at h1 h2 <;> omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at h1 h2; omega

theorem MixedClass.projectR {C : Set (Copy H t (.fork A B))} {x y : Key H (.fork A B)}
    (h : MixedClass hh S C x y) (h1 : length A+length B+8 ≤ layer (.fork A B) x.1)
    (h2 : layer (.fork A B) x.1 < 2*length A+length B+8) :
    ∃ g, x = liftR g (projR x) ∧ y = liftR g (projR y) ∧
      MixedStep hh S (copiesA hh S 10 g C) (projR x) (projR y) := by
  cases h with
  | insideR g h => exact ⟨g,rfl,rfl,h⟩
  | insideL g h =>
    rename_i x y
    have := layer_le A x.1
    simp [liftL,layer] at h1
    omega
  | insideB h =>
    rename_i x y
    have := layer_le B x.1
    simp [liftB,layer] at h1
    omega
  | parent c hc he => cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at h1 h2 <;> omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at h1 h2; omega

end
end Reach285.RecGraph
