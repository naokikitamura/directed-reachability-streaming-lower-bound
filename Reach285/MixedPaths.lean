import Reach285.MixedSegments

/-! Split a mixed path into its child paths without discarding the
input witnesses. In particular the A group is constant during each
selection interval, whereas the central group is not presupposed. -/
namespace Reach285.RecGraph
noncomputable section
open Geo
variable {H t : Nat} {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}
variable {C : Set (Copy H t (.fork A B))}

theorem liftL_group {g g' : Dir H} {x y : Key H A} (h : (liftL (B := B) g x) = liftL g' y) :
    g = g' := by
  have he := congrArg (fun k : Key H (.fork A B) => k.1) h
  simp only [liftL,Sum.inr.injEq,Sum.inl.injEq,Prod.mk.injEq] at he
  exact he.1

theorem liftR_group {g g' : Dir H} {x y : Key H A} (h : (liftR (B := B) g x) = liftR g' y) :
    g = g' := by
  have he := congrArg (fun k : Key H (.fork A B) => k.1) h
  simp only [liftR,Sum.inr.injEq,Prod.mk.injEq] at he
  exact he.1

theorem MixedTrace.left_group (tr : MixedTrace hh S C) (g : Dir H)
    (hg : tr.geom.run 2 = liftL g (projL (tr.geom.run 2))) :
    ∀ i ≤ length A, tr.geom.run (2+i) = liftL g (projL (tr.geom.run (2+i))) := by
  intro i hi
  induction i with
  | zero => exact hg
  | succ i ih =>
    have hl := tr.geom.layers (2+i) (by simp [length]; omega)
    obtain ⟨g',hx,hy,h⟩ := (tr.rawSteps (2+i) (by simp [length]; omega)).classify.projectL
      (by omega) (by omega)
    have he := liftL_group (hx.symm.trans (ih (by omega)))
    subst g'
    exact hy

theorem MixedTrace.right_group (tr : MixedTrace hh S C) (g : Dir H)
    (hg : tr.geom.run (length A+length B+8) = liftR g (projR (tr.geom.run (length A+length B+8)))) :
    ∀ i ≤ length A, tr.geom.run (length A+length B+8+i) =
      liftR g (projR (tr.geom.run (length A+length B+8+i))) := by
  intro i hi
  induction i with
  | zero => exact hg
  | succ i ih =>
    have hl := tr.geom.layers (length A+length B+8+i) (by simp [length]; omega)
    obtain ⟨g',hx,hy,h⟩ := (tr.rawSteps (length A+length B+8+i) (by simp [length]; omega)).classify.projectR
      (by omega) (by omega)
    have he := liftR_group (hx.symm.trans (ih (by omega)))
    subst g'
    exact hy

def MixedTrace.leftOf (tr : MixedTrace hh S C) (g : Dir H)
    (hg : tr.geom.run 2 = liftL g (projL (tr.geom.run 2))) :
    MixedTrace hh S (copiesA hh S 2 g C) where
  geom := tr.geom.left
  rawSteps i hi := by
    have hl := tr.geom.layers (2+i) (by simp [length]; omega)
    obtain ⟨g',hx,hy,h⟩ := (tr.rawSteps (2+i) (by simp [length]; omega)).classify.projectL
      (by omega) (by omega)
    have he := liftL_group (hx.symm.trans (tr.left_group g hg i hi.le))
    subst g'
    exact h

def MixedTrace.middleOf (tr : MixedTrace hh S C) : MixedTrace hh S (copiesB S C) where
  geom := tr.geom.middle
  rawSteps i hi := by
    have hl := tr.geom.layers (length A+5+i) (by simp [length]; omega)
    exact (tr.rawSteps (length A+5+i) (by simp [length]; omega)).classify.projectB
      (by omega) (by omega)

def MixedTrace.rightOf (tr : MixedTrace hh S C) (g : Dir H)
    (hg : tr.geom.run (length A+length B+8) = liftR g (projR (tr.geom.run (length A+length B+8)))) :
    MixedTrace hh S (copiesA hh S 10 g C) where
  geom := tr.geom.right
  rawSteps i hi := by
    have hl := tr.geom.layers (length A+length B+8+i) (by simp [length]; omega)
    obtain ⟨g',hx,hy,h⟩ := (tr.rawSteps (length A+length B+8+i) (by simp [length]; omega)).classify.projectR
      (by omega) (by omega)
    have he := liftR_group (hx.symm.trans (tr.right_group g hg i hi.le))
    subst g'
    exact h

theorem MixedClass.keepL {x y : Key H (.fork A B)} (h : MixedClass hh S C x y)
    (g g' : Dir H) (hx : x.1 = .inl (.l4 g)) (hy : y.1 = .inl (.l5 g')) : g = g' := by
  cases h with
  | parent c hc h =>
    cases h <;> simp [parentPoint,atPlace] at hx hy <;> exact hx.symm.trans hy
  | _ => simp [parentPoint,atPlace,liftL,liftB,liftR] at hx hy

theorem MixedClass.keepR {x y : Key H (.fork A B)} (h : MixedClass hh S C x y)
    (g g' : Dir H) (hx : x.1 = .inl (.r8 g)) (hy : y.1 = .inl (.r9 g')) : g = g' := by
  cases h with
  | parent c hc h =>
    cases h <;> simp [parentPoint,atPlace] at hx hy <;> exact hx.symm.trans hy
  | _ => simp [parentPoint,atPlace,liftL,liftB,liftR] at hx hy

theorem MixedTrace.enterL (tr : MixedTrace hh S C) :
    ∃ c ∈ C, ∃ g k, tr.geom.run (1) = parentPoint (.l1 g) c.f ∧
      tr.geom.run ((1)+1) = liftL g (startKey A (c.childA hh S 2 g k).f) := by
  have hl := tr.geom.layers (1) (by simp [length]; omega)
  have h := (tr.rawSteps (1) (by simp [length]; omega)).classify
  generalize tr.geom.run (1) = x at h hl ⊢
  generalize tr.geom.run ((1)+1) = y at h ⊢
  cases h with
  | enterL c hc g k => exact ⟨c,hc,g,k,rfl,rfl⟩
  | parent c hc he =>
    cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at hl <;> omega
  | insideL g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftL,layer] at hl
    omega
  | insideB h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le B y.1
    simp [liftB,layer] at hl
    omega
  | insideR g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftR,layer] at hl
    omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at hl; omega

theorem MixedTrace.exitL (tr : MixedTrace hh S C) :
    ∃ c ∈ C, ∃ g k, tr.geom.run (length A+2) = liftL g (finishKey A (c.childA hh S 2 g k).f) ∧
      tr.geom.run ((length A+2)+1) = parentPoint (.l4 g) c.f := by
  have hl := tr.geom.layers (length A+2) (by simp [length]; omega)
  have h := (tr.rawSteps (length A+2) (by simp [length]; omega)).classify
  generalize tr.geom.run (length A+2) = x at h hl ⊢
  generalize tr.geom.run ((length A+2)+1) = y at h ⊢
  cases h with
  | exitL c hc g k => exact ⟨c,hc,g,k,rfl,rfl⟩
  | parent c hc he =>
    cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at hl <;> omega
  | insideL g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftL,layer] at hl
    omega
  | insideB h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le B y.1
    simp [liftB,layer] at hl
    omega
  | insideR g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftR,layer] at hl
    omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at hl; omega

theorem MixedTrace.enterB (tr : MixedTrace hh S C) :
    ∃ c ∈ C, ∃ g k, tr.geom.run (length A+4) = parentPoint (.l5 g) c.f ∧
      tr.geom.run ((length A+4)+1) = liftB (startKey B (c.childB S g k).f) := by
  have hl := tr.geom.layers (length A+4) (by simp [length]; omega)
  have h := (tr.rawSteps (length A+4) (by simp [length]; omega)).classify
  generalize tr.geom.run (length A+4) = x at h hl ⊢
  generalize tr.geom.run ((length A+4)+1) = y at h ⊢
  cases h with
  | enterB c hc g k => exact ⟨c,hc,g,k,rfl,rfl⟩
  | parent c hc he =>
    cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at hl <;> omega
  | insideL g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftL,layer] at hl
    omega
  | insideB h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le B y.1
    simp [liftB,layer] at hl
    omega
  | insideR g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftR,layer] at hl
    omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at hl; omega

theorem MixedTrace.exitB (tr : MixedTrace hh S C) :
    ∃ c ∈ C, ∃ g k, tr.geom.run (length A+length B+5) = liftB (finishKey B (c.childB S g k).f) ∧
      tr.geom.run ((length A+length B+5)+1) = parentPoint (.r8 g) c.f := by
  have hl := tr.geom.layers (length A+length B+5) (by simp [length]; omega)
  have h := (tr.rawSteps (length A+length B+5) (by simp [length]; omega)).classify
  generalize tr.geom.run (length A+length B+5) = x at h hl ⊢
  generalize tr.geom.run ((length A+length B+5)+1) = y at h ⊢
  cases h with
  | exitB c hc g k => exact ⟨c,hc,g,k,rfl,rfl⟩
  | parent c hc he =>
    cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at hl <;> omega
  | insideL g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftL,layer] at hl
    omega
  | insideB h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le B y.1
    simp [liftB,layer] at hl
    omega
  | insideR g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftR,layer] at hl
    omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at hl; omega

theorem MixedTrace.enterR (tr : MixedTrace hh S C) :
    ∃ c ∈ C, ∃ g k, tr.geom.run (length A+length B+7) = parentPoint (.r9 g) c.f ∧
      tr.geom.run ((length A+length B+7)+1) = liftR g (startKey A (c.childA hh S 10 g k).f) := by
  have hl := tr.geom.layers (length A+length B+7) (by simp [length]; omega)
  have h := (tr.rawSteps (length A+length B+7) (by simp [length]; omega)).classify
  generalize tr.geom.run (length A+length B+7) = x at h hl ⊢
  generalize tr.geom.run ((length A+length B+7)+1) = y at h ⊢
  cases h with
  | enterR c hc g k => exact ⟨c,hc,g,k,rfl,rfl⟩
  | parent c hc he =>
    cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at hl <;> omega
  | insideL g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftL,layer] at hl
    omega
  | insideB h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le B y.1
    simp [liftB,layer] at hl
    omega
  | insideR g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftR,layer] at hl
    omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at hl; omega

theorem MixedTrace.exitR (tr : MixedTrace hh S C) :
    ∃ c ∈ C, ∃ g k, tr.geom.run (2*length A+length B+8) = liftR g (finishKey A (c.childA hh S 10 g k).f) ∧
      tr.geom.run ((2*length A+length B+8)+1) = parentPoint (.r12 g) c.f := by
  have hl := tr.geom.layers (2*length A+length B+8) (by simp [length]; omega)
  have h := (tr.rawSteps (2*length A+length B+8) (by simp [length]; omega)).classify
  generalize tr.geom.run (2*length A+length B+8) = x at h hl ⊢
  generalize tr.geom.run ((2*length A+length B+8)+1) = y at h ⊢
  cases h with
  | exitR c hc g k => exact ⟨c,hc,g,k,rfl,rfl⟩
  | parent c hc he =>
    cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at hl <;> omega
  | insideL g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftL,layer] at hl
    omega
  | insideB h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le B y.1
    simp [liftB,layer] at hl
    omega
  | insideR g h =>
    rename_i x y
    have hb := h.geometry.layer_step
    have he := layer_le A y.1
    simp [liftR,layer] at hl
    omega
  | _ => simp only [parentPoint,atPlace,startKey,finishKey,liftL,liftB,liftR,layer,Parent.layer,
      layer_start,layer_finish] at hl; omega

end
end Reach285.RecGraph
