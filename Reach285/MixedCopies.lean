import Reach285.ZeroRecovery

/-! A subtree can contain several superposed logical copies. Coherence
keeps their raw inputs and clocks attached to their initial position
and velocity (Lemma 5). This is the induction interface for Lemma 7. -/
namespace Reach285.RecGraph
noncomputable section
open Geo Relation
variable {H t : Nat} {hh : 0 < H} {S : Fibres 128 H t} {s A B : Shape}

structure Copy (H t : Nat) (s : Shape) where
  f : Frame 128
  a : Raw (Dir H) t true s
  b : Raw (Dir H) t false s

def Coherent (C : Set (Copy H t s)) : Prop :=
  ∀ c c', c ∈ C → c' ∈ C → c.f.P = c'.f.P → c.f.V = c'.f.V → c = c'

def GoodCopies (C : Set (Copy H t s)) : Prop :=
  ∀ c ∈ C, Admissible s c.a c.b

def Copy.childA (hh : 0 < H) (S : Fibres 128 H t) (j : Nat) (g : Dir H) (k : Fin t)
    (c : Copy H t (.fork A B)) : Copy H t A :=
  ⟨descendA hh S c.f j k,c.a.1 (g,k),c.b.1 (g,k)⟩

def Copy.childB (S : Fibres 128 H t) (g : Dir H) (k : Fin t)
    (c : Copy H t (.fork A B)) : Copy H t B :=
  ⟨descendB S c.f g k,c.a.2 (g,k),c.b.2 (g,k)⟩

def copiesA (hh : 0 < H) (S : Fibres 128 H t) (j : Nat) (g : Dir H) (C : Set (Copy H t (.fork A B))) :
    Set (Copy H t A) := {c | ∃ d ∈ C, ∃ k, d.childA hh S j g k = c}

def copiesB (S : Fibres 128 H t) (C : Set (Copy H t (.fork A B))) :
    Set (Copy H t B) := {c | ∃ d ∈ C, ∃ g k, d.childB S g k = c}

theorem coherentA (hh : 0 < H) (S : Fibres 128 H t) (j : Nat) (g : Dir H)
    {C : Set (Copy H t (.fork A B))} (hC : Coherent C) :
    Coherent (copiesA hh S j g C) := by
  intro c c' hc hc' hp hv
  obtain ⟨d,hd,k,rfl⟩ := hc
  obtain ⟨e,he,l,rfl⟩ := hc'
  have h := decode_child_initial hh hv hp
  have hde := hC d e hd he h.1 h.2.1
  have hkl := S.injective _ h.2.2.2
  subst e
  subst l
  rfl

theorem coherentB (hh : 0 < H) (S : Fibres 128 H t) {C : Set (Copy H t (.fork A B))}
    (hC : Coherent C) : Coherent (copiesB S C) := by
  intro c c' hc hc' hp hv
  obtain ⟨d,hd,g,k,rfl⟩ := hc
  obtain ⟨e,he,g',l,rfl⟩ := hc'
  have h := decode_child_initial hh hv hp
  have hde := hC d e hd he h.1 h.2.1
  have hgg : g = g' := h.2.2.1
  subst g'
  have hkl := S.injective _ h.2.2.2
  subst e
  subst l
  rfl

theorem goodCopiesA (hh : 0 < H) (S : Fibres 128 H t) (j : Nat) (g : Dir H)
    {C : Set (Copy H t (.fork A B))} (hC : GoodCopies C) :
    GoodCopies (copiesA hh S j g C) := by
  rintro c ⟨d,hd,k,rfl⟩
  exact (hC d hd).1 g k

theorem goodCopiesB (S : Fibres 128 H t) {C : Set (Copy H t (.fork A B))} (hC : GoodCopies C) :
    GoodCopies (copiesB S C) := by
  rintro c ⟨d,hd,g,k,rfl⟩
  exact (hC d hd).2.1 g k

def MixedStep (hh : 0 < H) (S : Fibres 128 H t) (C : Set (Copy H t s)) (x y : Key H s) : Prop :=
  ∃ c ∈ C, ∃ u v : Logical (Dir H) t s,
    logicalArc s c.a c.b u v ∧ key hh S s c.f u = x ∧ key hh S s c.f v = y

theorem MixedStep.geometry {C : Set (Copy H t s)} {x y : Key H s} (h : MixedStep hh S C x y) :
    Step hh S s x y := by
  obtain ⟨c,hc,u,v,he,rfl,rfl⟩ := h
  rcases he with h|h|h
  · exact h.step hh S c.f
  · exact h.step hh S c.f
  · exact h.step hh S c.f

structure MixedTrace (hh : 0 < H) (S : Fibres 128 H t) (C : Set (Copy H t s)) where
  geom : Trace hh S s
  rawSteps : ∀ i < length s, MixedStep hh S C (geom.run i) (geom.run (i+1))

/-- At a leaf there are only ordinary steps. Zero energy forces every
actual input arc to come from the designated normal copy. -/
theorem lemma7_leaf_reverse {n : Nat} {C : Set (Copy H t (.leaf n))}
    (hC : Coherent C) (c : Copy H t (.leaf n)) (hc : c ∈ C)
    (tr : MixedTrace hh S C) (hstart : tr.geom.run 0 = startKey (.leaf n) c.f)
    (hz : E 16 c.f.V (tr.geom.Pt 0) (tr.geom.Pt 16) = 0) :
    Success (.leaf n) c.a c.b := by
  have h := (lemma6 tr.geom c.f.V).2 hz
  have hpos := zero_positions c.f.V tr.geom.Pt 16 h
  have h0 : (tr.geom.Pt 0).1 = c.f.P := by
    simp [Trace.Pt,hstart,startKey,atPlace,time_start,pos]
    funext i; simp [scale]
  have hp (i : Nat) (hi : i ≤ 16) : (tr.geom.Pt i).1 = pos c.f i := by
    rw [hpos i hi,h0,pos]
  have hstep (i : Nat) (hi : i < 16) :
      logicalArc (.leaf n) c.a c.b (tr.geom.run i).1 (tr.geom.run (i+1)).1 := by
    obtain ⟨d,hd,u,v,he,hu,hv⟩ := tr.rawSteps i hi
    have hs : BasePadded.stage u = i := by
      have hh := congrArg (fun k : Key H (.leaf n) => layer (.leaf n) k.1) hu
      rw [tr.geom.layers i hi.le] at hh
      exact hh
    have ht : BasePadded.stage v = i+1 := by
      have hh := congrArg (fun k : Key H (.leaf n) => layer (.leaf n) k.1) hv
      rw [tr.geom.layers (i+1) (by simp [length]; omega)] at hh
      exact hh
    have hpu : pos d.f i = pos c.f i := by
      have hh := congrArg (fun k : Key H (.leaf n) => k.2.1) hu
      change pos d.f (BasePadded.stage u) = (tr.geom.Pt i).1 at hh
      rwa [hs,hp i hi.le] at hh
    have hpv : pos d.f (i+1) = pos c.f (i+1) := by
      have hh := congrArg (fun k : Key H (.leaf n) => k.2.1) hv
      change pos d.f (BasePadded.stage v) = (tr.geom.Pt (i+1)).1 at hh
      rwa [ht,hp (i+1) (by omega)] at hh
    have hvel : d.f.V = c.f.V := by rwa [pos_next,pos_next,hpu,add_right_inj] at hpv
    have heq := hC d c hd hc (pos_cancel hvel hpu) hvel
    subst d
    have heU := congrArg Prod.fst hu
    have heV := congrArg Prod.fst hv
    change u = (tr.geom.run i).1 at heU
    change v = (tr.geom.run (i+1)).1 at heV
    rwa [heU,heV] at he
  have hreach (i : Nat) (hi : i ≤ 16) :
      LogicalReach (.leaf n) c.a c.b (tr.geom.run 0).1 (tr.geom.run i).1 := by
    induction i with
    | zero => exact .refl
    | succ i ih => exact (ih (by omega)).tail (hstep i (by omega))
  have he := hreach 16 le_rfl
  have hs := tr.geom.layers 0 (by simp [length])
  have ht := tr.geom.layers 16 (by simp [length])
  have hs' := (layer_zero (.leaf n) (tr.geom.run 0).1).mp hs
  have ht' := (layer_last (.leaf n) (tr.geom.run 16).1).mp ht
  rw [hs',ht'] at he
  exact he

end
end Reach285.RecGraph
