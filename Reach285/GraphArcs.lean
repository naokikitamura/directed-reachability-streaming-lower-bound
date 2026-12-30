import Reach285.GraphCoordinates

/-! The actual recursive arc generators. The right A uses exactly the
same raw array as the left A. The middle B has no group label in its place.
The arc union identifies only the endpoint keys, not the witnesses. -/
namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA
variable {G : Type} {t : Nat}

def RawLeaf (b : Bool) (n : Nat) : Type :=
  if b then Matching.Config n × MatrixIn n else Matching.Config n

abbrev Raw (G : Type) (t : Nat) (b : Bool) : Shape → Type
  | .leaf n => RawLeaf b n
  | .fork A B => ((G × Fin t) → Raw G t b A) × ((G × Fin t) → Raw G t b B)

def leafInputArc (n : Nat) : (b : Bool) → RawLeaf b n → BasePadded.Node n → BasePadded.Node n → Bool
  | true,a,x,y => BasePadded.leftArc (leftView a.1 a.2) x y && !BasePadded.publicArc x y
  | false,a,x,y => BasePadded.rightArc (rightView a) x y

theorem base_input_step {n : Nat} {b : Bool} {a : RawLeaf b n} {x y : BasePadded.Node n}
    (h : leafInputArc n b a x y = true) : BasePadded.stage y = BasePadded.stage x+1 := by
  cases b
  · exact BasePadded.arc_step (⟨fun _ => false,fun _ => false,fun _ => false⟩)
      (rightView a) x y (by simp [leafInputArc] at h; simp [h])
  · have he : BasePadded.leftArc (leftView a.1 a.2) x y = true := by
      simp [leafInputArc] at h
      exact h.1
    exact BasePadded.arc_step (leftView a.1 a.2) ⟨fun _ => false,fun _ => false⟩ x y (by simp [he])

theorem base_public_step {n : Nat} {x y : BasePadded.Node n}
    (h : BasePadded.publicArc x y = true) : BasePadded.stage y = BasePadded.stage x+1 := by
  rcases x with x|i <;> rcases y with y|j
  · cases x <;> cases y <;> simp [BasePadded.publicArc] at h
  · cases x <;> simp [BasePadded.publicArc,BasePadded.stage] at h ⊢
    omega
  · cases y <;> simp [BasePadded.publicArc] at h
  · simp [BasePadded.publicArc,BasePadded.stage] at h ⊢
    omega

inductive Public (G : Type) (t : Nat) : (s : Shape) → Logical G t s → Logical G t s → Prop
  | leaf {n : Nat} {x y : BasePadded.Node n} (h : BasePadded.publicArc x y = true) :
      Public G t (.leaf n) x y
  | parent {A B : Shape} {x y : Parent G} (h : ParentArc x y) :
      Public G t (.fork A B) (.inl x) (.inl y)
  | enterL (A B : Shape) (g : G) (k : Fin t) :
      Public G t (.fork A B) (.inl (.l1 g)) (.inr (.inl (g,k,start A)))
  | exitL (A B : Shape) (g : G) (k : Fin t) :
      Public G t (.fork A B) (.inr (.inl (g,k,finish A))) (.inl (.l4 g))
  | enterB (A B : Shape) (g : G) (k : Fin t) :
      Public G t (.fork A B) (.inl (.l5 g)) (.inr (.inr (.inl (g,k,start B))))
  | exitB (A B : Shape) (g : G) (k : Fin t) :
      Public G t (.fork A B) (.inr (.inr (.inl (g,k,finish B)))) (.inl (.r8 g))
  | enterR (A B : Shape) (g : G) (k : Fin t) :
      Public G t (.fork A B) (.inl (.r9 g)) (.inr (.inr (.inr (g,k,start A))))
  | exitR (A B : Shape) (g : G) (k : Fin t) :
      Public G t (.fork A B) (.inr (.inr (.inr (g,k,finish A)))) (.inl (.r12 g))
  | insideL {A B : Shape} (g : G) (k : Fin t) {x y : Logical G t A} (h : Public G t A x y) :
      Public G t (.fork A B) (.inr (.inl (g,k,x))) (.inr (.inl (g,k,y)))
  | insideB {A B : Shape} (g : G) (k : Fin t) {x y : Logical G t B} (h : Public G t B x y) :
      Public G t (.fork A B) (.inr (.inr (.inl (g,k,x)))) (.inr (.inr (.inl (g,k,y))))
  | insideR {A B : Shape} (g : G) (k : Fin t) {x y : Logical G t A} (h : Public G t A x y) :
      Public G t (.fork A B) (.inr (.inr (.inr (g,k,x)))) (.inr (.inr (.inr (g,k,y))))

inductive Private (G : Type) (t : Nat) (b : Bool) :
    (s : Shape) → Raw G t b s → Logical G t s → Logical G t s → Prop
  | leaf {n : Nat} (a : RawLeaf b n) {x y : BasePadded.Node n} (h : leafInputArc n b a x y = true) :
      Private G t b (.leaf n) a x y
  | insideL {A B : Shape} (a : Raw G t b (.fork A B)) (g : G) (k : Fin t)
      {x y : Logical G t A} (h : Private G t b A (a.1 (g,k)) x y) :
      Private G t b (.fork A B) a (.inr (.inl (g,k,x))) (.inr (.inl (g,k,y)))
  | insideB {A B : Shape} (a : Raw G t b (.fork A B)) (g : G) (k : Fin t)
      {x y : Logical G t B} (h : Private G t b B (a.2 (g,k)) x y) :
      Private G t b (.fork A B) a (.inr (.inr (.inl (g,k,x)))) (.inr (.inr (.inl (g,k,y))))
  | insideR {A B : Shape} (a : Raw G t b (.fork A B)) (g : G) (k : Fin t)
      {x y : Logical G t A} (h : Private G t b A (a.1 (g,k)) x y) :
      Private G t b (.fork A B) a (.inr (.inr (.inr (g,k,x)))) (.inr (.inr (.inr (g,k,y))))

theorem Public.layer_step {s : Shape} {x y : Logical G t s} (he : Public G t s x y) :
    layer s (place s y) = layer s (place s x)+1 := by
  induction he with
  | leaf h => exact base_public_step h
  | parent h => exact h.layer_step _ _
  | enterL | exitL | enterB | exitB | enterR | exitR =>
    simp only [place,layer,Parent.layer,place_start,place_finish,layer_start,layer_finish] <;> omega
  | insideL g k h ih | insideB g k h ih | insideR g k h ih =>
    simp only [place,layer]; omega

theorem Private.layer_step {b : Bool} {s : Shape} {a : Raw G t b s} {x y : Logical G t s}
    (he : Private G t b s a x y) : layer s (place s y) = layer s (place s x)+1 := by
  induction he with
  | leaf a h => exact base_input_step h
  | insideL a g k h ih | insideB a g k h ih | insideR a g k h ih =>
    simp only [place,layer]; omega

/-- Public and both private categories are distinguished just by the place.
None of the three categories may claim an arc of another category. -/
def baseKind {n : Nat} (x : BasePadded.Node n) : Option Bool :=
  match x with
  | .inl .src | .inl (.u _) | .inl (.r _) => some true
  | .inl (.l _) | .inl (.v _) => some false
  | _ => none

def kind : (s : Shape) → Place G s → Place G s → Option Bool
  | .leaf _, x, _ => baseKind x
  | .fork A _, .inr (.inl (_,x)), .inr (.inl (_,y)) => kind A x y
  | .fork _ B, .inr (.inr (.inl x)), .inr (.inr (.inl y)) => kind B x y
  | .fork A _, .inr (.inr (.inr (_,x))), .inr (.inr (.inr (_,y))) => kind A x y
  | .fork _ _, _,_ => none

theorem base_public_kind {n : Nat} {x y : BasePadded.Node n} (h : BasePadded.publicArc x y = true) :
    baseKind x = none := by
  rcases x with x|i <;> rcases y with y|j
  · cases x <;> cases y <;> simp [BasePadded.publicArc] at h
  · cases x <;> simp [BasePadded.publicArc,baseKind,BasePadded.stage] at h ⊢
  · cases y <;> simp [BasePadded.publicArc] at h
  · rfl

theorem base_input_kind {n : Nat} {b : Bool} {a : RawLeaf b n} {x y : BasePadded.Node n}
    (h : leafInputArc n b a x y = true) : baseKind x = some b := by
  cases b <;> rcases x with x|i <;> rcases y with y|j
  · cases x <;> cases y <;> simp [leafInputArc,BasePadded.rightArc,FiveLayers.rightArc,baseKind] at h ⊢
  · simp [leafInputArc,BasePadded.rightArc] at h
  · simp [leafInputArc,BasePadded.rightArc] at h
  · simp [leafInputArc,BasePadded.rightArc] at h
  · cases x <;> cases y <;> simp [leafInputArc,BasePadded.leftArc,FiveLayers.leftArc,
      BasePadded.publicArc,baseKind] at h ⊢
  · cases x <;> simp [leafInputArc,BasePadded.leftArc,BasePadded.publicArc] at h
  · cases y <;> simp [leafInputArc,BasePadded.leftArc,BasePadded.publicArc] at h
  · simp [leafInputArc,BasePadded.leftArc] at h

theorem Public.kind {s : Shape} {x y : Logical G t s} (he : Public G t s x y) :
    kind s (place s x) (place s y) = none := by
  induction he with
  | leaf h => exact base_public_kind h
  | parent h => rfl
  | enterL | exitL | enterB | exitB | enterR | exitR => rfl
  | insideL g k h ih | insideB g k h ih | insideR g k h ih => exact ih

theorem Private.kind {b : Bool} {s : Shape} {a : Raw G t b s} {x y : Logical G t s}
    (he : Private G t b s a x y) : kind s (place s x) (place s y) = some b := by
  induction he with
  | leaf a h => exact base_input_kind h
  | insideL a g k h ih | insideB a g k h ih | insideR a g k h ih => exact ih

variable {H : Nat} (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)

def publicArc (x y : Physical hh S s f) : Prop :=
  ∃ a b, Public (Dir H) t s a b ∧ physical hh S s f a = x ∧ physical hh S s f b = y

def inputArc (b : Bool) (a : Raw (Dir H) t b s) (x y : Physical hh S s f) : Prop :=
  ∃ u v, Private (Dir H) t b s a u v ∧ physical hh S s f u = x ∧ physical hh S s f v = y

def leftArc (a : Raw (Dir H) t true s) (x y : Physical hh S s f) : Prop :=
  publicArc hh S s f x y ∨ inputArc hh S s f true a x y

def rightArc (b : Raw (Dir H) t false s) (x y : Physical hh S s f) : Prop :=
  inputArc hh S s f false b x y

def arc (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) (x y : Physical hh S s f) : Prop :=
  leftArc hh S s f a x y ∨ rightArc hh S s f b x y

theorem public_kind {x y : Physical hh S s f} (h : publicArc hh S s f x y) :
    kind s x.val.1 y.val.1 = none := by
  obtain ⟨u,v,h,rfl,rfl⟩ := h
  exact h.kind

theorem input_kind {b : Bool} {a : Raw (Dir H) t b s} {x y : Physical hh S s f}
    (h : inputArc hh S s f b a x y) : kind s x.val.1 y.val.1 = some b := by
  obtain ⟨u,v,h,rfl,rfl⟩ := h
  exact h.kind

theorem ownership (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (x y : Physical hh S s f) (hl : leftArc hh S s f a x y) (hr : rightArc hh S s f b x y) :
    False := by
  have hR := input_kind hh S s f hr
  rcases hl with h|h
  · have hL := public_kind hh S s f h
    rw [hR] at hL
    contradiction
  · have hL := input_kind hh S s f h
    rw [hR] at hL
    contradiction

theorem arc_layer (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (x y : Physical hh S s f) (he : arc hh S s f a b x y) :
    layer s y.val.1 = layer s x.val.1+1 := by
  rcases he with (⟨u,v,h,rfl,rfl⟩|⟨u,v,h,rfl,rfl⟩)|⟨u,v,h,rfl,rfl⟩
  · exact h.layer_step
  · exact h.layer_step
  · exact h.layer_step

theorem no_loop (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (x : Physical hh S s f) : ¬ arc hh S s f a b x x := by
  intro h
  have := arc_layer hh S s f a b x x h
  omega

end
end Reach285.RecGraph
