import Reach285.Directions

/-! v7 p.11: the structural places and logical vertices of the recursive
graph. A logical vertex retains the group and candidate of every child.
A place retains A's group but never B's group or any candidate. -/
namespace Reach285.RecGraph
noncomputable section
open Geo

inductive Shape where
  | leaf (G : Nat)
  | fork (A B : Shape)
  deriving DecidableEq

inductive Parent (G : Type) where
  | start
  | l1 (g : G)
  | l4 (g : G)
  | l5 (g : G)
  | r8 (g : G)
  | r9 (g : G)
  | r12 (g : G)
  | t13
  | t14
  | t15
  | finish
  deriving DecidableEq, Fintype

def Parent.time {G : Type} : Parent G → Nat
  | .start => 0
  | .l1 _ => 1
  | .l4 _ => 4
  | .l5 _ => 5
  | .r8 _ => 8
  | .r9 _ => 9
  | .r12 _ => 12
  | .t13 => 13
  | .t14 => 14
  | .t15 => 15
  | .finish => 16

def Parent.layer {G : Type} (a b : Nat) : Parent G → Nat
  | .start => 0
  | .l1 _ => 1
  | .l4 _ => a+3
  | .l5 _ => a+4
  | .r8 _ => a+b+6
  | .r9 _ => a+b+7
  | .r12 _ => 2*a+b+9
  | .t13 => 2*a+b+10
  | .t14 => 2*a+b+11
  | .t15 => 2*a+b+12
  | .finish => 2*a+b+13

abbrev Place (G : Type) : Shape → Type
  | .leaf n => BasePadded.Node n
  | .fork A B => Parent G ⊕ ((G × Place G A) ⊕ (Place G B ⊕ (G × Place G A)))

abbrev Logical (G : Type) (t : Nat) : Shape → Type
  | .leaf n => BasePadded.Node n
  | .fork A B => Parent G ⊕ ((G × Fin t × Logical G t A) ⊕
      ((G × Fin t × Logical G t B) ⊕ (G × Fin t × Logical G t A)))

instance (n : Nat) : Fintype (FiveLayers.Node n) :=
  Fintype.ofEquiv _ (FiveLayers.label n).symm

instance (n : Nat) : DecidableEq (FiveLayers.Node n) :=
  fun x y => decidable_of_iff ((FiveLayers.label n) x = (FiveLayers.label n) y)
    (FiveLayers.label n).injective.eq_iff

instance placeFinite (G : Type) [Fintype G] (s : Shape) : Fintype (Place G s) := by
  induction s with
  | leaf n => exact inferInstanceAs (Fintype (BasePadded.Node n))
  | fork A B ia ib =>
    letI : Fintype (Place G A) := ia
    letI : Fintype (Place G B) := ib
    exact inferInstanceAs (Fintype (Parent G ⊕ ((G × Place G A) ⊕ (Place G B ⊕ (G × Place G A)))))

instance logicalFinite (G : Type) [Fintype G] (t : Nat) (s : Shape) : Fintype (Logical G t s) := by
  induction s with
  | leaf n => exact inferInstanceAs (Fintype (BasePadded.Node n))
  | fork A B ia ib =>
    letI : Fintype (Logical G t A) := ia
    letI : Fintype (Logical G t B) := ib
    exact inferInstanceAs (Fintype (Parent G ⊕ ((G × Fin t × Logical G t A) ⊕
      ((G × Fin t × Logical G t B) ⊕ (G × Fin t × Logical G t A)))))

variable {G : Type} {t : Nat}

def place : (s : Shape) → Logical G t s → Place G s
  | .leaf _, x => x
  | .fork _ _, .inl x => .inl x
  | .fork A _, .inr (.inl (g,_,x)) => .inr (.inl (g,place A x))
  | .fork _ B, .inr (.inr (.inl (_,_,x))) => .inr (.inr (.inl (place B x)))
  | .fork A _, .inr (.inr (.inr (g,_,x))) => .inr (.inr (.inr (g,place A x)))

def start : (s : Shape) → Logical G t s
  | .leaf _ => BasePadded.src
  | .fork _ _ => .inl .start

def finish : (s : Shape) → Logical G t s
  | .leaf _ => BasePadded.dst
  | .fork _ _ => .inl .finish

def firstPlace : (s : Shape) → Place G s
  | .leaf _ => BasePadded.src
  | .fork _ _ => .inl .start

def lastPlace : (s : Shape) → Place G s
  | .leaf _ => BasePadded.dst
  | .fork _ _ => .inl .finish

def length : Shape → Nat
  | .leaf _ => 16
  | .fork A B => 13+2*length A+length B

def layer : (s : Shape) → Place G s → Nat
  | .leaf _, x => BasePadded.stage x
  | .fork A B, .inl x => x.layer (length A) (length B)
  | .fork A _, .inr (.inl (_,x)) => 2+layer A x
  | .fork A B, .inr (.inr (.inl x)) => length A+5+layer B x
  | .fork A B, .inr (.inr (.inr (_,x))) => length A+length B+8+layer A x

def time : (s : Shape) → Place G s → Nat
  | .leaf _, x => BasePadded.stage x
  | .fork _ _, .inl x => x.time
  | .fork A _, .inr (.inl (_,x)) => time A x
  | .fork _ B, .inr (.inr (.inl x)) => time B x
  | .fork A _, .inr (.inr (.inr (_,x))) => time A x

def depth : (s : Shape) → Place G s → Nat
  | .leaf _, _ => 0
  | .fork _ _, .inl _ => 0
  | .fork A _, .inr (.inl (_,x)) => depth A x+1
  | .fork _ B, .inr (.inr (.inl x)) => depth B x+1
  | .fork A _, .inr (.inr (.inr (_,x))) => depth A x+1

theorem place_start (s : Shape) : place s (start (G := G) (t := t) s) = firstPlace s := by
  cases s <;> rfl

theorem place_finish (s : Shape) : place s (finish (G := G) (t := t) s) = lastPlace s := by
  cases s <;> rfl

theorem length_pos (s : Shape) : 0 < length s := by cases s <;> simp [length] <;> omega

theorem layer_start (s : Shape) : layer s (firstPlace (G := G) s) = 0 := by cases s <;> rfl

theorem layer_finish (s : Shape) : layer s (lastPlace (G := G) s) = length s := by
  cases s <;> simp [layer,lastPlace,length,BasePadded.dst,BasePadded.stage,Parent.layer] <;> omega

theorem time_start (s : Shape) : time s (firstPlace (G := G) s) = 0 := by cases s <;> rfl
theorem time_finish (s : Shape) : time s (lastPlace (G := G) s) = 16 := by cases s <;> rfl

theorem time_le (s : Shape) (x : Place G s) : time s x ≤ 16 := by
  induction s with
  | leaf n => exact BasePadded.stage_le x
  | fork A B ia ib =>
    rcases x with x|⟨g,x⟩|x|⟨g,x⟩
    · cases x <;> simp [time,Parent.time]
    · exact ia x
    · exact ib x
    · exact ia x

theorem layer_le (s : Shape) (x : Place G s) : layer s x ≤ length s := by
  induction s with
  | leaf n => exact BasePadded.stage_le x
  | fork A B ia ib =>
    rcases x with x|⟨g,x⟩|x|⟨g,x⟩
    · cases x <;> simp [layer,Parent.layer,length] <;> omega
    · have := ia x
      simp [layer,length]; omega
    · have := ib x
      simp [layer,length]; omega
    · have := ia x
      simp [layer,length]; omega

theorem layer_zero (s : Shape) (x : Place G s) : layer s x = 0 ↔ x = firstPlace s := by
  cases s with
  | leaf n => exact BasePadded.stage_zero x
  | fork A B =>
    rcases x with x|⟨g,x⟩|x|⟨g,x⟩
    · cases x <;> simp [layer,Parent.layer,firstPlace]
    all_goals simp [layer,firstPlace]

theorem layer_last (s : Shape) (x : Place G s) : layer s x = length s ↔ x = lastPlace s := by
  cases s with
  | leaf n => exact BasePadded.stage_last x
  | fork A B =>
    rcases x with x|⟨g,x⟩|x|⟨g,x⟩
    · cases x <;> simp [layer,Parent.layer,lastPlace,length] <;> omega
    · have := layer_le A x
      simp [layer,lastPlace,length]; omega
    · have := layer_le B x
      simp [layer,lastPlace,length]; omega
    · have := layer_le A x
      simp [layer,lastPlace,length]; omega

theorem place_start_unique (s : Shape) (x : Logical G t s) :
    place s x = firstPlace s ↔ x = start s := by
  cases s with
  | leaf n => rfl
  | fork A B => rcases x with x|⟨g,k,x⟩|⟨g,k,x⟩|⟨g,k,x⟩ <;> simp [place,firstPlace,start]

theorem place_finish_unique (s : Shape) (x : Logical G t s) :
    place s x = lastPlace s ↔ x = finish s := by
  cases s with
  | leaf n => rfl
  | fork A B => rcases x with x|⟨g,k,x⟩|⟨g,k,x⟩|⟨g,k,x⟩ <;> simp [place,lastPlace,finish]

/-- All ordinary edges of the parent; connection arcs are separate. -/
inductive ParentArc : Parent G → Parent G → Prop
  | choose (g : G) : ParentArc .start (.l1 g)
  | leftKeep (g : G) : ParentArc (.l4 g) (.l5 g)
  | rightKeep (g : G) : ParentArc (.r8 g) (.r9 g)
  | merge (g : G) : ParentArc (.r12 g) .t13
  | tail13 : ParentArc .t13 .t14
  | tail14 : ParentArc .t14 .t15
  | tail15 : ParentArc .t15 .finish

theorem ParentArc.time_step {x y : Parent G} (h : ParentArc x y) : y.time = x.time+1 := by
  cases h <;> rfl

theorem ParentArc.layer_step {x y : Parent G} (h : ParentArc x y) (a b : Nat) :
    y.layer a b = x.layer a b+1 := by cases h <;> simp [Parent.layer] <;> omega

end
end Reach285.RecGraph
