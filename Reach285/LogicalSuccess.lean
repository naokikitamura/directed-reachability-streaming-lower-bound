import Reach285.WalkBridge
import Reach285.OrFamily
import Reach285.SelectFamily
import Reach285.BaseFamily

/-! Before proving the converse (no false paths in the quotient), define
the logical success predicate on exactly the raw arrays of the two
parties. The easy direction of v7 Lemma 7 is unconditional. -/
namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA
open Relation
variable {G : Type} {t : Nat}

def logicalArc (s : Shape) (a : Raw G t true s) (b : Raw G t false s)
    (x y : Logical G t s) : Prop :=
  Public G t s x y ∨ Private G t true s a x y ∨ Private G t false s b x y

abbrev LogicalReach (s : Shape) (a : Raw G t true s) (b : Raw G t false s) :=
  ReflTransGen (logicalArc s a b)

def Success : (s : Shape) → Raw G t true s → Raw G t false s → Prop
  | .leaf n,a,b => LogicalReach (.leaf n) a b (start (.leaf n)) (finish (.leaf n))
  | .fork A B,a,b => ∃ (g : G) (k l : Fin t),
      Success A (a.1 (g,k)) (b.1 (g,k)) ∧ Success B (a.2 (g,l)) (b.2 (g,l))

/-- The choice copies of A on the right use the very same raw arrays
as on the left; no fresh input is sampled for them. -/
theorem success_logical (s : Shape) (a : Raw G t true s) (b : Raw G t false s)
    (h : Success s a b) : LogicalReach s a b (start s) (finish s) := by
  induction s with
  | leaf n => exact h
  | fork A B ia ib =>
    obtain ⟨g,k,l,hA,hB⟩ := h
    let liftL : Logical G t A → Logical G t (.fork A B) := fun x => .inr (.inl (g,k,x))
    let liftB : Logical G t B → Logical G t (.fork A B) := fun x => .inr (.inr (.inl (g,l,x)))
    let liftR : Logical G t A → Logical G t (.fork A B) := fun x => .inr (.inr (.inr (g,k,x)))
    have ha := ia _ _ hA
    have hb := ib _ _ hB
    have hl : LogicalReach (.fork A B) a b (liftL (start A)) (liftL (finish A)) :=
      ha.lift liftL (fun _ _ h => by
        rcases h with h|h|h
        · exact Or.inl (Public.insideL g k h)
        · exact Or.inr (Or.inl (Private.insideL a g k h))
        · exact Or.inr (Or.inr (Private.insideL b g k h)))
    have hm : LogicalReach (.fork A B) a b (liftB (start B)) (liftB (finish B)) :=
      hb.lift liftB (fun _ _ h => by
        rcases h with h|h|h
        · exact Or.inl (Public.insideB g l h)
        · exact Or.inr (Or.inl (Private.insideB a g l h))
        · exact Or.inr (Or.inr (Private.insideB b g l h)))
    have hr : LogicalReach (.fork A B) a b (liftR (start A)) (liftR (finish A)) :=
      ha.lift liftR (fun _ _ h => by
        rcases h with h|h|h
        · exact Or.inl (Public.insideR g k h)
        · exact Or.inr (Or.inl (Private.insideR a g k h))
        · exact Or.inr (Or.inr (Private.insideR b g k h)))
    have h1 : LogicalReach (.fork A B) a b (start (.fork A B)) (.inl (.l1 g)) :=
      .single (Or.inl (Public.parent (ParentArc.choose g)))
    have h2 := h1.tail (show logicalArc (.fork A B) a b _ (liftL (start A)) from Or.inl (Public.enterL A B g k))
    have h3 := (h2.trans hl).tail (show logicalArc (.fork A B) a b _ (.inl (.l4 g)) from Or.inl (Public.exitL A B g k))
    have h4 := h3.tail (show logicalArc (.fork A B) a b _ (.inl (.l5 g)) from Or.inl (Public.parent (ParentArc.leftKeep g)))
    have h5 := h4.tail (show logicalArc (.fork A B) a b _ (liftB (start B)) from Or.inl (Public.enterB A B g l))
    have h6 := (h5.trans hm).tail (show logicalArc (.fork A B) a b _ (.inl (.r8 g)) from Or.inl (Public.exitB A B g l))
    have h7 := h6.tail (show logicalArc (.fork A B) a b _ (.inl (.r9 g)) from Or.inl (Public.parent (ParentArc.rightKeep g)))
    have h8 := h7.tail (show logicalArc (.fork A B) a b _ (liftR (start A)) from Or.inl (Public.enterR A B g k))
    have h9 := (h8.trans hr).tail (show logicalArc (.fork A B) a b _ (.inl (.r12 g)) from Or.inl (Public.exitR A B g k))
    have h10 := h9.tail (show logicalArc (.fork A B) a b _ (.inl .t13) from Or.inl (Public.parent (ParentArc.merge g)))
    have h11 := h10.tail (show logicalArc (.fork A B) a b _ (.inl .t14) from Or.inl (Public.parent ParentArc.tail13))
    have h12 := h11.tail (show logicalArc (.fork A B) a b _ (.inl .t15) from Or.inl (Public.parent ParentArc.tail14))
    exact h12.tail (Or.inl (Public.parent ParentArc.tail15))

theorem reachable_rtc {n : Nat} {g : Graph n} {x y : Fin n} :
    reachable g x y ↔ ReflTransGen (fun a b => g a b = true) x y := by
  constructor
  · rintro ⟨vs,hend,hchain⟩
    induction vs generalizing x with
    | nil =>
      simp at hend
      subst y
      exact .refl
    | cons z zs ih =>
      obtain ⟨he,ht⟩ := List.isChain_cons_cons.mp hchain
      exact (ih hend ht).head he
  · intro h
    induction h using ReflTransGen.head_induction_on with
    | refl => exact ⟨[],by simp [walk]⟩
    | head he h ih =>
      rename_i u v
      obtain ⟨vs,hend,hchain⟩ := ih
      exact ⟨v::vs,by exact ⟨hend,List.isChain_cons_cons.mpr ⟨he,hchain⟩⟩⟩

variable {H : Nat}

theorem logicalArc_graph (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (W : Nat) (hW : Fits H s W)
    (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) (x y : Logical (Dir H) t s)
    (h : logicalArc s a b x y) :
    graph hh S s W hW a b (embed hh S s W hW (physical hh S s (root 128) x))
      (embed hh S s W hW (physical hh S s (root 128) y)) = true := by
  apply (graph_on hh S s W hW _ _ _).mpr
  rcases h with h|h|h
  · exact Or.inl (Or.inl ⟨x,y,h,rfl,rfl⟩)
  · exact Or.inl (Or.inr ⟨x,y,h,rfl,rfl⟩)
  · exact Or.inr ⟨x,y,h,rfl,rfl⟩

theorem lemma7_forward (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (W : Nat) (hW : Fits H s W)
    (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (h : Success s a b) : reachable (graph hh S s W hW a b) (source hh S s W hW) (sink hh S s W hW) := by
  apply reachable_rtc.mpr
  exact (success_logical s a b h).lift
    (fun x => embed hh S s W hW (physical hh S s (root 128) x))
    (fun _ _ => logicalArc_graph hh S s W hW a b _ _)

end
end Reach285.RecGraph
