import Reach285.GraphArcs
import Reach285.GraphBudget

/-! Input arc decoding and finite, separately generated edge lists.
The same endpoint pair cannot stand for two distinct private input arcs. -/
namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA
open scoped Classical
variable {H t : Nat}

theorem Private.velocity (hh : 0 < H) (S : Fibres 128 H t) {b : Bool} {s : Shape}
    {a : Raw (Dir H) t b s} {x y : Logical (Dir H) t s}
    (h : Private (Dir H) t b s a x y) (f : Frame 128) :
    (actual hh S s f y).V = (actual hh S s f x).V ∧
    (actual hh S s f y).P = (actual hh S s f x).P+(actual hh S s f x).V ∧
    (actual hh S s f y).T = (actual hh S s f x).T+Geo.sq (actual hh S s f x).V := by
  induction h generalizing f with
  | leaf a h =>
    have he := base_input_step h
    simp [actual,atTime,he,pos_next,clock_next]
  | insideL a g k h ih => exact ih _
  | insideB a g k h ih => exact ih _
  | insideR a g k h ih => exact ih _

/-- The two endpoint keys recover the unique logical input arc, even
when comparing different raw inputs. The source and destination logical
vertices identify the input leaf and its internal endpoints. -/
theorem private_witness_unique (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    {b c : Bool} {a : Raw (Dir H) t b s} {a' : Raw (Dir H) t c s}
    {x y u v : Logical (Dir H) t s}
    (h : Private (Dir H) t b s a x y) (h' : Private (Dir H) t c s a' u v)
    (hx : physical hh S s f x = physical hh S s f u)
    (hy : physical hh S s f y = physical hh S s f v) : x = u ∧ y = v ∧ b = c := by
  have hX := (physical_eq_iff hh S s f x u).mp hx
  have hY := (physical_eq_iff hh S s f y v).mp hy
  have hv := h.velocity hh S f
  have hv' := h'.velocity hh S f
  have hve : (actual hh S s f x).V = (actual hh S s f u).V := by
    rw [hv.2.1,hv'.2.1,hX.2.1,add_right_inj] at hY
    exact hY.2.1
  have hkind := h.kind
  rw [hX.1,hY.1,h'.kind] at hkind
  exact ⟨physical_decode hh S s f x u hx hve,
    physical_decode hh S s f y v hy (by rw [hv.1,hv'.1]; exact hve), Option.some.inj hkind.symm⟩

def label (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128) :
    Physical hh S s f ≃ Fin (Fintype.card (Physical hh S s f)) :=
  Fintype.equivFin _

def embed (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (W : Nat) (hW : Fits H s W) :
    Physical hh S s (root 128) ↪ Fin W :=
  (label hh S s (root 128)).toEmbedding.trans (Fin.castLEEmb (lemma8_root hh S s W hW))

variable (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (W : Nat) (hW : Fits H s W)

def graphOf (e : Physical hh S s (root 128) → Physical hh S s (root 128) → Prop) : Graph W :=
  fun i j => decide (∃ x y, e x y ∧ embed hh S s W hW x = i ∧ embed hh S s W hW y = j)

theorem graph_on (e : Physical hh S s (root 128) → Physical hh S s (root 128) → Prop)
    (x y : Physical hh S s (root 128)) :
    graphOf hh S s W hW e (embed hh S s W hW x) (embed hh S s W hW y) = true ↔ e x y := by
  simp only [graphOf,decide_eq_true_eq,(embed hh S s W hW).injective.eq_iff]
  constructor
  · rintro ⟨u,v,h,rfl,rfl⟩
    exact h
  · intro h
    exact ⟨x,y,h,rfl,rfl⟩

def graph (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) : Graph W :=
  graphOf hh S s W hW (arc hh S s (root 128) a b)

def aliceEdges (a : Raw (Dir H) t true s) : List (Fin W × Fin W) :=
  arcList (graphOf hh S s W hW (leftArc hh S s (root 128) a))

def bobEdges (b : Raw (Dir H) t false s) : List (Fin W × Fin W) :=
  arcList (graphOf hh S s W hW (rightArc hh S s (root 128) b))

theorem graph_simple (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) (i : Fin W) :
    graph hh S s W hW a b i i = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨x,y,h,hx,hy⟩ := of_decide_eq_true he
  have he := (embed hh S s W hW).injective (hx.trans hy.symm)
  subst y
  exact no_loop hh S s (root 128) a b x h

theorem local_order (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) :
    (aliceEdges hh S s W hW a ++ bobEdges hh S s W hW b).Perm
      (arcList (graph hh S s W hW a b)) := by
  refine arcList_split (nodup_arcList _) (nodup_arcList _) ?_ ?_
  · rintro ⟨i,j⟩ hl hr
    obtain ⟨x,y,hx,hi,hj⟩ := of_decide_eq_true (mem_arcList.mp hl)
    obtain ⟨u,v,hu,hi',hj'⟩ := of_decide_eq_true (mem_arcList.mp hr)
    have h1 := (embed hh S s W hW).injective (hi.trans hi'.symm)
    have h2 := (embed hh S s W hW).injective (hj.trans hj'.symm)
    subst u
    subst v
    exact ownership hh S s (root 128) a b x y hx hu
  · intro i j
    constructor
    · intro h
      obtain ⟨x,y,hx,hi,hj⟩ := of_decide_eq_true h
      rcases hx with h|h
      · exact Or.inl (mem_arcList.mpr (decide_eq_true ⟨x,y,h,hi,hj⟩))
      · exact Or.inr (mem_arcList.mpr (decide_eq_true ⟨x,y,h,hi,hj⟩))
    · rintro (h|h)
      · obtain ⟨x,y,hx,hi,hj⟩ := of_decide_eq_true (mem_arcList.mp h)
        exact decide_eq_true ⟨x,y,Or.inl hx,hi,hj⟩
      · obtain ⟨x,y,hx,hi,hj⟩ := of_decide_eq_true (mem_arcList.mp h)
        exact decide_eq_true ⟨x,y,Or.inr hx,hi,hj⟩

end
end Reach285.RecGraph
