import Reach285.BaseSamples

/-! Public padding at the end of the five input-dependent layers (v7 pp.10–11).
The tail is shared across all the branches within each logical base copy. -/
namespace Reach285.BasePadded
noncomputable section
open AtlasA Reweight
variable {G : Nat}

abbrev Node (G : Nat) := FiveLayers.Node G ⊕ Fin 11

def label (G : Nat) : Node G ≃ Fin (4*G+13) :=
  (Equiv.sumCongr (FiveLayers.label G) (Equiv.refl (Fin 11))).trans
    (Fintype.equivFinOfCardEq (by simp))

def src : Node G := .inl .src
def dst : Node G := .inr ⟨10, by decide⟩

def stage : Node G → Nat
  | .inl .src => 0
  | .inl (.l _) => 1
  | .inl (.u _) => 2
  | .inl (.v _) => 3
  | .inl (.r _) => 4
  | .inl .dst => 5
  | .inr i => 6+i.val

def publicArc : Node G → Node G → Bool
  | .inl .dst, .inr k => decide (k.val = 0)
  | .inr i, .inr j => decide (j.val = i.val+1)
  | _, _ => false

def leftArc (a : FiveLayers.Left G) (x y : Node G) : Bool :=
  match x,y with
  | .inl x, .inl y => FiveLayers.leftArc a x y
  | x,y => publicArc x y

def rightArc (b : FiveLayers.Right G) : Node G → Node G → Bool
  | .inl x, .inl y => FiveLayers.rightArc b x y
  | _, _ => false

def asGraph (e : Node G → Node G → Bool) : Graph (4*G+13) :=
  fun i j => e ((label G).symm i) ((label G).symm j)

def graph (a : FiveLayers.Left G) (b : FiveLayers.Right G) : Graph (4*G+13) :=
  asGraph (fun x y => leftArc a x y || rightArc b x y)

theorem graph_on (a : FiveLayers.Left G) (b : FiveLayers.Right G) (x y : Node G) :
    graph a b (label G x) (label G y) = (leftArc a x y || rightArc b x y) := by
  simp [graph,asGraph]

theorem stage_le (x : Node G) : stage x ≤ 16 := by
  rcases x with x | i
  · cases x <;> simp [stage]
  · have := i.isLt
    simp [stage]; omega

theorem stage_zero (x : Node G) : stage x = 0 ↔ x = src := by
  rcases x with x | i
  · cases x <;> simp [stage,src]
  · simp [stage,src]

theorem stage_last (x : Node G) : stage x = 16 ↔ x = dst := by
  rcases x with x | i
  · cases x <;> simp [stage,dst]
  · simp [stage,dst,Fin.ext_iff]; omega

theorem arc_step (a : FiveLayers.Left G) (b : FiveLayers.Right G) (x y : Node G)
    (he : (leftArc a x y || rightArc b x y) = true) : stage y = stage x+1 := by
  rcases x with x|i <;> rcases y with y|j
  · cases x <;> cases y <;> simp [leftArc,rightArc,FiveLayers.leftArc,
      FiveLayers.rightArc,stage] at he ⊢
  · cases x <;> simp [leftArc,rightArc,publicArc,stage] at he ⊢
    omega
  · cases y <;> simp [leftArc,rightArc,publicArc] at he
  · simp [leftArc,rightArc,publicArc,stage] at he ⊢
    omega

theorem exclusive (a : FiveLayers.Left G) (b : FiveLayers.Right G) (x y : Node G)
    (hl : leftArc a x y = true) (hr : rightArc b x y = true) : False := by
  rcases x with x|i <;> rcases y with y|j
  · exact FiveLayers.exclusive a b x y hl hr
  all_goals simp [rightArc] at hr

theorem no_loops (a : FiveLayers.Left G) (b : FiveLayers.Right G) (i : Fin (4*G+13)) :
    graph a b i i = false := by
  obtain ⟨x,rfl⟩ := (label G).surjective i
  rw [graph_on]
  cases h : (leftArc a x x || rightArc b x x)
  · rfl
  · have := arc_step a b x x h
    omega

theorem local_order (a : FiveLayers.Left G) (b : FiveLayers.Right G) :
    (arcList (asGraph (leftArc a)) ++ arcList (asGraph (rightArc b))).Perm
      (arcList (graph a b)) := by
  refine arcList_split (nodup_arcList _) (nodup_arcList _) ?_ ?_
  · rintro ⟨i,j⟩ hi hj
    exact exclusive a b _ _ (mem_arcList.mp hi) (mem_arcList.mp hj)
  · intro i j
    rw [mem_arcList,mem_arcList]
    exact Bool.or_eq_true_iff

def visited (h : Site G) (z : Bool) (w : Coord G → Bool) : Node G → Prop
  | .inl x => FiveLayers.visited h z w x
  | .inr _ => z = true

theorem visited_step (h : Site G) (z : Bool) (w : Coord G → Bool) (x y : Node G)
    (hi : visited h z w x)
    (he : (leftArc (FiveLayers.left h z w) x y || rightArc (FiveLayers.right h w) x y) = true) :
    visited h z w y := by
  rcases x with x|i <;> rcases y with y|j
  · exact FiveLayers.visited_step h z w x y hi he
  · cases x <;> simp [leftArc,rightArc,publicArc,visited,FiveLayers.visited] at he hi ⊢
    exact hi
  · cases y <;> simp [leftArc,rightArc,publicArc] at he
  · exact hi

theorem reachable_iff (h : Site G) (z : Bool) (w : Coord G → Bool) :
    reachable (graph (FiveLayers.left h z w) (FiveLayers.right h w))
      (label G src) (label G dst) ↔ z = true := by
  constructor
  · intro hr
    have hs : ∀ i j, visited h z w ((label G).symm i) →
        graph (FiveLayers.left h z w) (FiveLayers.right h w) i j = true →
        visited h z w ((label G).symm j) :=
      fun _ _ => visited_step h z w _ _
    have hi := FiveLayers.invariant (fun i => visited h z w ((label G).symm i))
      (by simp [src,visited,FiveLayers.visited]) hs hr
    simpa [dst,visited] using hi
  · intro hz
    refine ⟨[label G (.inl (.l h.1)), label G (.inl (.u h.1)),
      label G (.inl (.v h.2)), label G (.inl (.r h.2)), label G (.inl .dst),
      label G (.inr 0), label G (.inr 1), label G (.inr 2), label G (.inr 3),
      label G (.inr 4), label G (.inr 5), label G (.inr 6), label G (.inr 7),
      label G (.inr 8), label G (.inr 9), label G (.inr 10)], ?_⟩
    simp [walk,src,dst,graph_on,leftArc,rightArc,publicArc,FiveLayers.leftArc,
      FiveLayers.rightArc,FiveLayers.left,FiveLayers.right,pairBits,matrixBit,hz]

def samples (d : Nat) (z : Bool) :
    Samples (label (d+1) src) (label (d+1) dst) z where
  X := FiveLayers.Space d
  μ := original (FiveLayers.location d)
  nonneg := (original_law (FiveLayers.location_law d)).nonneg
  mass := (original_law (FiveLayers.location_law d)).mass
  left s := arcList (asGraph (leftArc (FiveLayers.left s.1 z s.2)))
  right s := arcList (asGraph (rightArc (FiveLayers.right s.1 s.2)))
  graph s := graph (FiveLayers.left s.1 z s.2) (FiveLayers.right s.1 s.2)
  simple _ := no_loops _ _
  order _ := local_order _ _
  correct _ := reachable_iff _ _ _

theorem sample_raw_views {d : Nat} (z : Bool) (s : FiveLayers.Space d) :
    (samples d z).left s =
      arcList (asGraph (leftArc (Reach285.leftView (Base.rawFive s.1 z s.2).1
        (Base.rawFive s.1 z s.2).2.1))) ∧
    (samples d z).right s =
      arcList (asGraph (rightArc (Reach285.rightView (Base.rawFive s.1 z s.2).2.2))) := by
  rw [(Base.rawFive_views s.1 z s.2).1,(Base.rawFive_views s.1 z s.2).2]
  exact ⟨rfl,rfl⟩

end
end Reach285.BasePadded
