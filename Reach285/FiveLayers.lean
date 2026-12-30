import Reach285.TraceInfo
import Reach285.ForgetSite
import Reach285.ArcSplit

/-! The five-stage graph of v7 p.3 on exactly 4G+2 vertices. The two
local graphs are computed solely from their owners' visible data. The
eleven padding edges for the later recursive construction are not used. -/
namespace Reach285.FiveLayers
noncomputable section
open Reweight AtlasA

variable {G : Nat}

inductive Node (G : Nat)
  | src
  | l (i : Fin G)
  | u (i : Fin G)
  | v (j : Fin G)
  | r (j : Fin G)
  | dst

def tag (G : Nat) : Node G ≃ Bool ⊕ (Fin G × Bool × Bool) where
  toFun
    | .src => .inl false
    | .dst => .inl true
    | .l i => .inr (i,false,false)
    | .u i => .inr (i,false,true)
    | .v i => .inr (i,true,false)
    | .r i => .inr (i,true,true)
  invFun
    | .inl false => .src
    | .inl true => .dst
    | .inr (i,false,false) => .l i
    | .inr (i,false,true) => .u i
    | .inr (i,true,false) => .v i
    | .inr (i,true,true) => .r i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with b | ⟨i,b,c⟩
    · cases b <;> rfl
    · cases b <;> cases c <;> rfl

def label (G : Nat) : Node G ≃ Fin (4*G+2) :=
  (tag G).trans (Fintype.equivFinOfCardEq (by simp; omega))

theorem endpoints_ne (G : Nat) : label G .src ≠ label G .dst :=
  (label G).injective.ne (by intro h; cases h)

structure Left (G : Nat) where
  a : Fin G → Bool
  a' : Fin G → Bool
  matrix : Site G → Bool

structure Right (G : Nat) where
  b : Fin G → Bool
  b' : Fin G → Bool

def left (h : Site G) (z : Bool) (w : Coord G → Bool) : Left G where
  a i := (pairBits h.1 (fun x => w (.inl x)) i).1
  a' j := (pairBits h.2 (fun x => w (.inr (.inl x))) j).1
  matrix := matrixBit h z w

def right (h : Site G) (w : Coord G → Bool) : Right G where
  b i := (pairBits h.1 (fun x => w (.inl x)) i).2
  b' j := (pairBits h.2 (fun x => w (.inr (.inl x))) j).2

def leftArc (a : Left G) : Node G → Node G → Bool
  | .src, .l i => a.a i
  | .u i, .v j => a.matrix (i,j)
  | .r j, .dst => a.a' j
  | _, _ => false

def rightArc (b : Right G) : Node G → Node G → Bool
  | .l i, .u k => decide (i = k) && b.b i
  | .v j, .r k => decide (j = k) && b.b' j
  | _, _ => false

def asGraph (e : Node G → Node G → Bool) : Graph (4*G+2) :=
  fun i j => e ((label G).symm i) ((label G).symm j)

def graph (a : Left G) (b : Right G) : Graph (4*G+2) :=
  asGraph (fun x y => leftArc a x y || rightArc b x y)

theorem graph_on (a : Left G) (b : Right G) (x y : Node G) :
    graph a b (label G x) (label G y) = (leftArc a x y || rightArc b x y) := by
  simp [graph, asGraph]

theorem no_loops (a : Left G) (b : Right G) (i : Fin (4*G+2)) : graph a b i i = false := by
  obtain ⟨x,rfl⟩ := (label G).surjective i
  rw [graph_on]
  cases x <;> rfl

theorem exclusive (a : Left G) (b : Right G) (x y : Node G)
    (hl : leftArc a x y = true) (hr : rightArc b x y = true) : False := by
  cases x <;> cases y <;> simp [leftArc, rightArc] at hl hr

theorem local_order (a : Left G) (b : Right G) :
    (arcList (asGraph (leftArc a)) ++ arcList (asGraph (rightArc b))).Perm (arcList (graph a b)) := by
  refine arcList_split (nodup_arcList _) (nodup_arcList _) ?_ ?_
  · rintro ⟨i,j⟩ hi hj
    exact exclusive a b _ _ (mem_arcList.mp hi) (mem_arcList.mp hj)
  · intro i j
    rw [mem_arcList, mem_arcList]
    exact Bool.or_eq_true_iff

theorem invariant {n : Nat} {g : Graph n} {s t : Fin n}
    (I : Fin n → Prop) (init : I s) (step : ∀ x y, I x → g x y = true → I y)
    (h : reachable g s t) : I t := by
  obtain ⟨vs,hl,hc⟩ := h
  induction vs generalizing s with
  | nil =>
    simp at hl
    exact hl ▸ init
  | cons y ys ih =>
    obtain ⟨he,ht⟩ := List.isChain_cons_cons.mp hc
    exact ih (step s y init he) (by simpa using hl) ht

theorem pair_ones (k i : Fin G) (w : Fin G × Bool → Bool) :
    (pairBits k w i).1 = true → (pairBits k w i).2 = true → i = k := by
  by_cases he : i = k
  · exact fun _ _ => he
  cases hc : w (i,false) <;> simp [pairBits,he,hc]

def visited (h : Site G) (z : Bool) (w : Coord G → Bool) : Node G → Prop
  | .src => True
  | .l i => (left h z w).a i = true
  | .u i => i = h.1
  | .v j => (left h z w).matrix (h.1,j) = true
  | .r j => (left h z w).matrix (h.1,j) = true ∧ (right h w).b' j = true
  | .dst => z = true

theorem visited_step (h : Site G) (z : Bool) (w : Coord G → Bool)
    (x y : Node G) (hi : visited h z w x)
    (he : (leftArc (left h z w) x y || rightArc (right h w) x y) = true) :
    visited h z w y := by
  cases x <;> cases y <;> simp [leftArc, rightArc, visited] at hi he ⊢
  · exact he
  · rw [← he.1]
    exact pair_ones h.1 _ (fun x => w (.inl x)) hi he.2
  · rwa [hi] at he
  · rw [← he.1]
    exact ⟨hi,he.2⟩
  · rename_i j
    have hj := pair_ones h.2 j (fun x => w (.inr (.inl x))) he hi.2
    simpa [left, matrixBit, hj] using hi.1

theorem reachable_iff (h : Site G) (z : Bool) (w : Coord G → Bool) :
    reachable (graph (left h z w) (right h w)) (label G .src) (label G .dst) ↔ z = true := by
  constructor
  · intro hr
    have hs : ∀ i j, visited h z w ((label G).symm i) →
        graph (left h z w) (right h w) i j = true → visited h z w ((label G).symm j) :=
      fun _ _ => visited_step h z w _ _
    have hi := invariant (fun i => visited h z w ((label G).symm i))
      (by simp [visited]) hs hr
    simpa [visited] using hi
  · intro hz
    refine ⟨[label G (.l h.1), label G (.u h.1), label G (.v h.2), label G (.r h.2),
      label G .dst], ?_⟩
    simp [walk, graph_on, leftArc, rightArc, left, right, pairBits, matrixBit, hz]

variable {d : Nat}

def location (d : Nat) (_ : Site (d+1)) : ℝ := 1/((d:ℝ)+1)^2

theorem location_law (d : Nat) : IsLaw (location d) := by
  constructor
  · intro i; unfold location; positivity
  · simp [location, Site]
    field_simp

abbrev Space (d : Nat) := Site (d+1) × Draw d

abbrev Latent (d : Nat) := Site (d+1) × (Fin (d+1) → Bool) × (Fin (d+1) → Bool)

def latent (r : Space d) : Latent d :=
  (r.1, fun i => r.2 (.inl (i,false)), fun j => r.2 (.inr (.inl (j,false))))

def samples (d : Nat) (z : Bool) :
    Samples (label (d+1) .src) (label (d+1) .dst) z where
  X := Space d
  μ := original (location d)
  nonneg := (original_law (location_law d)).nonneg
  mass := (original_law (location_law d)).mass
  left s := arcList (asGraph (leftArc (left s.1 z s.2)))
  right s := arcList (asGraph (rightArc (right s.1 s.2)))
  graph s := graph (left s.1 z s.2) (right s.1 s.2)
  simple _ := no_loops _ _
  order _ := local_order _ _
  correct _ := reachable_iff _ _ _

theorem latent_eq (d : Nat) :
    (samples d false).latentLaw latent = (samples d true).latentLaw latent := rfl

theorem bob_eq (r : Space d) : (samples d false).bob r = (samples d true).bob r := rfl

theorem law_unit {X Y : Type} [Fintype X] [DecidableEq Y] (μ : X → ℝ) (p : X → Y) :
    OutputGap.law μ (fun x (_ : Unit) => p x) = OutputGap.push p μ := by
  funext y
  rw [OutputGap.law, OutputGap.push, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases he : p x = y <;> simp [he]

def observe {B W : Nat} (π : Alternating B W) (q : Nat) (z : Bool) (r : Space d) :
    Latent d × Trace B W q :=
  (latent r, π.trace q ((samples d z).alice r) ((samples d z).bob r))

open scoped Classical

theorem joint_eq {B W : Nat} (π : Alternating B W) (q : Nat) (z : Bool) (d : Nat) :
    (samples d z).jointLaw latent π q =
      OutputGap.push (observe π q z) (original (location d)) :=
  by
    unfold Samples.jointLaw
    convert law_unit (original (location d)) (observe π q z) using 2 <;> rfl

theorem joint_compare {B W : Nat} (π : Alternating B W) (q : Nat) (hd : 0 < d) :
    OutputGap.tv ((samples d false).jointLaw latent π q) ((samples d true).jointLaw latent π q) ≤
      Real.sqrt (6*(d:ℝ)+25) / d +
        OutputGap.tv (revealed (location d) id (observe π q false))
          (revealed (location d) id (observe π q true)) := by
  rw [joint_eq, joint_eq]
  exact compare_revealed (location_law d) hd id _ _

end
end Reach285.FiveLayers
