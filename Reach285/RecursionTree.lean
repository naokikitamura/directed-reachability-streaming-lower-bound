import Reach285.Schedule
import Reach285.TreeNumerics

/-! The actual tree, not just existence of a bounded-depth shape.
Every constructor stores the scheduler state and the budget invariant.
Its erasure is the InputTree used by the communication family and graph. -/
namespace Reach285.RecGraph
noncomputable section

def shortWidth (k : Nat) : Nat := 8*k^2+64

structure Node where
  clock : Schedule.State
  exp : Nat
  q : Nat
  u : Nat

def Node.W (s : Node) : Nat := 2^s.exp

def Node.left (s : Node) : Node :=
  ⟨Schedule.left s.clock,s.exp-aLoss,s.q+1,s.u⟩

def Node.right (k : Nat) (s : Node) : Node :=
  ⟨Schedule.right s.clock,s.exp-bLoss,s.q+1,s.u+shortWidth k⟩

def Node.root (k : Nat) : Node :=
  ⟨Schedule.root k,393216*k,0,0⟩

/-- The communication base parameter is one less than the number of
groups in the five-layer graph. -/
def Node.base (s : Node) : Nat := s.W/8-1

structure GoodNode (k : Nat) (s : Node) : Prop where
  valid : Schedule.Valid s.clock
  rounds : s.clock.r ≤ 2^k
  counts : ∀ i, s.clock.D i ≤ s.q
  shrink : Schedule.Z s.clock < Schedule.limit k s.q
  depth : s.q ≤ 4*k
  exponent : 65536*k + aLoss*(4*k-s.q) ≤ s.exp
  width : s.u ≤ s.q*shortWidth k

theorem root_good (k : Nat) : GoodNode k (Node.root k) := by
  refine ⟨Schedule.root_valid k,le_rfl,?_,Schedule.root_limit k,?_,?_,?_⟩
  · intro i; exact le_refl 0
  · change 0 ≤ 4*k; omega
  · change 65536*k+aLoss*(4*k-0) ≤ 393216*k
    unfold aLoss
    omega
  · change 0 ≤ 0*shortWidth k; omega

theorem GoodNode.live_depth {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) : s.q < 4*k := by
  by_contra! h
  have he : s.q = 4*k := le_antisymm g.depth h
  have hz := g.shrink
  rw [he] at hz
  have hs := Schedule.lemma9_stop g.valid hz
  rcases hs with hs|hs
  · exact (Nat.ne_of_gt hl.1) hs
  · exact (not_lt_of_ge hs) hl.2

theorem GoodNode.left_loss {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) : aLoss ≤ s.exp := by
  have hq := g.live_depth hl
  have he := g.exponent
  have hm : 1 ≤ 4*k-s.q := by omega
  exact (by simpa using Nat.mul_le_mul_left aLoss hm : aLoss ≤ aLoss*(4*k-s.q)).trans (by omega)

theorem GoodNode.right_loss {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) : bLoss ≤ s.exp :=
  (by decide : bLoss ≤ aLoss).trans (g.left_loss hl)

theorem GoodNode.left_good {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) : GoodNode k s.left := by
  have hq := g.live_depth hl
  have he := g.exponent
  refine ⟨Schedule.left_valid g.valid hl,?_,?_,(Schedule.branch_limits hl g.shrink).1,?_,?_,?_⟩
  · change Schedule.cut s.clock ≤ 2^k
    exact (Schedule.cut_le s.clock).trans ((Nat.sub_le _ _).trans g.rounds)
  · intro i
    change s.clock.D i ≤ s.q+1
    exact (g.counts i).trans (Nat.le_succ _)
  · change s.q+1 ≤ 4*k
    omega
  · change 65536*k+aLoss*(4*k-(s.q+1)) ≤ s.exp-aLoss
    unfold aLoss at *
    omega
  · change s.u ≤ (s.q+1)*shortWidth k
    exact g.width.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem GoodNode.right_good {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) : GoodNode k (s.right k) := by
  have hq := g.live_depth hl
  have he := g.exponent
  refine ⟨Schedule.right_valid g.valid,g.rounds,?_,(Schedule.branch_limits hl g.shrink).2,?_,?_,?_⟩
  · intro i
    change Schedule.advance s.clock.D (Schedule.cut s.clock) i ≤ s.q+1
    unfold Schedule.advance
    have hi := g.counts i
    split <;> omega
  · change s.q+1 ≤ 4*k
    omega
  · change 65536*k+aLoss*(4*k-(s.q+1)) ≤ s.exp-bLoss
    unfold aLoss bLoss at *
    omega
  · change s.u+shortWidth k ≤ (s.q+1)*shortWidth k
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right g.width _

theorem GoodNode.W_lower {k : Nat} {s : Node} (g : GoodNode k s) :
    2^(65536*k) ≤ s.W :=
  Nat.pow_le_pow_right (by decide) (by have := g.exponent; omega)

theorem GoodNode.W_parent {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    32*d H0 ≤ s.W :=
  parent_min.le.trans ( (Nat.pow_le_pow_right (by decide : 0 < (2:Nat))
    (show 5+32768 ≤ 65536*k from by omega)).trans g.W_lower)

theorem GoodNode.W_26 {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    26 ≤ s.W := by
  have h : (2:Nat)^5 ≤ 2^(65536*k) := Nat.pow_le_pow_right (by decide) (by omega)
  exact (by decide : 26 ≤ (2:Nat)^5).trans (h.trans g.W_lower)

theorem GoodNode.base_eq {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    s.base+1 = s.W/8 := by
  have hw := g.W_26 hk
  unfold Node.base
  omega

theorem GoodNode.base_ge {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    2 ≤ s.base := by
  have hw := g.W_26 hk
  unfold Node.base
  omega

theorem GoodNode.left_budget {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) :
    s.left.W = s.W/(64*d H0*F H0) := by
  rw [denom_left]
  exact (Nat.pow_div (g.left_loss hl) (by decide : 0 < (2:Nat))).symm

theorem GoodNode.right_budget {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) :
    (s.right k).W = s.W/(64*F H0) := by
  rw [denom_right]
  exact (Nat.pow_div (g.right_loss hl) (by decide : 0 < (2:Nat))).symm

theorem GoodNode.left_exact {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) :
    s.left.W*(64*d H0*F H0) = s.W := by
  rw [denom_left]
  exact Nat.pow_sub_mul_pow 2 (g.left_loss hl)

theorem GoodNode.right_exact {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) :
    (s.right k).W*(64*F H0) = s.W := by
  rw [denom_right]
  exact Nat.pow_sub_mul_pow 2 (g.right_loss hl)

/-- A certified recursion plan: no arbitrary terminal node, and no fork
when stopping is required. It carries the actual state at every node.
There is only one A child because its two geometric appearances use
the same raw input (and Lemma 4 is incorporated locally). -/
inductive Plan (k : Nat) : Node → Type where
  | leaf {s : Node} (g : GoodNode k s) (h : Schedule.stopped k s.clock) : Plan k s
  | fork {s : Node} (g : GoodNode k s) (h : Schedule.live k s.clock)
      (A : Plan k s.left) (B : Plan k (s.right k)) : Plan k s

/-- Structural recursion on the remaining depth. Fuel zero can only
occur at a stopped node, by Lemma 9. -/
def buildPlan (k fuel : Nat) (s : Node) (g : GoodNode k s)
    (hq : s.q+fuel = 4*k) : Plan k s := by
  classical
  induction fuel generalizing s with
  | zero =>
    have hz := g.shrink
    have he : s.q = 4*k := by omega
    rw [he] at hz
    exact .leaf g (Schedule.lemma9_stop g.valid hz)
  | succ fuel ih =>
    by_cases hs : Schedule.stopped k s.clock
    · exact .leaf g hs
    · have hl := Schedule.not_stopped_live g.valid hs
      exact .fork g hl (ih s.left (g.left_good hl) (by change s.q+1+fuel = 4*k; omega))
        (ih (s.right k) (g.right_good hl) (by change s.q+1+fuel = 4*k; omega))

def rootPlan (k : Nat) : Plan k (Node.root k) :=
  buildPlan k (4*k) (Node.root k) (root_good k) (by simp [Node.root])

def Plan.inputTree {k : Nat} {s : Node} : Plan k s → InputTree
  | .leaf _ _ => .leaf s.base
  | .fork _ _ A B => .fork A.inputTree B.inputTree

def Plan.height {k : Nat} {s : Node} : Plan k s → Nat
  | .leaf _ _ => 0
  | .fork _ _ A B => max A.height B.height + 1

theorem Plan.good {k : Nat} {s : Node} (p : Plan k s) : GoodNode k s := by
  cases p with
  | leaf g _ => exact g
  | fork g _ _ _ => exact g

theorem Plan.depth_bound {k : Nat} {s : Node} (p : Plan k s) :
    s.q+p.height ≤ 4*k := by
  induction p with
  | leaf g _ => exact g.depth
  | @fork s g hl A B ihA ihB =>
    change s.left.q+A.height ≤ 4*k at ihA
    change (s.right k).q+B.height ≤ 4*k at ihB
    change s.q+1+A.height ≤ 4*k at ihA
    change s.q+1+B.height ≤ 4*k at ihB
    change s.q+(max A.height B.height+1) ≤ 4*k
    omega

theorem Plan.fits {k : Nat} {s : Node} (hk : 1 ≤ k) (p : Plan k s) :
    Fits H0 p.inputTree.shape s.W := by
  induction p with
  | @leaf s g hs =>
    change Fits H0 (.leaf (s.base+1)) s.W
    rw [g.base_eq hk]
    exact fits_leaf_budget H0 s.W (g.W_26 hk)
  | @fork s g hl A B ihA ihB =>
    change 32*d H0 ≤ s.W ∧ Fits H0 A.inputTree.shape (s.W/(64*d H0*F H0)) ∧
      Fits H0 B.inputTree.shape (s.W/(64*F H0))
    rw [← g.left_budget hl,← g.right_budget hl]
    exact ⟨g.W_parent hk,ihA,ihB⟩

def rootTree (k : Nat) : InputTree := (rootPlan k).inputTree

theorem root_height (k : Nat) : (rootPlan k).height ≤ 4*k :=
  by simpa only [Node.root,Nat.zero_add] using (rootPlan k).depth_bound

theorem root_fits (k : Nat) (hk : 1 ≤ k) :
    Fits H0 (rootTree k).shape (2^(393216*k)) :=
  (rootPlan k).fits hk

end
end Reach285.RecGraph
