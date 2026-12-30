import Reach285.RecursionTree

/-! Link the certified, scheduled tree of p.16 to the actual family
and Fin n graph of p.18. All parameters and the tree are determined
by k; the raw input only determines which private arcs exist. -/
namespace Reach285.RecGraph
noncomputable section
open Geo

def InputTree.height : InputTree → Nat
  | .leaf _ => 0
  | .fork A B => max A.height B.height+1

theorem Plan.input_height {k : Nat} {s : Node} (p : Plan k s) :
    p.inputTree.height = p.height := by
  induction p with
  | leaf _ _ => rfl
  | fork _ _ A B ihA ihB =>
    change max A.inputTree.height B.inputTree.height+1 = max A.height B.height+1
    rw [ihA,ihB]

theorem root_tree_height (k : Nat) : (rootTree k).height ≤ 4*k := by
  unfold rootTree
  rw [Plan.input_height]
  exact root_height k

def nRoot (k : Nat) : Nat := 2^(393216*k)

theorem nRoot_ge_two {k : Nat} (hk : 1 ≤ k) : 2 ≤ nRoot k :=
  Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show 1 ≤ 393216*k from by omega)

def rootFibres : Fibres 128 H0 candidates0 := makeFibres H0_pos 128

theorem root_vertex_bound (k : Nat) (hk : 1 ≤ k) :
    Fintype.card (Physical H0_pos rootFibres (rootTree k).shape (Geo.root 128)) ≤ nRoot k :=
  lemma8_root H0_pos rootFibres _ _ (root_fits k hk)

def rootSource (k : Nat) (hk : 1 ≤ k) : Fin (nRoot k) :=
  source H0_pos rootFibres (rootTree k).shape _ (root_fits k hk)

def rootSink (k : Nat) (hk : 1 ≤ k) : Fin (nRoot k) :=
  sink H0_pos rootFibres (rootTree k).shape _ (root_fits k hk)

theorem root_source_ne_sink (k : Nat) (hk : 1 ≤ k) :
    rootSource k hk ≠ rootSink k hk :=
  source_ne_sink H0_pos rootFibres _ _ (root_fits k hk)

/-- The two concrete distributions needed for HardAt. At this point
the graph correctness and size are proved; hardness is still separate. -/
def rootSamples (k : Nat) (hk : 1 ≤ k) (z : Bool) :
    Samples (rootSource k hk) (rootSink k hk) z :=
  graphSamples H0_pos rootFibres (rootTree k) _ (root_fits k hk) candidates_pos z

theorem root_samples_expectation (k : Nat) (hk : 1 ≤ k) (z : Bool)
    (f : FullInput H0 candidates0 (rootTree k) → ℝ) :
    ∑ x : Support H0_pos candidates_pos (rootTree k) z, (rootSamples k hk z).μ x*f x.val =
      ∑ x, fullLaw (D H0_pos (rootTree k) candidates_pos) z x*f x :=
  graphSamples_expectation H0_pos rootFibres _ _ (root_fits k hk) candidates_pos z f

end
end Reach285.RecGraph
