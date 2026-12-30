import Reach285.GraphHardPair
import Reach285.RootError

/-! Close the remaining root property and apply the already verified
reduction from the official machine model. There are no hypotheses on
the streaming machine beyond the exact statement in the supplied
official Lean definitions. -/
namespace Reach285.RecGraph
noncomputable section

theorem root_hardPair (k : Nat) (hk : 12 ≤ k) :
    HardPair (rootSamples k (by omega) false)
      (rootSamples k (by omega) true) (2^k) (nRoot k * 2^(8192*k)) := by
  apply graph_hardPair _ _ _ _ _ _ (root_Hu_small k hk)
  · simp [rootInfo]
  · intro i hi _
    simp only [rootInfo,if_neg (Nat.ne_of_gt hi),Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,le_refl]

theorem hardAt_root (k : Nat) (hk : 12 ≤ k) : HardAt (2^(393216*k)) k := by
  have hk' : 1 ≤ k := by omega
  exact ⟨nRoot_ge_two hk',rootSource k hk',rootSink k hk',root_source_ne_sink k hk',
    rootSamples k hk' false,rootSamples k hk' true,root_hardPair k hk⟩

end
end Reach285.RecGraph

namespace Reach285

theorem v7Root : V7Root := by
  intro k₀
  let k := max k₀ 12
  exact ⟨k,le_max_left _ _,RecGraph.hardAt_root k (le_max_right _ _)⟩

end Reach285

/-- No machine with the polylogarithmic-pass and near-linear-space
guarantees in the official statement can solve directed reachability. -/
theorem solution : ¬ AtlasA.Stream.TCS6556 :=
  Reach285.not_TCS6556_of_v7Root Reach285.v7Root
