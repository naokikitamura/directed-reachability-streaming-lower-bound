import Reach285.EmbedBudget
import Reach285.RecursiveSamples

/-! Connect the output of the actual finite graph generator to the
alternating transcript law. The positive-support restriction of the
official samples does not alter expectations; zero-mass input triples
have no effect. -/
namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA AtlasA.Stream OutputGap Deterministic

variable {H t : Nat} (hh : 0 < H) (S : Fibres 128 H t) (T : InputTree)
    (n : Nat) (hf : Fits H T.shape n) (ht : 0 < t)

def aliceInput (x : Raw (Dir H) t true T.shape) : Bits :=
  edgeBits (aliceEdges hh S T.shape n hf x)

def bobInput (x : Raw (Dir H) t false T.shape) : Bits :=
  edgeBits (bobEdges hh S T.shape n hf x)

theorem graph_traceLaw {B W : Nat} (π : Alternating B W) (q : Nat) (z : Bool) :
    (graphSamples hh S T n hf ht z).traceLaw π q =
      AltEmbed.familyTrace (D hh T ht) π q (aliceInput hh S T n hf) (bobInput hh S T n hf) z := by
  funext y
  rw [Samples.traceLaw,law_unit]
  exact graphSamples_expectation hh S T n hf ht z
    (fun x => atom (π.trace q (aliceInput hh S T n hf x.2.1)
      (bobInput hh S T n hf x.2.2)) y)

theorem graph_hardPair {rounds bits : Nat} {M : Nat → ℝ}
    (h : Hu (D hh T ht) 0 rounds M (1/6)) (hzero : 0 ≤ M 0)
    (hbits : ∀ i, 0 < i → i ≤ rounds → (bits:ℝ) ≤ M i) :
    HardPair (graphSamples hh S T n hf ht false)
      (graphSamples hh S T n hf ht true) rounds bits := by
  intro B W q π hr hw
  rw [graph_traceLaw,graph_traceLaw]
  exact AltEmbed.alternating_bound _ _ _ _ _ h hr hzero
    (fun i hi hir => (Nat.cast_le.mpr hw).trans (hbits i hi hir))

end
end Reach285.RecGraph
