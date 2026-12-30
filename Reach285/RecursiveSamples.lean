import Reach285.GraphCorrectness

/-! The finite supported examples for the official streaming reduction.
The latent and raw law is exactly the recursive communication family;
the two local edge lists see only their own raw arrays. -/
namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA
open scoped Classical BigOperators
variable {Θ I J : Type} [Fintype Θ] [Fintype I] [Fintype J]

def fullLaw (D : InputFamily Θ I J) (z : Bool) (x : Θ × I × J) : ℝ :=
  D.latent x.1 * D.raw z x.1 x.2

theorem fullLaw_law (D : InputFamily Θ I J) (z : Bool) : IsLaw (fullLaw D z) := by
  constructor
  · intro x
    exact mul_nonneg (D.latent_law.nonneg _) ((D.raw_law _ _).nonneg _)
  · unfold fullLaw
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,(D.raw_law _ _).mass,mul_one,D.latent_law.mass]

theorem support_sum {X : Type} [Fintype X] (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (f : X → ℝ) : (∑ x : {x // 0 < μ x}, μ x.val*f x.val) = ∑ x, μ x*f x := by
  rw [← Finset.sum_subtype (p := fun x => 0 < μ x) (Finset.univ.filter (fun x => 0 < μ x))
    (by simp) (fun x => μ x*f x),Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : 0 < μ x
  · simp [hx]
  · have hz : μ x = 0 := le_antisymm (le_of_not_gt hx) (hμ x)
    simp [hz]

variable {H t : Nat} (hh : 0 < H) (S : Fibres 128 H t) (T : InputTree) (W : Nat)
    (hfit : Fits H T.shape W) (ht : 0 < t)

theorem dirCardPos (hh : 0 < H) : 0 < Fintype.card (Dir H) := by
  change 0 < Fintype.card (Digit 128 H)
  rw [digit_card]; exact pow_pos hh _

def D : InputFamily (Mark (Dir H) t T) (Raw (Dir H) t true T.shape) (Raw (Dir H) t false T.shape) :=
  inputFamily (dirCardPos hh) ht T

abbrev FullInput (H t : Nat) (T : InputTree) :=
  Mark (Dir H) t T × Raw (Dir H) t true T.shape × Raw (Dir H) t false T.shape

abbrev Support (hh : 0 < H) (ht : 0 < t) (T : InputTree) (z : Bool) :=
  {x : FullInput H t T // 0 < fullLaw (D hh T ht) z x}

def graphSamples (z : Bool) :
    Samples (source hh S T.shape W hfit) (sink hh S T.shape W hfit) z where
  X := Support hh ht T z
  μ x := fullLaw (D hh T ht) z x.val
  nonneg x := x.property.le
  mass := by
    have h := support_sum (fullLaw (D hh T ht) z) (fullLaw_law (D hh T ht) z).nonneg (fun _ => 1)
    simp only [mul_one] at h
    exact h.trans (fullLaw_law _ _).mass
  left x := aliceEdges hh S T.shape W hfit x.val.2.1
  right x := bobEdges hh S T.shape W hfit x.val.2.2
  graph x := graph hh S T.shape W hfit x.val.2.1 x.val.2.2
  simple _ := graph_simple hh S T.shape W hfit _ _
  order _ := local_order hh S T.shape W hfit _ _
  correct x := by
    have h := x.property
    have hθ := (D hh T ht).latent_law.nonneg x.val.1
    have hr : 0 < (D hh T ht).raw z x.val.1 x.val.2 := by
      rcases mul_pos_iff.mp h with h|h
      · exact h.2
      · linarith [h.1]
    exact input_graph_correct hh S W T hfit ht z x.val.1 x.val.2.1 x.val.2.2 hr

theorem graphSamples_expectation (z : Bool) (f : FullInput H t T → ℝ) :
    ∑ x : Support hh ht T z, (graphSamples hh S T W hfit ht z).μ x*f x.val =
      ∑ x, fullLaw (D hh T ht) z x*f x :=
  support_sum _ (fullLaw_law _ _).nonneg f

/-! Numerical constants of v7 p.10 and p.17, keeping the huge
powers symbolic. -/

def H0 : Nat := 2^256
theorem H0_pos : 0 < H0 := pow_pos (by decide) _

theorem d0 : d H0 = 2^32768 := by
  unfold d H0
  rw [← pow_mul]

theorem r0 : rn H0 = 2^272 := by
  unfold rn H0
  change 2^16 * 2^256 = 2^272
  rw [← pow_add]

theorem q0 : qn H0 = 2^276 := by
  unfold qn
  rw [r0]
  change 2^4 * 2^272 = 2^276
  rw [← pow_add]

theorem F0 : F H0 = 2^35876 := by
  unfold F
  rw [q0,r0,← pow_mul,← pow_add,← pow_add]


end
end Reach285.RecGraph
