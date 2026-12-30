import Reach285.Alternating

/-!
Interface between a finite hard instance and the official streaming statement.
The samples may contain latent information. Only the two local bit strings
are passed to the protocol. The two laws must use the same n, s, t.
-/
namespace Reach285
open AtlasA AtlasA.Stream
noncomputable section
attribute [local instance] Classical.propDecidable

variable {n : Nat} {s t : Fin n} {z : Bool} {M : Machine} {S P : Nat}

abbrev params (s t : Fin n) := natListCode [n, s.val, t.val]

/-- A finite law over valid labelled examples. One can use the positive support
as X. No graph or answer is given to the local maps. -/
structure Samples (s t : Fin n) (z : Bool) where
  X : Type
  [finiteX : Fintype X]
  μ : X → ℝ
  nonneg : ∀ i, 0 ≤ μ i
  mass : ∑ i, μ i = 1
  left : X → List (Fin n × Fin n)
  right : X → List (Fin n × Fin n)
  graph : X → Graph n
  simple : ∀ i v, graph i v v = false
  order : ∀ i, (left i ++ right i).Perm (arcList (graph i))
  correct : ∀ i, reachable (graph i) s t ↔ z = true

attribute [instance] Samples.finiteX

def Samples.alice (D : Samples s t z) (i : D.X) := edgeBits (D.left i)
def Samples.bob (D : Samples s t z) (i : D.X) := edgeBits (D.right i)

/-- The only two consequences of the official guarantees used in the reduction. -/
def SolvesAt (M : Machine) (S P : Nat) (s t : Fin n) : Prop :=
  ∀ (g : Graph n) (es : List (Fin n × Fin n)), (∀ i, g i i = false) →
    es.Perm (arcList g) →
    resource M (params s t) (edgeBits es) S P true ∧
    (2:ℝ)/3 ≤ prob M (params s t) (edgeBits es) (fun y => y = [decide (reachable g s t)])

theorem official_implies_solves (h : TCS6556) :
    ∃ (A : Machine) (C a b : Nat), ∀ (n : Nat) (s t : Fin n), 2 ≤ n → s ≠ t →
      SolvesAt A (C*n*logSize n^a) (C*logSize n^b) s t := by
  obtain ⟨A, C, a, b, hw⟩ := h
  refine ⟨A, C, a, b, ?_⟩
  intro n s t hn hst g es hs he
  have hx := hw n g s t es hn hst hs he
  exact ⟨hx.1, hx.2.2.2⟩

theorem Samples.guarantees (D : Samples s t z) (h : SolvesAt M S P s t) (i : D.X) :
    resource M (params s t) (D.alice i ++ D.bob i) S P true ∧
    (D.alice i ++ D.bob i).length ≤ streamCap n ∧
    (2:ℝ)/3 ≤ prob M (params s t) (D.alice i ++ D.bob i) (fun y => y = [z]) := by
  have hc : decide (reachable (D.graph i) s t) = z := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact D.correct i
  have hw := h (D.graph i) _ (D.simple i) (D.order i)
  rw [hc] at hw
  unfold Samples.alice Samples.bob
  rw [← edgeBits_append]
  exact ⟨hw.1, edgeBits_perm_length_le (D.order i), hw.2⟩

def Samples.experiment (D : Samples s t z) (M : Machine) (S P T : Nat) (i : D.X)
    (w : Table P T) : Record M S P (streamCap n) (params s t) :=
  runTable M S P (streamCap n) (params s t) (D.alice i) (D.bob i) w

/-- The common cutoff is taken over the disjoint union, before observing z. -/
theorem samples_gap (D₀ : Samples s t false) (D₁ : Samples s t true)
    (h : SolvesAt M S P s t) :
    ∃ T, (1:ℝ)/6 < OutputGap.tv (OutputGap.law D₀.μ (D₀.experiment M S P T))
      (OutputGap.law D₁.μ (D₁.experiment M S P T)) := by
  let a := Sum.elim D₀.alice D₁.alice
  let b := Sum.elim D₀.bob D₁.bob
  let f : D₀.X ⊕ D₁.X → Bool := Sum.elim (fun _ => false) (fun _ => true)
  obtain ⟨T, ht⟩ := common_winRate M S P (streamCap n) (params s t) a b f (by
    rintro (i | i)
    · exact D₀.guarantees h i
    · exact D₁.guarantees h i)
  exact ⟨T, OutputGap.tv_gt_sixth D₀.μ D₁.μ _ _ (answer M S P (streamCap n) (params s t))
    D₀.nonneg D₁.nonneg D₀.mass D₁.mass (fun i => ht (.inl i)) (fun i => ht (.inr i))⟩

end
end Reach285
