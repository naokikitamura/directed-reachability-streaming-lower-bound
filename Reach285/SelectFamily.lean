import Reach285.SelectBudget

/-! Exact parent input family on p.6 (selector A and checker B).
The public seed does not contain the latent group/candidate labels.
A parent decoder only accepts its own two arrays of raw inputs. -/
namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling

namespace SelectFamily
variable {G H S L I J U V R X Z T : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype R] [Fintype X] [Fintype Z] [Fintype T]

abbrev Latent (G H S L : Type) := (G × H) × ((G → S) × (G × H → L))

def selector (g j : G) : Bool := decide (j = g)

omit [Fintype G] in
theorem selector_self (g : G) : selector g g = true := by simp [selector]

omit [Fintype G] in
theorem selector_other {g j : G} (h : j ≠ g) : selector g j = false := by simp [selector,h]

def family (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H) :
    InputFamily (Latent G H S L) ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) where
  latent t := (uniform G t.1.1 * uniform H t.1.2) *
    (prodMass (fun _ => A.latent) t.2.1 * prodMass (fun _ => B.latent) t.2.2)
  left z t x := prodMass (fun j => A.left (selector t.1.1 j) (t.2.1 j)) x.1 *
    prodMass (fun k => B.left (OrFamily.active t.1 k z) (t.2.2 k)) x.2
  right z t x := prodMass (fun j => A.right (selector t.1.1 j) (t.2.1 j)) x.1 *
    prodMass (fun k => B.right (OrFamily.active t.1 k z) (t.2.2 k)) x.2
  latent_law := product_law (product_law (uniform_law hg) (uniform_law hh))
    (product_law (prodLaw (fun _ => A.latent_law)) (prodLaw (fun _ => B.latent_law)))
  left_law _z _t := product_law (prodLaw (fun _ => A.left_law _ _))
    (prodLaw (fun _ => B.left_law _ _))
  right_law _z _t := product_law (prodLaw (fun _ => A.right_law _ _))
    (prodLaw (fun _ => B.right_law _ _))

def aLaws (A : InputFamily S I J) (g : G) (θ : G → S) (j : G) : I × J → ℝ :=
  A.raw (selector g j) (θ j)

def bLaws (B : InputFamily L U V) (θ : G × H → L) (z : Bool) (k : G × H) (j : G × H) :
    U × V → ℝ := B.raw (OrFamily.active k j z) (θ j)

def bZero (B : InputFamily L U V) (θ : G × H → L) (j : G × H) :=
  B.raw false (θ j)

omit [Fintype G] [Fintype H] in
theorem bLaws_zero (B : InputFamily L U V) (θ : G × H → L) (k : G × H) :
    bLaws B θ false k = bZero B θ := by
  funext j a
  unfold bLaws bZero
  rw [OrFamily.active_zero]

/-- Reorder the raw input as (all B inputs, all A inputs) rather than
(Alice's arrays, Bob's arrays). -/
def rawEquiv (G H I J U V : Type) :
    ((G × H → U × V) × (G → I × J)) ≃
    ((G → I) × (G × H → U)) × ((G → J) × (G × H → V)) where
  toFun q := ((fun j => (q.2 j).1,fun k => (q.1 k).1),
    (fun j => (q.2 j).2,fun k => (q.1 k).2))
  invFun q := (fun k => (q.1.2 k,q.2.2 k),fun j => (q.1.1 j,q.2.1 j))
  left_inv _ := rfl
  right_inv _ := rfl

theorem raw_relabel (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H) (t : Latent G H S L)
    (z : Bool) (q : (G × H → U × V) × (G → I × J)) :
    (family A B hg hh).raw z t (rawEquiv G H I J U V q) =
      prodMass (bLaws B t.2.2 z t.1) q.1 * prodMass (aLaws A t.1.1 t.2.1) q.2 := by
  change (prodMass (fun j => A.left (selector t.1.1 j) (t.2.1 j)) (fun j => (q.2 j).1) *
    prodMass (fun k => B.left (OrFamily.active t.1 k z) (t.2.2 k)) (fun k => (q.1 k).1)) *
    (prodMass (fun j => A.right (selector t.1.1 j) (t.2.1 j)) (fun j => (q.2 j).2) *
    prodMass (fun k => B.right (OrFamily.active t.1 k z) (t.2.2 k)) (fun k => (q.1 k).2)) =
    prodMass (fun k a => B.left (OrFamily.active t.1 k z) (t.2.2 k) a.1 *
      B.right (OrFamily.active t.1 k z) (t.2.2 k) a.2) q.1 *
    prodMass (fun j a => A.left (selector t.1.1 j) (t.2.1 j) a.1 *
      A.right (selector t.1.1 j) (t.2.1 j) a.2) q.2
  rw [prodMass_pairs,prodMass_pairs]
  ring

/-- In the zero experiment neither the checker input nor the parent
raw input depends on the chosen candidate inside the true group. -/
theorem raw_zero_candidate (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (g : G) (x x' : H) (θ : (G → S) × (G × H → L)) :
    (family A B hg hh).raw false ((g,x),θ) =
      (family A B hg hh).raw false ((g,x'),θ) := by
  funext q
  rw [← (rawEquiv G H I J U V).apply_symm_apply q]
  rw [raw_relabel, raw_relabel, bLaws_zero, bLaws_zero]

def channel (κ : LocalKernels R ((G → I) × (G × H → U))
      ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (t : Latent G H S L × R)
    (q : (G × H → U × V) × (G → I × J)) : T → ℝ :=
  κ.run p t.2 (rawEquiv G H I J U V q)

omit [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H] [Fintype I] [Fintype J]
  [Fintype U] [Fintype V] [Fintype R] [Fintype S] [Fintype L] in
theorem channel_law (κ : LocalKernels R ((G → I) × (G × H → U))
      ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (t : Latent G H S L × R)
    (q : (G × H → U × V) × (G → I × J)) : IsLaw (channel κ p t q) :=
  κ.run_law _ _ _

theorem parent_budget (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (p : R → X → Z → T) :
    (family A B hg hh).budget κ ν p =
      condInfoBits ((family A B hg hh).context ν)
        (fun t q => prodMass (bZero B t.1.2.2) q.1 * prodMass (aLaws A t.1.1.1 t.1.2.1) q.2)
        (channel κ p) := by
  unfold InputFamily.budget condInfoBits
  refine Finset.sum_congr rfl fun t _ => congrArg ((family A B hg hh).context ν t * ·) ?_
  change infoBits ((family A B hg hh).raw false t.1) (κ.run p t.2) = _
  rw [OrFamily.info_relabel (rawEquiv G H I J U V)]
  simp_rw [raw_relabel,bLaws_zero]
  rfl

/-- Exact early direct-sum bound of the parent zero distribution after
mixing all A inputs privately. An additional independent target index
is not part of the channel; the average ranges over all G×H positions. -/
theorem early_budget [DecidableEq U] [DecidableEq V] (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (p : R → X → Z → T) {M : ℝ}
    (hM : (family A B hg hh).budget κ ν p ≤ M) :
    (∑ k : G × H, jointCondInfo (coordinateJoint
      (productJoint ((family A B hg hh).context ν) (fun t => bZero B t.1.2.2)
        (fun t c => mixture (prodMass (aLaws A t.1.1.1 t.1.2.1))
          (fun y => channel κ p t (c,y)))) k)) / Fintype.card (G × H) ≤
      M / Fintype.card (G × H) := by
  classical
  rw [parent_budget] at hM
  exact SelectBudget.early_budget _ _ _ _ ((family A B hg hh).context_law hν).nonneg
    (fun t k => B.raw_law false (t.1.2.2 k))
    (fun t => prodLaw (fun j => A.raw_law (selector t.1.1.1 j) (t.1.2.1 j)))
    (fun t q => channel_law κ p t q) hM

/-- Budget for the A-side switch comparison, with C public in this
experiment only. The already-active index receives zero information
charge, and the denominator remains the full number of groups. -/
theorem selector_budget [DecidableEq I] [DecidableEq J]
    (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (p : R → X → Z → T) {M : ℝ}
    (hM : (family A B hg hh).budget κ ν p ≤ M) :
    (∑ i : G, ∑ t : (Latent G H S L × R) × (G × H → U × V),
      ((family A B hg hh).context ν t.1 * prodMass (bZero B t.1.1.2.2) t.2) *
        (if i = t.1.1.1.1 then 0 else
          infoBits (aLaws A t.1.1.1.1 t.1.1.2.1 i)
            (insertedChannel (aLaws A t.1.1.1.1 t.1.1.2.1)
              (fun y => channel κ p t.1 (t.2,y)) i))) /
      Fintype.card G ≤ M / Fintype.card G := by
  let ν₀ := (family A B hg hh).context ν
  let b := fun t : Latent G H S L × R => prodMass (bZero B t.1.2.2)
  let a := fun t : Latent G H S L × R => aLaws A t.1.1.1 t.1.2.1
  let K := channel (S := S) (L := L) κ p
  have hv := ((family A B hg hh).context_law hν).nonneg
  have hb (t : Latent G H S L × R) : IsLaw (b t) := prodLaw (fun k => B.raw_law false (t.1.2.2 k))
  have ha (t : Latent G H S L × R) (j : G) : IsLaw (a t j) :=
    A.raw_law (selector t.1.1.1 j) (t.1.2.1 j)
  have hk (t : Latent G H S L × R) (q : (G × H → U × V) × (G → I × J)) : IsLaw (K t q) :=
    channel_law κ p t q
  rw [parent_budget] at hM
  apply SelectBudget.except_budget (fun t : (Latent G H S L × R) × (G × H → U × V) => ν₀ t.1 * b t.1 t.2)
    (fun t => a t.1) (fun t y => K t.1 (t.2,y))
    (fun t => mul_nonneg (hv t.1) ((hb t.1).nonneg t.2))
    (fun t j => ha t.1 j) (fun t y => hk t.1 (t.2,y)) (fun t => t.1.1.1.1)
  exact (SelectBudget.revealed_budget ν₀ b (fun t => prodMass (a t)) K hv hb
    (fun t => prodLaw (ha t)) hk).trans hM


end SelectFamily
end
end Reach285
