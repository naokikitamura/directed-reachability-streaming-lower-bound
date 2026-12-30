import Reach285.LogicalSuccess

/-! Logical support of the raw distributions, independently of the
soundness of the physical quotient. This also exposes the unique true
selector group required in the proof of Lemma 7. -/
namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA Reweight Matching
open scoped Classical BigOperators
variable {G : Type} {t : Nat}

theorem public_left {n : Nat} (a : FiveLayers.Left n) (x y : BasePadded.Node n)
    (h : BasePadded.publicArc x y = true) : BasePadded.leftArc a x y = true := by
  rcases x with x|i <;> rcases y with y|j
  · cases x <;> cases y <;> simp [BasePadded.publicArc] at h
  all_goals exact h

theorem leaf_arc (n : Nat) (a : RawLeaf true n) (b : RawLeaf false n) (x y : BasePadded.Node n) :
    logicalArc (G := G) (t := t) (.leaf n) a b x y ↔
      (BasePadded.leftArc (leftView a.1 a.2) x y || BasePadded.rightArc (rightView b) x y) = true := by
  rw [Bool.or_eq_true_iff]
  constructor
  · rintro (h|h|h)
    · cases h with
      | leaf h => exact Or.inl (public_left _ _ _ h)
    · cases h with
      | leaf a h => exact Or.inl (by simp [leafInputArc] at h; exact h.1)
    · cases h with
      | leaf b h => exact Or.inr h
  · rintro (h|h)
    · cases hp : BasePadded.publicArc x y
      · exact Or.inr (Or.inl (Private.leaf a (by simp [leafInputArc,h,hp])))
      · exact Or.inl (Public.leaf hp)
    · exact Or.inr (Or.inr (Private.leaf b h))

theorem success_leaf (n : Nat) (a : RawLeaf true n) (b : RawLeaf false n) :
    Success (G := G) (t := t) (.leaf n) a b ↔
      reachable (BasePadded.graph (leftView a.1 a.2) (rightView b))
        (BasePadded.label n BasePadded.src) (BasePadded.label n BasePadded.dst) := by
  rw [reachable_rtc]
  constructor
  · intro h
    exact h.lift (BasePadded.label n) (fun x y he => by
      change BasePadded.graph (leftView a.1 a.2) (rightView b) (BasePadded.label n x) (BasePadded.label n y) = true
      rw [BasePadded.graph_on]
      exact (leaf_arc (G := G) (t := t) n a b x y).mp he)
  · intro h
    have he := h.lift (BasePadded.label n).symm (fun x y he => by
      apply (leaf_arc (G := G) (t := t) n a b _ _).mpr
      rwa [← BasePadded.graph_on,Equiv.apply_symm_apply,Equiv.apply_symm_apply])
    simpa [Function.onFun,Success,start,finish] using he

theorem base_raw_success (d : Nat) (z : Bool) (θ : Base.RawContext d) (a : Base.RawLeft d) (b : Base.RawRight d)
    (h : 0 < (Base.family d).raw z θ (a,b)) :
    Success (G := G) (t := t) (.leaf (d+1)) a b ↔ z = true := by
  let c : Base.Ctx Unit d := ((),θ.1)
  have he := Base.family_raw_eq c θ.2 z a b
  rw [he] at h
  unfold Base.Proc.rawFullLaw OutputGap.push at h
  have hn (w : MatrixIn (d+1) × Matching.Config (d+1)) :
      0 ≤ matrixPrior (d+1) w.1 * prior (d+1) w.2 :=
    mul_nonneg ((matrixPrior_law _).nonneg _) ((prior_law _).nonneg _)
  obtain ⟨w,hw,_⟩ := (Finset.sum_pos_iff_of_nonneg (fun w _ => hn w)).mp h
  have hw' := (Finset.mem_filter.mp hw).2
  have hraw := Base.rawFive_assemble θ.1 θ.2 w.2 w.1 z
  have hv := Base.rawFive_views θ.1 z (assemble θ.2 w.2 (matrixFlip w.1))
  change (visibleA θ.1 θ.2 w.2,setEntry θ.1 z w.1,visibleB θ.1 θ.2 w.2) = (a.1,a.2,b) at hw'
  rw [hraw,hw'] at hv
  apply (success_leaf (G := G) (t := t) _ a b).trans
  change leftView a.1 a.2 = _ ∧ rightView b = _ at hv
  rw [hv.1,hv.2]
  exact BasePadded.reachable_iff θ.1 z _

/-- A uniform recursive predicate containing exactly the selector-group
condition used by Lemma 7. We do not assume physical correctness here. -/
def Admissible : (s : Shape) → Raw G t true s → Raw G t false s → Prop
  | .leaf _,_,_ => True
  | .fork A B,a,b =>
    (∀ g k, Admissible A (a.1 (g,k)) (b.1 (g,k))) ∧
    (∀ g k, Admissible B (a.2 (g,k)) (b.2 (g,k))) ∧
    ∃ g₀, ∀ g, (∃ k, Success A (a.1 (g,k)) (b.1 (g,k))) ↔ g = g₀

/-- This shape uses the same d parameter as the communication base case:
the actual five-layer group count is d+1. -/
inductive InputTree where
  | leaf (d : Nat)
  | fork (A B : InputTree)

def InputTree.shape : InputTree → Shape
  | .leaf d => .leaf (d+1)
  | .fork A B => .fork A.shape B.shape

instance rawLeafFinite (b : Bool) (n : Nat) : Fintype (RawLeaf b n) := by
  cases b
  · exact inferInstanceAs (Fintype (Matching.Config n))
  · exact inferInstanceAs (Fintype (Matching.Config n × MatrixIn n))

instance rawFinite (G : Type) [Fintype G] (t : Nat) (b : Bool) (s : Shape) :
    Fintype (Raw G t b s) := by
  induction s with
  | leaf n => exact rawLeafFinite b n
  | fork A B ia ib =>
    letI : Fintype (Raw G t b A) := ia
    letI : Fintype (Raw G t b B) := ib
    exact inferInstanceAs (Fintype (((G × Fin t) → Raw G t b A) × ((G × Fin t) → Raw G t b B)))

abbrev Mark (G : Type) (t : Nat) : InputTree → Type
  | .leaf d => Base.RawContext d
  | .fork A B => SelectFamily.Latent G (Fin t) (Fin t × (Fin t → Mark G t A)) (Mark G t B)

instance markFinite (G : Type) [Fintype G] (t : Nat) (s : InputTree) : Fintype (Mark G t s) := by
  induction s with
  | leaf d => exact inferInstanceAs (Fintype (Base.RawContext d))
  | fork A B ia ib =>
    letI : Fintype (Mark G t A) := ia
    letI : Fintype (Mark G t B) := ib
    exact inferInstanceAs (Fintype (SelectFamily.Latent G (Fin t)
      (Fin t × (Fin t → Mark G t A)) (Mark G t B)))

def flatten {G U V : Type} (t : Nat) :
    ((G → Fin t → U) × (G × Fin t → V)) ≃ ((G × Fin t → U) × (G × Fin t → V)) where
  toFun x := (fun k => x.1 k.1 k.2,x.2)
  invFun x := (fun g k => x.1 (g,k),x.2)
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨a,b⟩; rfl

def relabelFamily {Θ I J I' J' : Type} [Fintype Θ] [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
    (D : InputFamily Θ I J) (e : I ≃ I') (f : J ≃ J') : InputFamily Θ I' J' where
  latent := D.latent
  left z θ a := D.left z θ (e.symm a)
  right z θ b := D.right z θ (f.symm b)
  latent_law := D.latent_law
  left_law z θ := ⟨fun _ => (D.left_law z θ).nonneg _,by
    rw [Equiv.sum_comp e.symm]; exact (D.left_law z θ).mass⟩
  right_law z θ := ⟨fun _ => (D.right_law z θ).nonneg _,by
    rw [Equiv.sum_comp f.symm]; exact (D.right_law z θ).mass⟩

set_option maxHeartbeats 2000000
/-- The same family as Lemmas 2–4: at each fork apply Lemma 4 to the
selector A candidates, then Lemma 3 to A and B. Reassociate only the
curried selector arrays; in particular there is no extra copy of A. -/
def inputFamily [Fintype G] (hg : 0 < Fintype.card G) (ht : 0 < t) :
    (s : InputTree) → InputFamily (Mark G t s) (Raw G t true s.shape) (Raw G t false s.shape)
  | .leaf d => Base.family d
  | .fork A B =>
    relabelFamily (SelectFamily.family (OrFamily.family (inputFamily hg ht A) (by simpa using ht))
      (inputFamily hg ht B) hg (by simpa using ht)) (flatten t) (flatten t)

theorem prodMass_pos_factor {I X : Type} [Fintype I] (μ : I → X → ℝ) (x : I → X)
    (hn : ∀ i, 0 ≤ μ i (x i)) (h : 0 < Independent.prodMass μ x) (i : I) :
    0 < μ i (x i) := by
  by_contra! he
  have hz : μ i (x i) = 0 := le_antisymm he (hn i)
  have he' : Independent.prodMass μ x = 0 := by
    unfold Independent.prodMass
    exact Finset.prod_eq_zero (Finset.mem_univ i) hz
  linarith


variable [Fintype G] (hg : 0 < Fintype.card G) (ht : 0 < t)

/-- Positive mass in the parent's actual recursive family implies
positive mass for every child in its assigned zero/one experiment. -/
theorem fork_raw_support (A B : InputTree) (z : Bool) (θ : Mark G t (.fork A B))
    (a : Raw G t true (InputTree.fork A B).shape) (b : Raw G t false (InputTree.fork A B).shape)
    (h : 0 < (inputFamily hg ht (.fork A B)).raw z θ (a,b)) :
    (∀ g k, 0 < (inputFamily hg ht A).raw
      (OrFamily.active (θ.2.1 g).1 k (SelectFamily.selector θ.1.1 g))
      ((θ.2.1 g).2 k) (a.1 (g,k),b.1 (g,k))) ∧
    (∀ g k, 0 < (inputFamily hg ht B).raw (OrFamily.active θ.1 (g,k) z)
      (θ.2.2 (g,k)) (a.2 (g,k),b.2 (g,k))) := by
  let ht' : 0 < Fintype.card (Fin t) := by simpa using ht
  let D := inputFamily hg ht A
  let E := inputFamily hg ht B
  let O := OrFamily.family D ht'
  let qB : G × Fin t → Raw G t true B.shape × Raw G t false B.shape :=
    fun k => (a.2 k,b.2 k)
  let qA : G → (Fin t → Raw G t true A.shape) × (Fin t → Raw G t false A.shape) :=
    fun g => (fun k => a.1 (g,k),fun k => b.1 (g,k))
  have he := SelectFamily.raw_relabel O E hg ht' θ z (qB,qA)
  change 0 < (SelectFamily.family O E hg ht').raw z θ
    (SelectFamily.rawEquiv G (Fin t) _ _ _ _ (qB,qA)) at h
  rw [he] at h
  have hBnon (k : G × Fin t) : 0 ≤ SelectFamily.bLaws E θ.2.2 z θ.1 k (qB k) :=
    (E.raw_law _ _).nonneg _
  have hAnon (g : G) : 0 ≤ SelectFamily.aLaws O θ.1.1 θ.2.1 g (qA g) :=
    (O.raw_law _ _).nonneg _
  have hBn : 0 ≤ Independent.prodMass (SelectFamily.bLaws E θ.2.2 z θ.1) qB :=
    Finset.prod_nonneg fun i _ => hBnon i
  have hAn : 0 ≤ Independent.prodMass (SelectFamily.aLaws O θ.1.1 θ.2.1) qA :=
    Finset.prod_nonneg fun i _ => hAnon i
  obtain ⟨hBp,hAp⟩ : 0 < Independent.prodMass (SelectFamily.bLaws E θ.2.2 z θ.1) qB ∧
    0 < Independent.prodMass (SelectFamily.aLaws O θ.1.1 θ.2.1) qA := by
    rcases mul_pos_iff.mp h with h|h
    · exact h
    · linarith [h.1]
  constructor
  · intro g k
    have ha := prodMass_pos_factor _ _ hAnon hAp g
    change 0 < O.raw (SelectFamily.selector θ.1.1 g) (θ.2.1 g)
      (ChildSampling.arrayEquiv (Fin t) _ _ (fun i => (a.1 (g,i),b.1 (g,i)))) at ha
    rw [OrFamily.raw_relabel D ht'] at ha
    exact prodMass_pos_factor _ _ (fun i => (D.raw_law _ _).nonneg _) ha k
  · intro g k
    exact prodMass_pos_factor _ _ hBnon hBp (g,k)

/-- The exact support facts needed by the converse of Lemma 7.
This uses the same latent/raw laws as the communication induction,
not a separately postulated distribution. -/
theorem input_support (s : InputTree) (z : Bool) (θ : Mark G t s)
    (a : Raw G t true s.shape) (b : Raw G t false s.shape)
    (h : 0 < (inputFamily hg ht s).raw z θ (a,b)) :
    Admissible s.shape a b ∧ (Success s.shape a b ↔ z = true) := by
  induction s generalizing z with
  | leaf d => exact ⟨True.intro,base_raw_success d z θ a b h⟩
  | fork A B ia ib =>
    obtain ⟨ha,hb⟩ := fork_raw_support hg ht A B z θ a b h
    have hA (g : G) (k : Fin t) :=
      ia _ ((θ.2.1 g).2 k) (a.1 (g,k)) (b.1 (g,k)) (ha g k)
    have hB (g : G) (k : Fin t) :=
      ib _ (θ.2.2 (g,k)) (a.2 (g,k)) (b.2 (g,k)) (hb g k)
    have hgroup (g : G) : (∃ k, Success A.shape (a.1 (g,k)) (b.1 (g,k))) ↔ g = θ.1.1 := by
      constructor
      · rintro ⟨k,hk⟩
        have he := (hA g k).2.mp hk
        unfold OrFamily.active SelectFamily.selector at he
        split at he
        · simpa using he
        · contradiction
      · intro he
        subst g
        exact ⟨(θ.2.1 θ.1.1).1,(hA θ.1.1 (θ.2.1 θ.1.1).1).2.mpr
          (by simp [OrFamily.active,SelectFamily.selector])⟩
    refine ⟨⟨fun g k => (hA g k).1,fun g k => (hB g k).1,θ.1.1,hgroup⟩,?_⟩
    constructor
    · rintro ⟨g,k,l,hk,hl⟩
      have he := (hB g l).2.mp hl
      unfold OrFamily.active at he
      split at he
      · exact he
      · contradiction
    · intro hz
      obtain ⟨k,hk⟩ := (hgroup θ.1.1).mpr rfl
      exact ⟨θ.1.1,k,θ.1.2,hk,(hB θ.1.1 θ.1.2).2.mpr (by simp [OrFamily.active,hz])⟩

end
end Reach285.RecGraph
