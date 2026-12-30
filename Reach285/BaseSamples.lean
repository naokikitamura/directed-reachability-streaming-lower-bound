import Reach285.BaseObservation

/-! Connect the concrete information bound to the very same five-layer
graph samples used by the official streaming reduction. -/
namespace Reach285.Base
noncomputable section
open Reweight Matching OutputGap Proc FiveLayers AtlasA AtlasA.Stream
open scoped Classical

variable {d : Nat} {R : Type} [Fintype R] [DecidableEq R]

/-- The analysis mark representation is equivalent to the one already
used by FiveLayers.samples. -/
def latentEquiv (R : Type) (d : Nat) : LatentLabel R d ≃ R × FiveLayers.Latent d where
  toFun t := (t.1.1,t.1.2,fun i => (t.2 i).1,fun i => (t.2 i).2)
  invFun t := ((t.1,t.2.1),fun i => (t.2.2.1 i,t.2.2.2 i))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype R] [DecidableEq R] in
theorem latentEquiv_sample (r : R) (s : FiveLayers.Space d) :
    latentEquiv R d ((r,s.1),marksOf s.2) = (r,FiveLayers.latent s) := rfl

/-- The raw inputs in the bound give exactly the two edge lists of the
existing official Samples construction. -/
theorem sample_raw_views (z : Bool) (s : FiveLayers.Space d) :
    (samples d z).left s =
      arcList (asGraph (leftArc (leftView (rawFive s.1 z s.2).1 (rawFive s.1 z s.2).2.1))) ∧
    (samples d z).right s =
      arcList (asGraph (rightArc (rightView (rawFive s.1 z s.2).2.2))) := by
  rw [(rawFive_views s.1 z s.2).1,(rawFive_views s.1 z s.2).2]
  exact ⟨rfl,rfl⟩

/-- The actual original joint input law, with the full latent variable
and the independent public seed. -/
def inputJoint (ν : R → ℝ) (z : Bool) : LatentLabel R d × Raw d → ℝ :=
  mixture (original (ctxLaw ν)) (fun (s : Ctx R d × Draw d) v =>
    if (s.1,marksOf s.2) = v.1 then (if rawFive s.1.2 z s.2 = v.2 then 1 else 0) else 0)

omit [Fintype R] [DecidableEq R] in
theorem rawFullLaw_expect (c : Ctx R d) (m : Matching.Config (d+1))
    (z : Bool) (w : Raw d) :
    (∑ x, prior (d+1) x * (∑ b, matrixPrior (d+1) b *
      (if (visibleA c.2 m x,setEntry c.2 z b,visibleB c.2 m x) = w then (1:ℝ) else 0))) =
      rawFullLaw c m z w := by
  unfold rawFullLaw push
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : (visibleA c.2 m x,setEntry c.2 z b,visibleB c.2 m x) = w
  · simp [h]
    ring
  · simp [h]

theorem inputJoint_eq (ν : R → ℝ) (z : Bool) :
    inputJoint (d := d) ν z =
      tagged (latentPrior ν) (fun l => rawFullLaw l.1 l.2 z) := by
  funext v
  unfold inputJoint mixture original
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc,← Finset.mul_sum]
  have hs (c : Ctx R d) := fair_split_values (G := d+1)
    (fun w => if (c,marksOf w) = v.1 then (if rawFive c.2 z w = v.2 then (1:ℝ) else 0) else 0)
  simp_rw [hs]
  simp only [marksOf_assemble,rawFive_assemble]
  calc
    _ = ∑ l : LatentLabel R d, if l = v.1 then latentPrior ν l * rawFullLaw l.1 l.2 z v.2 else 0 := by
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : (c,m) = v.1
      · simp only [h,if_true,latentPrior,rawFullLaw_expect,mul_assoc]
      · simp [h]
    _ = _ := by simp [tagged]

variable {X Z Y A B T : Type} [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B] [Fintype T]

namespace Proc
variable (π : Proc d R X Z Y A B)

/-- The joint law on the actual FiveLayers.samples, with the equivalent
paired-array representation of the latent variable and a public seed
independent of it (see latentEquiv_sample). -/
def graphJoint (ν : R → ℝ) (P : R → X → Z → T) (z : Bool) :
    LatentLabel R d × T → ℝ :=
  mixture (fun w : R × FiveLayers.Space d => ν w.1 * (samples d z).μ w.2)
    (fun w v => if ((w.1,w.2.1),marksOf w.2.2) = v.1 then
      π.rawRun P w.1 (rawFive w.2.1 z w.2.2) v.2 else 0)

omit [Fintype Y] [Fintype A] [Fintype B] [Fintype T] in
theorem graphJoint_eq (ν : R → ℝ) (P : R → X → Z → T) (z : Bool) :
    π.graphJoint ν P z = π.originalJoint ν P z := by
  funext v
  unfold graphJoint originalJoint mixture
  rw [← Equiv.sum_comp (Equiv.prodAssoc R (Site (d+1)) (Draw d)) (fun w : R × FiveLayers.Space d =>
    (ν w.1 * (samples d z).μ w.2) *
    (if ((w.1,w.2.1),marksOf w.2.2) = v.1 then π.rawRun P w.1 (rawFive w.2.1 z w.2.2) v.2 else 0))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases w with ⟨⟨r,h⟩,b⟩
  change (ν r * (location d h * fair _ b)) * _ = (ν r * location d h * fair _ b) * _
  have he : (ν r * (location d h * fair _ b)) = ν r * location d h * fair _ b := by ring
  rw [he]
  rfl

/-- Exactly the previously used latent representation, obtained by a
bijective relabeling. -/
def graphJointStandard (ν : R → ℝ) (P : R → X → Z → T) (z : Bool) :
    (R × FiveLayers.Latent d) × T → ℝ :=
  push (fun w : LatentLabel R d × T => (latentEquiv R d w.1,w.2)) (π.graphJoint ν P z)

/-- Lemma 2 for the same Samples and latent map as the graph construction.
The budgets are conditional on all actual marks of the zero input. -/
theorem lemma2_samples [DecidableEq Y] [DecidableEq A] (hd : 2 ≤ d)
    {ν : R → ℝ} (hν : IsLaw ν) {L S : ℝ}
    (hL : π.fullMarksBudget ν π.pre ≤ L) (hS : π.fullMarksBudget ν π.full ≤ S) :
    tv (π.graphJoint ν π.full false) (π.graphJoint ν π.full true) ≤
      30 * (Real.sqrt (L/d) + Real.sqrt S/d + 1/Real.sqrt d) := by
  rw [π.graphJoint_eq ν π.full false,π.graphJoint_eq ν π.full true]
  rw [π.fullMarksBudget_eq] at hL hS
  exact π.lemma2 hd hν hL hS

theorem lemma2_samples_standard [DecidableEq Y] [DecidableEq A] (hd : 2 ≤ d)
    {ν : R → ℝ} (hν : IsLaw ν) {L S : ℝ}
    (hL : π.fullMarksBudget ν π.pre ≤ L) (hS : π.fullMarksBudget ν π.full ≤ S) :
    tv (π.graphJointStandard ν π.full false) (π.graphJointStandard ν π.full true) ≤
      30 * (Real.sqrt (L/d) + Real.sqrt S/d + 1/Real.sqrt d) :=
  (tv_push _ _ _).trans (π.lemma2_samples hd hν hL hS)


end Proc
end

noncomputable section
open OutputGap

/-- v7 p.2--3, H(1,L,S,eps), for the five-layer sample family.
Private randomness and the finite public dialogue are included in Proc.
The full latent variable is retained, but is never a protocol input. -/
def H1 (d : Nat) (L S eps : ℝ) : Prop :=
  ∀ (R X Z Y A B : Type) [Fintype R] [DecidableEq R]
    [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B]
    [DecidableEq Y] [DecidableEq A]
    (π : Proc d R X Z Y A B) (ν : R → ℝ), IsLaw ν →
    π.fullMarksBudget ν π.pre ≤ L → π.fullMarksBudget ν π.full ≤ S →
    tv (π.graphJointStandard ν π.full false) (π.graphJointStandard ν π.full true) ≤ eps

/-- Lemma 2 in the paper, G=d+1. The graphs are exactly
FiveLayers.samples d z (4*(d+1)+2 vertices), whose correctness is already
proved for every sample by FiveLayers.reachable_iff. -/
theorem lemma2_H1 {d : Nat} (hd : 2 ≤ d) (L S : ℝ) :
    H1 d L S (30 * (Real.sqrt (L/d) + Real.sqrt S/d + 1/Real.sqrt d)) := by
  intro R X Z Y A B _ _ _ _ _ _ _ _ _ π ν hν hL hS
  exact π.lemma2_samples_standard hd hν hL hS

end
end Reach285.Base
