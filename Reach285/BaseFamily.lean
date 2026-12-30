import Reach285.RoundBudget
import Reach285.BaseSamples

/-! Put the previously proved five-layer base case in the common input
family framework. The latent and raw laws below are precisely the ones
from the base case, only reassociated. -/
namespace Reach285.Base
noncomputable section
open Reweight Matching OutputGap JointInfo Proc

abbrev RawLeft (d : Nat) := Config (d+1) × MatrixIn (d+1)
abbrev RawRight (d : Nat) := Config (d+1)
abbrev RawContext (d : Nat) := Site (d+1) × Config (d+1)

def familyLeft (d : Nat) (z : Bool) (t : RawContext d) : RawLeft d → ℝ :=
  push (fun w : MatrixIn (d+1) × Config (d+1) =>
    (visibleA t.1 t.2 w.2,setEntry t.1 z w.1))
    (fun w => matrixPrior (d+1) w.1 * prior (d+1) w.2)

def familyRight (d : Nat) (t : RawContext d) : RawRight d → ℝ :=
  push (visibleB t.1 t.2) (prior (d+1))

/-- Exactly the previous full latent law, with independent conditional
local inputs. The equivalence of raw joint laws is proved below. -/
def family (d : Nat) : InputFamily (RawContext d) (RawLeft d) (RawRight d) where
  latent t := FiveLayers.location d t.1 * prior (d+1) t.2
  left := familyLeft d
  right _ := familyRight d
  latent_law := product_law (FiveLayers.location_law d) (prior_law _)
  left_law _z _t := push_isLaw _ (product_law (matrixPrior_law _) (prior_law _))
  right_law _z _t := push_isLaw _ (prior_law _)

variable {d : Nat} {R : Type}

/-- After fixing the marks, the independent sampling in the input family
is the original sampling, not a modification of the zero or one law. -/
theorem family_raw_eq (c : Ctx R d) (m : Config (d+1)) (z : Bool)
    (a : RawLeft d) (b : RawRight d) :
    (family d).raw z (c.2,m) (a,b) = rawFullLaw c m z (a.1,a.2,b) := by
  classical
  rw [← rawFullLaw_expect]
  change familyLeft d z (c.2,m) a * familyRight d (c.2,m) b = _
  unfold familyLeft familyRight
  rw [push, push, Finset.sum_filter, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  conv_rhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hL (x : Config (d+1)) :
      (if (visibleA c.2 m x,setEntry c.2 z v) = a then matrixPrior (d+1) v * prior (d+1) x else 0) =
      matrixPrior (d+1) v * (prior (d+1) x * (if (visibleA c.2 m x,setEntry c.2 z v) = a then 1 else 0)) := by
    split <;> simp_all
  have hR (x : Config (d+1)) :
      (if visibleB c.2 m x = b then prior (d+1) x else 0) =
      prior (d+1) x * (if visibleB c.2 m x = b then 1 else 0) := by
    split <;> simp_all
  have hM (x : Config (d+1)) :
      prior (d+1) x * (matrixPrior (d+1) v *
        (if (visibleA c.2 m x,setEntry c.2 z v,visibleB c.2 m x) = (a.1,a.2,b) then 1 else 0)) =
      matrixPrior (d+1) v * (prior (d+1) x *
        (if (visibleA c.2 m x,setEntry c.2 z v,visibleB c.2 m x) = (a.1,a.2,b) then 1 else 0)) :=
    mul_left_comm _ _ _
  simp only [hL,hR,hM,← Finset.mul_sum,mul_assoc]
  apply congrArg (matrixPrior (d+1) v * ·)
  have h := marked_independent m
    (fun x => if (put c.2.1 c.2.2 (true,true) x,setEntry c.2 z v) = a then (1:ℝ) else 0)
    (fun x => if put c.2.1 c.2.2 (true,true) x = b then (1:ℝ) else 0)
  change (∑ x, prior (d+1) x * ((if (visibleA c.2 m x,setEntry c.2 z v) = a then 1 else 0) *
    (if visibleB c.2 m x = b then 1 else 0))) =
      (∑ x, prior (d+1) x * (if (visibleA c.2 m x,setEntry c.2 z v) = a then 1 else 0)) *
      (∑ x, prior (d+1) x * (if visibleB c.2 m x = b then 1 else 0)) at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases ha : (visibleA c.2 m x,setEntry c.2 z v) = a <;>
    by_cases hb : visibleB c.2 m x = b
  all_goals
    simp_all [Prod.ext_iff]

/-- Reassociation of the local raw data into the old three components. -/
def rawEquiv (d : Nat) : RawLeft d × RawRight d ≃ Raw d :=
  Equiv.prodAssoc _ _ _

theorem family_raw_push (c : Ctx R d) (m : Config (d+1)) (z : Bool) :
    (family d).raw z (c.2,m) = push (rawEquiv d).symm (rawFullLaw c m z) := by
  classical
  funext ⟨a,b⟩
  rw [family_raw_eq]
  unfold push
  rw [Finset.sum_filter]
  have he (u : Raw d) : (rawEquiv d).symm u = (a,b) ↔ u = (a.1,a.2,b) :=
    ((rawEquiv d).symm.eq_symm_apply).symm
  simp_rw [he]
  simp

variable {X Z P A B T : Type} [Fintype X] [Fintype Z]
  [Fintype R] [Fintype P] [Fintype A] [Fintype B] [Fintype T]

/-- Old one-round private kernels and transcript for the generic final
simultaneous round. -/
def oldProc (κ : LocalKernels R (RawLeft d) (RawRight d) X Z)
    (p : R → X → Z → P) (a : R → P → X → A) (b : R → P → Z → B)
    (hp : ∀ r, Rectangular (p r)) : Proc d R X Z P A B where
  f r x m := κ.f r (x,m)
  g := κ.g
  pre := p
  sendA := a
  sendB := b
  f_law r x m := κ.f_law r (x,m)
  g_law := κ.g_law
  rectangle := hp

variable (κ : LocalKernels R (RawLeft d) (RawRight d) X Z)
    (p : R → X → Z → P) (a : R → P → X → A) (b : R → P → Z → B)
    (hp : ∀ r, Rectangular (p r))

def contextReorder (R : Type) (d : Nat) : (RawContext d × R) ≃ (Ctx R d × Config (d+1)) where
  toFun u := ((u.2,u.1.1),u.1.2)
  invFun u := ((u.1.2,u.2),u.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

/- The two conditional laws coincide, with every original raw bit and
all marks retained. -/
omit [Fintype R] [Fintype P] [Fintype A] [Fintype B] [Fintype T] in
theorem family_mixture (q : R → X → Z → T) (c : Ctx R d) (m : Config (d+1)) (z : Bool) :
    mixture ((family d).raw z (c.2,m)) (κ.run q c.1) =
      mixture (rawFullLaw c m z) ((oldProc κ p a b hp).rawRun q c.1) := by
  classical
  funext y
  rw [family_raw_push c m z]
  unfold mixture
  rw [push_expect]
  rfl

omit [Fintype R] [Fintype P] [Fintype A] [Fintype B] in
theorem family_info (q : R → X → Z → T) (c : Ctx R d) (m : Config (d+1)) :
    infoBits ((family d).raw false (c.2,m)) (κ.run q c.1) =
      infoBits (rawFullLaw c m false) ((oldProc κ p a b hp).rawRun q c.1) := by
  classical
  rw [family_raw_push c m false,infoBits_push]
  rfl

omit [Fintype P] [Fintype A] [Fintype B] in
theorem family_budget (ν : R → ℝ) (q : R → X → Z → T) :
    (family d).budget κ ν q = (oldProc κ p a b hp).fullMarksBudget ν q := by
  unfold InputFamily.budget condInfoBits Proc.fullMarksBudget
  rw [← Equiv.sum_comp (contextReorder R d).symm]
  simp only [Fintype.sum_prod_type (α₁ := Ctx R d) (α₂ := Config (d+1)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => ?_
  change ((FiveLayers.location d c.2 * prior (d+1) m) * ν c.1) *
      infoBits ((family d).raw false (c.2,m)) (κ.run q c.1) = _
  rw [family_info κ p a b hp]
  unfold ctxLaw
  ring

omit [Fintype P] [Fintype A] [Fintype B] in
theorem family_tv (ν : R → ℝ) (hν : IsLaw ν) (q : R → X → Z → T) :
    tv ((family d).obs κ ν q false) ((family d).obs κ ν q true) =
      ∑ c : Ctx R d, ctxLaw ν c * (∑ m, prior (d+1) m *
        tv (mixture (rawFullLaw c m false) ((oldProc κ p a b hp).rawRun q c.1))
          (mixture (rawFullLaw c m true) ((oldProc κ p a b hp).rawRun q c.1))) := by
  rw [(family d).obs_tv κ ν hν,← Equiv.sum_comp (contextReorder R d).symm]
  simp only [Fintype.sum_prod_type (α₁ := Ctx R d) (α₂ := Config (d+1)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun m _ => ?_
  change ((FiveLayers.location d c.2 * prior (d+1) m) * ν c.1) *
    tv (mixture ((family d).raw false (c.2,m)) (κ.run q c.1))
       (mixture ((family d).raw true (c.2,m)) (κ.run q c.1)) = _
  rw [family_mixture κ p a b hp,family_mixture κ p a b hp]
  unfold ctxLaw
  ring

/-- Lemma 2 in the common Hlast interface. -/
theorem lemma2_Hlast {d : Nat} (hd : 2 ≤ d) (L S : ℝ) :
    Hlast (family d) L S (30 * (Real.sqrt (L/d) + Real.sqrt S/d + 1/Real.sqrt d)) := by
  classical
  intro R X Z P A B _ _ _ _ _ _ ν κ p a b hν hp
  dsimp only
  intro hL hS
  let π := oldProc κ p a b hp
  let e : ((P × A) × B) ≃ P × A × B := Equiv.prodAssoc _ _ _
  have he : (fun r x z => e (π.full r x z)) =
      fun r x z => (p r x z,a r (p r x z) x,b r (p r x z) z) := rfl
  have hL' : π.fullMarksBudget ν π.pre ≤ L := by
    rw [← family_budget κ p a b hp]
    exact hL
  have hS' : π.fullMarksBudget ν π.full ≤ S := by
    rw [← family_budget κ p a b hp,← (family d).budget_equiv κ e ν π.full,he]
    exact hS
  rw [← he,(family d).obs_tv_equiv κ, family_tv κ p a b hp ν hν]
  exact π.lemma2_conditional hd hν hL' hS'

/-- Leaf use with all earlier simultaneous rounds and the last bounded
dialogue moved into the arbitrary prefix (v7 p.17). -/
theorem lemma2_Hu_leaf {d : Nat} (hd : 2 ≤ d) (u i : Nat) (M : Nat → ℝ) :
    Hu (family d) u (i+1) M
      (30 * (Real.sqrt ((M i + u)/d) + Real.sqrt (M (i+1))/d + 1/Real.sqrt d)) :=
  Hu_of_Hlast (lemma2_Hlast hd (M i + u) (M (i+1)))

end
end Reach285.Base
