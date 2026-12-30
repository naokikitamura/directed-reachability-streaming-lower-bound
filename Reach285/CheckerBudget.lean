import Reach285.CheckerEmbedding

/-! Connect the genuine checker simulator to the early information budget.
The independent comparison group replaces the parent's uniform true group;
an unused candidate label contributes exactly unit mass. -/
namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap SelectFamily CheckerEmbedding
namespace CheckerBudget
set_option synthInstance.maxSize 4096

variable {G H S L I J U V R X Z T : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype R] [Fintype X] [Fintype Z] [Fintype T]

def parentArrange (G H S L R : Type) :
    Latent G H S L × R ≃ H × CheckerEmbedding.Context G H S L R where
  toFun t := (t.1.1.2,(t.1.1.1,(t.1.2.1,(t.1.2.2,t.2))))
  invFun t := (((t.2.1,t.1),(t.2.2.1,t.2.2.2.1)),t.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem parent_mass (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H) (ν : R → ℝ)
    (t : Latent G H S L × R) :
    (family A B hg hh).context ν t =
      uniform H (parentArrange G H S L R t).1 * weight A B ν (parentArrange G H S L R t).2 := by
  change (uniform G t.1.1.1 * uniform H t.1.1.2) *
    (prodMass (fun _ => A.latent) t.1.2.1 * prodMass (fun _ => B.latent) t.1.2.2) * ν t.2 =
    uniform H t.1.1.2 * (uniform G t.1.1.1 * (prodMass (fun _ => A.latent) t.1.2.1 *
      (prodMass (fun _ => B.latent) t.1.2.2 * ν t.2)))
  ring

def plain (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (v : CheckerEmbedding.Context G H S L R)
    (q : (G × H → U × V) × (G → I × J)) : T → ℝ :=
  κ.run p v.2.2.2 (rawEquiv G H I J U V q)

def comparison (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (v : CheckerEmbedding.Context G H S L R)
    (q : G × H → U × V) : T → ℝ :=
  mixture (prodMass (aLaws A v.1 v.2.1)) (fun y => plain κ p v (q,y))

theorem comparison_law (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (v : CheckerEmbedding.Context G H S L R) (q : G × H → U × V) :
    IsLaw (comparison A κ p v q) :=
  (prodLaw (fun j => A.raw_law (selector v.1 j) (v.2.1 j))).mix (fun _ => κ.run_law ..)

theorem parent_budget_eq (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (p : R → X → Z → T) :
    (family A B hg hh).budget κ ν p =
      condInfoBits (weight A B ν) (fun v q => prodMass (bZero B v.2.2.1) q.1 *
        prodMass (aLaws A v.1 v.2.1) q.2) (plain κ p) := by
  rw [SelectFamily.parent_budget A B hg hh κ ν p]
  unfold condInfoBits
  let f := fun v : CheckerEmbedding.Context G H S L R => weight A B ν v *
    infoBits (fun q => prodMass (bZero B v.2.2.1) q.1 * prodMass (aLaws A v.1 v.2.1) q.2)
      (plain κ p v)
  calc
    _ = ∑ t : Latent G H S L × R, uniform H (parentArrange G H S L R t).1 *
      f (parentArrange G H S L R t).2 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [parent_mass A B hg hh ν t]
      change uniform H t.1.1.2 * weight A B ν (parentArrange G H S L R t).2 *
        infoBits _ _ = _
      rw [mul_assoc]
      rfl
    _ = ∑ t : H × CheckerEmbedding.Context G H S L R, uniform H t.1 * f t.2 :=
      Equiv.sum_comp (parentArrange G H S L R) (fun t => uniform H t.1 * f t.2)
    _ = _ := by
      simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,(uniform_law hh).mass,one_mul]
      rfl

theorem comparison_budget (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (p : R → X → Z → T) :
    condInfoBits (weight A B ν) (fun v => prodMass (bZero B v.2.2.1)) (comparison A κ p) ≤
      (family A B hg hh).budget κ ν p := by
  rw [parent_budget_eq A B hg hh κ ν p]
  exact SelectBudget.marginal_budget (weight A B ν) (fun v => prodMass (bZero B v.2.2.1))
    (fun v => prodMass (aLaws A v.1 v.2.1)) (plain κ p) (weight_law (H := H) A B hν hg).nonneg
    (fun v => prodLaw (fun k => B.raw_law false (v.2.2.1 k)))
    (fun v => prodLaw (fun j => A.raw_law (selector v.1 j) (v.2.1 j)))
    (fun v q => κ.run_law ..)

section Actual
open ChangeProtocol
variable {P C D E : Type} [Fintype P] [Fintype C] [Fintype D] [Fintype E]
  [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq D] [DecidableEq E]

/-- Equation (2), first line, for the actual corrected B protocol. The
added journal is blank at every one of these prefixes, including c. -/
theorem early_budget {N c i : Nat} (hi : i ≤ c) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E) :
    B.budget (corrected N c A B κ π) (seedLaw B (extraLaw A ν)) ((correctedRounds N c π pad).trace i) ≤
      (family A B hg hh).budget κ ν (π.trace i) / Fintype.card (G × H) := by
  classical
  let K := fun (v : CheckerEmbedding.Context G H S L R) q => push (liftHistory c (blank N)) (comparison A κ (π.trace i) v q)
  have he (t : L × CheckSeed G H S L R) (q : G × H → U × V) :
      (correctedCentral N c A κ π).run ((correctedRounds N c π pad).trace i) t.2 (arrayEquiv _ _ _ q) =
        K (fullEquiv G H S L R t).2 q := by
    rw [CheckerEmbedding.early hi A κ π pad t.2 q,
      central_run A fakeGroup κ (π.trace i) (π.prefix_rect i) t.2 q]
    rfl
  have hL (v : CheckerEmbedding.Context G H S L R) (q : G × H → U × V) : IsLaw (K v q) :=
    push_isLaw _ (comparison_law A κ (π.trace i) v q)
  have hb := budget_le_all A B (correctedCentral N c A κ π) ((correctedRounds N c π pad).trace i)
    ((correctedRounds N c π pad).prefix_rect i) ν hν hg K he hL
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (comparison_budget A B hg hh κ ν hν (π.trace i))
  unfold condInfoBits
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_
    ((weight_law (H := H) A B hν hg).nonneg v)
  exact infoBits_push_output_le (liftHistory c (blank N))
    (prodLaw (fun k => B.raw_law false (v.2.2.1 k))) (comparison_law A κ (π.trace i) v)

end Actual
end CheckerBudget
end
end Reach285
