import Reach285.CheckerLate

/-! Compare the true and corrected experiments, retaining only the
acceptance flag and the parent trace in the latter. -/
namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap SelectFamily CheckerEmbedding CheckerBudget CheckerLate
open Correction ChangeProtocol ChangeSampling ChangeLaw

namespace CheckerError
set_option synthInstance.maxSize 4096

variable {G H S L I J U V R X Z P C D E : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype R] [Fintype X] [Fintype Z] [Fintype P] [Fintype C] [Fintype D] [Fintype E]
  [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq D] [DecidableEq E]

abbrev Full (G H S L R : Type) := (G × H) × CheckerEmbedding.Context G H S L R
def fullWeight (A : InputFamily S I J) (B : InputFamily L U V) (ν : R → ℝ)
    (v : Full G H S L R) : ℝ := uniform (G × H) v.1 * weight A B ν v.2

theorem fullWeight_law (A : InputFamily S I J) (B : InputFamily L U V)
    {ν : R → ℝ} (hν : IsLaw ν) (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H) :
    IsLaw (fullWeight (G := G) (H := H) A B ν) :=
  product_law (uniform_law (by simp [Fintype.card_prod,hg,hh]))
    (weight_law (H := H) A B hν hg)

def fullRaw (B : InputFamily L U V) (z : Bool) (v : Full G H S L R) (q : G × H → U × V) : ℝ :=
  prodMass (bLaws B v.2.2.2.1 z v.1) q

theorem fullRaw_law (B : InputFamily L U V) (z : Bool) (v : Full G H S L R) :
    IsLaw (fullRaw B z v) := prodLaw (fun _ => B.raw_law ..)

def groupOf (v : Full G H S L R) : GroupContext G H S L R := (v.1.1,v.2)
def parentOf (v : Full G H S L R) : Latent G H S L × R :=
  ((v.1,(v.2.2.1,v.2.2.2.1)),v.2.2.2.2)

def project {N c n : Nat} (r : ChangeLaw.Record N c n P C D E) :
    (History P C D E c × History P C D E (c+n)) × Bool :=
  ((r.1,r.2.2.1),r.2.1)

theorem project_apply {N c n : Nat} (p : ChangeLaw.Record N c n P C D E → ℝ)
    (t : History P C D E c) (h : History P C D E (c+n)) (b : Bool) :
    push project p ((t,h),b) = ∑ j : Code N × Code N, p (t,b,h,j) := by
  unfold push
  rw [Finset.sum_filter]
  simp only [Fintype.sum_prod_type (α₁ := History P C D E c),
    Fintype.sum_prod_type (α₁ := Bool),Fintype.sum_prod_type (α₁ := History P C D E (c+n))]
  simp [project,Prod.mk.injEq,ite_and,Finset.sum_ite_irrel,Finset.sum_ite_eq']

def truth (c n : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (z : Bool) (v : Full G H S L R) :
    History P C D E c × History P C D E (c+n) → ℝ :=
  mixture (fullRaw B z v) (truePair c n A κ π pad (groupOf v))

def sim (N c n : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H) (z : Bool) (v : Full G H S L R) :
    (History P C D E c × History P C D E (c+n)) × Bool → ℝ :=
  mixture (fullRaw B z v) (fun q => push project (centralLaw N c n A κ π pad x₀ (groupOf v) q))

theorem truth_law (c n : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (z : Bool) (v : Full G H S L R) :
    IsLaw (truth c n A B κ π pad z v) :=
  (fullRaw_law B z v).mix (truePair_law c n A κ π pad (groupOf v))

theorem sim_law (N c n : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H) (z : Bool) (v : Full G H S L R) :
    IsLaw (sim N c n A B κ π pad x₀ z v) :=
  (fullRaw_law B z v).mix (fun q => push_isLaw project (centralLaw_law N c n A κ π pad x₀ (groupOf v) q))

theorem dominates (N c n : Nat) (hN : 0 < N) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H) (z : Bool) (v : Full G H S L R)
    (p : History P C D E c × History P C D E (c+n)) :
    sim N c n A B κ π pad x₀ z v (p,true) ≤ truth c n A B κ π pad z v p := by
  unfold sim truth mixture
  refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ ((fullRaw_law B z v).nonneg q)
  rcases p with ⟨t,h⟩
  change push project (centralLaw N c n A κ π pad x₀ (groupOf v) q) ((t,h),true) ≤ _
  rw [project_apply, truePair_rect c n A κ π pad x₀ (groupOf v) q]
  exact accepted_domination N c n hN π pad (parentSeed (seedOf (groupOf v) x₀))
    ((central A trueGroup κ).f_law ..) ((central A trueGroup κ).g_law ..)
    ((central A fakeGroup κ).f_law ..) ((central A fakeGroup κ).g_law ..) t h

def gap (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (c : Nat) (v : Full G H S L R) (q : G × H → U × V) : ℝ :=
  tv (comparison A κ (π.trace c) (v.1.1,v.2.2) q) (comparison A κ (π.trace c) v.2 q)

theorem conditional_loss (N c n : Nat) (hN : 0 < N) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H) (v : Full G H S L R) :
    1 - (∑ p, sim N c n A B κ π pad x₀ false v (p,true)) ≤
      (∑ q, fullRaw B false v q * gap A κ π c v q) + 4*(1/(N:ℝ)) := by
  have he (q : G × H → U × V) :
      1 - gap A κ π c v q - 4*(1/(N:ℝ)) ≤
        ∑ p : History P C D E c × History P C D E (c+n),
          push project (centralLaw N c n A κ π pad x₀ (groupOf v) q) (p,true) := by
    simp only [Fintype.sum_prod_type (α₁ := History P C D E c) (α₂ := History P C D E (c+n)),project_apply]
    have h := accept_mass N c n hN π pad (parentSeed (seedOf (groupOf v) x₀))
      ((central A trueGroup κ).f_law (seedOf (groupOf v) x₀) (arrayEquiv _ _ _ q).1)
      ((central A trueGroup κ).g_law (seedOf (groupOf v) x₀) (arrayEquiv _ _ _ q).2)
      ((central A fakeGroup κ).f_law (seedOf (groupOf v) x₀) (arrayEquiv _ _ _ q).1)
      ((central A fakeGroup κ).g_law (seedOf (groupOf v) x₀) (arrayEquiv _ _ _ q).2)
    have ht := central_run A trueGroup κ (π.trace c) (π.prefix_rect c) (seedOf (groupOf v) x₀) q
    have hf := central_run A fakeGroup κ (π.trace c) (π.prefix_rect c) (seedOf (groupOf v) x₀) q
    unfold LocalKernels.run at ht hf
    rw [ht,hf] at h
    exact h
  have h := Finset.sum_le_sum (s := Finset.univ) fun q _ =>
    mul_le_mul_of_nonneg_left (he q) ((fullRaw_law B false v).nonneg q)
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,(fullRaw_law B false v).mass,one_mul] at h
  unfold sim mixture
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  linarith only [h]

/-- Relabel the full context and central input as precisely the context
of the previously proved selector-switch comparison. -/
def selectorArrange (G H S L U V R : Type) :
    Full G H S L R × (G × H → U × V) ≃ G × SelectorSwitch.Context G H S L U V R where
  toFun w := (w.1.2.1,(parentOf w.1,w.2))
  invFun w := ((w.2.1.1.1,(w.1,(w.2.1.1.2.1,(w.2.1.1.2.2,w.2.1.2)))),w.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem fullWeight_eq (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H) (ν : R → ℝ)
    (v : Full G H S L R) :
    fullWeight A B ν v = uniform G v.2.1 * (family A B hg hh).context ν (parentOf v) := by
  change uniform (G × H) v.1 * (uniform G v.2.1 *
    (prodMass (fun _ => A.latent) v.2.2.1 * (prodMass (fun _ => B.latent) v.2.2.2.1 * ν v.2.2.2.2))) =
    uniform G v.2.1 * ((uniform G v.1.1 * uniform H v.1.2) *
      (prodMass (fun _ => A.latent) v.2.2.1 * prodMass (fun _ => B.latent) v.2.2.2.1) * ν v.2.2.2.2)
  unfold uniform
  rw [Fintype.card_prod,Nat.cast_mul]
  ring

theorem mean_gap (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E)
    (u c : Nat) (M : Nat → ℝ) (epsA : ℝ)
    (hA : Hu A u c (fun i => M i / Fintype.card G) epsA)
    (hu : Fintype.card C ≤ 2^u)
    (hM : ∀ i ≤ c, (family A B hg hh).budget κ ν (π.trace i) ≤ M i) :
    (∑ v : Full G H S L R, fullWeight A B ν v * (∑ q, fullRaw B false v q * gap A κ π c v q)) ≤ 2*epsA := by
  let f := fun w : G × SelectorSwitch.Context G H S L U V R =>
    uniform G w.1 * SelectorSwitch.weight A B hg hh ν w.2 *
      tv (SelectorSwitch.selectMix A κ (π.trace c) w.2 (selector w.2.1.1.1.1))
        (SelectorSwitch.selectMix A κ (π.trace c) w.2 (selector w.1))
  calc
    _ = ∑ w : Full G H S L R × (G × H → U × V), f (selectorArrange G H S L U V R w) := by
      rw [Fintype.sum_prod_type (α₁ := Full G H S L R) (α₂ := G × H → U × V)]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun q _ => ?_
      rw [fullWeight_eq A B hg hh ν v]
      unfold fullRaw
      rw [bLaws_zero]
      change uniform G v.2.1 * (family A B hg hh).context ν (parentOf v) *
        (prodMass (bZero B v.2.2.2.1) q * gap A κ π c v q) =
        uniform G v.2.1 * ((family A B hg hh).context ν (parentOf v) *
          prodMass (bZero B v.2.2.2.1) q) * gap A κ π c v q
      ring
    _ = ∑ w, f w := Equiv.sum_comp _ _
    _ ≤ _ := SelectorSwitch.equation4 A B hg hh κ ν hν π u c M epsA hA hu hM

/-- Pointwise observation of the actual checker after decoding the
journal and keeping the flag. -/
theorem sim_at {N c n : Nat} (hn : 0 < n) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H) (z : Bool) (t : L × CheckSeed G H S L R) :
    push (fun h => project (decodeRecord pad h))
      (mixture (B.raw z t.1) ((corrected N c A B κ π).run ((correctedRounds N c π pad).trace (c+n)) t.2)) =
      sim N c n A B κ π pad x₀ z (fullEquiv G H S L R t) := by
  let p := (correctedRounds (G := G) (H := H) (S := S) (L := L) N c π pad).trace (c+n)
  have he : (corrected N c A B κ π).run p t.2 =
      insertedChannel (bLaws B (merge t.2.1 t.1 t.2.2.1) z t.2.1)
        (fun q => (correctedCentral N c A κ π).run p t.2 (arrayEquiv _ _ _ q)) t.2.1 :=
    funext (run_inserted B _ p ((correctedRounds N c π pad).prefix_rect (c+n)) t z)
  have hz : B.raw z t.1 = bLaws B (merge t.2.1 t.1 t.2.2.1) z t.2.1 t.2.1 := by
    simp [bLaws,OrFamily.active,merge_self]
  change push (fun h => project (decodeRecord pad h)) (mixture (B.raw z t.1) ((corrected N c A B κ π).run p t.2)) = _
  rw [he,hz,inserted_mix,push_mixture]
  unfold sim
  apply congrArg (mixture (fullRaw B z (fullEquiv G H S L R t)))
  funext q
  have he' := CheckerEmbedding.late_decoded (N := N) (c := c) hn A κ π pad t.2 q
  have he'' := push_comp (decodeRecord (c := c) (n := n) pad) project ((correctedCentral N c A κ π).run p t.2 (arrayEquiv _ _ _ q))
  change push (project ∘ decodeRecord (c := c) (n := n) pad)
    ((correctedCentral N c A κ π).run p t.2 (arrayEquiv _ _ _ q)) = _
  rw [← he'',he',record_at N c n A κ π pad x₀ t q] <;> rfl

theorem mean_sim_tv {N c n : Nat} (hn : 0 < n) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H) :
    (∑ v : Full G H S L R, fullWeight A B ν v *
      tv (sim N c n A B κ π pad x₀ false v) (sim N c n A B κ π pad x₀ true v)) ≤
      tv (B.obs (corrected N c A B κ π) (seedLaw B (extraLaw A ν))
        ((correctedRounds N c π pad).trace (c+n)) false)
        (B.obs (corrected N c A B κ π) (seedLaw B (extraLaw A ν))
          ((correctedRounds N c π pad).trace (c+n)) true) := by
  have hv := seedLaw_law B (extraLaw_law (G := G) A hν hg) (by simp [Fintype.card_prod,hg,hh] : 0 < Fintype.card (G × H))
  rw [InputFamily.obs_tv _ _ _ hv]
  rw [← Equiv.sum_comp (fullEquiv G H S L R)
    (fun v => fullWeight A B ν v * tv (sim N c n A B κ π pad x₀ false v) (sim N c n A B κ π pad x₀ true v))]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [context_mass A B ν t]
  apply mul_le_mul_of_nonneg_left _ ((fullWeight_law A B hν hg hh).nonneg (fullEquiv G H S L R t))
  rw [← sim_at hn A B κ π pad x₀ false t,← sim_at hn A B κ π pad x₀ true t]
  exact tv_push _ _ _

def parentExpand (G H S L R : Type) : Full G H S L R ≃ G × (Latent G H S L × R) where
  toFun v := (v.2.1,parentOf v)
  invFun v := (v.2.1.1,(v.1,(v.2.1.2.1,(v.2.1.2.2,v.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

theorem parent_mix (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (i : Nat) (z : Bool) (v : Full G H S L R) :
    mixture ((family A B hg hh).raw z (parentOf v).1) (κ.run (π.trace i) (parentOf v).2) =
      mixture (fullRaw B z v) (comparison A κ (π.trace i) (v.1.1,v.2.2)) := by
  funext h
  unfold mixture comparison fullRaw plain
  rw [← Equiv.sum_comp (rawEquiv G H I J U V)]
  simp_rw [raw_relabel]
  simp only [Fintype.sum_prod_type (α₁ := G × H → U × V) (α₂ := G → I × J),mixture,Finset.mul_sum,mul_assoc]
  rfl

theorem parent_marginal (c n : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (z : Bool) (v : Full G H S L R) :
    push Prod.snd (truth c n A B κ π pad z v) =
      mixture ((family A B hg hh).raw z (parentOf v).1) (κ.run (π.trace (c+n)) (parentOf v).2) := by
  rw [parent_mix A B hg hh κ π (c+n) z v]
  unfold truth
  rw [push_mixture]
  apply congrArg (mixture (fullRaw B z v))
  funext q
  rw [truePair,push_comp]
  funext h
  simp only [push,Function.comp_apply,Prod.snd,groupOf]
  rw [Finset.sum_filter]
  simp

theorem mean_true_tv (c n : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E) :
    tv ((family A B hg hh).obs κ ν (π.trace (c+n)) false)
        ((family A B hg hh).obs κ ν (π.trace (c+n)) true) ≤
      ∑ v : Full G H S L R, fullWeight A B ν v *
        tv (truth c n A B κ π pad false v) (truth c n A B κ π pad true v) := by
  rw [InputFamily.obs_tv _ _ _ hν]
  let f := fun t : Latent G H S L × R => (family A B hg hh).context ν t *
    tv (mixture ((family A B hg hh).raw false t.1) (κ.run (π.trace (c+n)) t.2))
      (mixture ((family A B hg hh).raw true t.1) (κ.run (π.trace (c+n)) t.2))
  calc
    _ = ∑ v : G × (Latent G H S L × R), uniform G v.1 * f v.2 := by
      simp only [Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul,(uniform_law hg).mass,one_mul]
      rfl
    _ = ∑ v : Full G H S L R, uniform G v.2.1 * f (parentOf v) :=
      (Equiv.sum_comp (parentExpand G H S L R) (fun v => uniform G v.1 * f v.2)).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum fun v _ => ?_
      rw [fullWeight_eq A B hg hh ν v]
      unfold f
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg ((uniform_law hg).nonneg _) (((family A B hg hh).context_law hν).nonneg _))
      rw [← parent_marginal c n A B hg hh κ π pad false v,← parent_marginal c n A B hg hh κ π pad true v]
      exact tv_push Prod.snd _ _

/-- Combine the conditional inequalities and then forget the auxiliary
comparison group. Only the accepted zero-input mass is charged. -/
theorem conclusion {N c n : Nat} (hN : 0 < N) (hn : 0 < n) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H)
    (epsA epsB : ℝ)
    (hA : (∑ v : Full G H S L R, fullWeight A B ν v *
      (∑ q, fullRaw B false v q * gap A κ π c v q)) ≤ 2*epsA)
    (hB : tv (B.obs (corrected N c A B κ π) (seedLaw B (extraLaw A ν))
      ((correctedRounds N c π pad).trace (c+n)) false)
      (B.obs (corrected N c A B κ π) (seedLaw B (extraLaw A ν))
        ((correctedRounds N c π pad).trace (c+n)) true) ≤ epsB) :
    tv ((family A B hg hh).obs κ ν (π.trace (c+n)) false)
        ((family A B hg hh).obs κ ν (π.trace (c+n)) true) ≤ 2*epsA + epsB + 4*(1/(N:ℝ)) := by
  have hsim := (mean_sim_tv hn A B hg hh κ ν hν π pad x₀ (N := N) (c := c)).trans hB
  have hpoint (v : Full G H S L R) :
      tv (truth c n A B κ π pad false v) (truth c n A B κ π pad true v) ≤
        (∑ q, fullRaw B false v q * gap A κ π c v q) + 4*(1/(N:ℝ)) +
          tv (sim N c n A B κ π pad x₀ false v) (sim N c n A B κ π pad x₀ true v) :=
    SelectError.final_gap (truth_law c n A B κ π pad false v) (truth_law c n A B κ π pad true v)
      (sim_law N c n A B κ π pad x₀ false v) (sim_law N c n A B κ π pad x₀ true v)
      (dominates N c n hN A B κ π pad x₀ false v) (dominates N c n hN A B κ π pad x₀ true v)
      (conditional_loss N c n hN A B κ π pad x₀ v) le_rfl
  have hs := Finset.sum_le_sum (s := Finset.univ) fun v _ =>
    mul_le_mul_of_nonneg_left (hpoint v) ((fullWeight_law A B hν hg hh).nonneg v)
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,(fullWeight_law A B hν hg hh).mass,one_mul] at hs
  exact (mean_true_tv c n A B hg hh κ ν hν π pad).trans (by linarith)

end CheckerError
end
end Reach285
