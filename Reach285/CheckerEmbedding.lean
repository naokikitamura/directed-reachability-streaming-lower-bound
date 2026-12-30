import Reach285.ChangeLaw
import Reach285.SelectorSwitch

/-! Local checker embedding, with the other checkers sampled privately.
The public seed includes all latent coordinates except that of the
external checker, and an independent comparison group. -/
namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap
open SelectFamily

namespace CheckerEmbedding
set_option synthInstance.maxSize 4096
variable {G H S L I J U V R X Z T : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype R] [Fintype X] [Fintype Z] [Fintype T]

abbrev Extra (G S R : Type) := G × ((G → S) × R)
abbrev CheckSeed (G H S L R : Type) := Seed (G × H) L (Extra G S R)
abbrev Context (G H S L R : Type) := G × ((G → S) × ((G × H → L) × R))

def extraLaw (A : InputFamily S I J) (ν : R → ℝ) (e : Extra G S R) : ℝ :=
  uniform G e.1 * (prodMass (fun _ => A.latent) e.2.1 * ν e.2.2)

theorem extraLaw_law (A : InputFamily S I J) {ν : R → ℝ} (hν : IsLaw ν)
    (hg : 0 < Fintype.card G) : IsLaw (extraLaw (G := G) A ν) :=
  product_law (uniform_law hg) (product_law (prodLaw (fun _ => A.latent_law)) hν)

def parentSeed (s : CheckSeed G H S L R) : R := s.2.2.2.2
def fakeGroup (s : CheckSeed G H S L R) : G := s.2.2.1
def trueGroup (s : CheckSeed G H S L R) : G := s.1.1

def arrange (G H S L R : Type) :
    ((G × H) × (G × H → L)) × Extra G S R ≃ (G × H) × Context G H S L R where
  toFun x := (x.1.1,(x.2.1,(x.2.2.1,(x.1.2,x.2.2.2))))
  invFun x := ((x.1,x.2.2.2.1),(x.2.1,(x.2.2.1,x.2.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

def fullEquiv (G H S L R : Type) [DecidableEq G] [DecidableEq H] :
    L × CheckSeed G H S L R ≃ (G × H) × Context G H S L R :=
  (contextEquiv (G × H) L (Extra G S R)).trans (arrange G H S L R)

def weight (A : InputFamily S I J) (B : InputFamily L U V) (ν : R → ℝ)
    (v : Context G H S L R) : ℝ :=
  uniform G v.1 * (prodMass (fun _ => A.latent) v.2.1 *
    (prodMass (fun _ => B.latent) v.2.2.1 * ν v.2.2.2))

theorem weight_law (A : InputFamily S I J) (B : InputFamily L U V) {ν : R → ℝ}
    (hν : IsLaw ν) (hg : 0 < Fintype.card G) :
    IsLaw (weight (G := G) (H := H) A B ν) :=
  product_law (uniform_law hg) (product_law (prodLaw (fun _ => A.latent_law))
    (product_law (prodLaw (ι := G × H) (fun _ => B.latent_law)) hν))

theorem context_mass (A : InputFamily S I J) (B : InputFamily L U V)
    (ν : R → ℝ) (t : L × CheckSeed G H S L R) :
    B.context (seedLaw B (extraLaw A ν)) t =
      uniform (G × H) (fullEquiv G H S L R t).1 * weight A B ν (fullEquiv G H S L R t).2 := by
  rcases t with ⟨l,⟨k,w,g,θ,r⟩⟩
  change B.latent l * (uniform (G × H) k * (prodMass (fun _ => B.latent) w *
    (uniform G g * (prodMass (fun _ => A.latent) θ * ν r)))) =
    uniform (G × H) k * (uniform G g * (prodMass (fun _ => A.latent) θ *
      (prodMass (fun _ => B.latent) (merge k l w) * ν r)))
  rw [prodMass_merge]
  unfold restMass prodMass
  ring

/-- Sample the selector array locally for each fixed full central input.
This layer does not use the missing latent coordinate of the checker. -/
def central (A : InputFamily S I J) (g : CheckSeed G H S L R → G)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z) :
    LocalKernels (CheckSeed G H S L R) (G × H → U) (G × H → V) X Z where
  f s c := mixture (prodMass (fun j => A.left (selector (g s) j) (s.2.2.2.1 j)))
    (fun y => κ.f (parentSeed s) (y,c))
  g s c := mixture (prodMass (fun j => A.right (selector (g s) j) (s.2.2.2.1 j)))
    (fun y => κ.g (parentSeed s) (y,c))
  f_law s _ := (prodLaw (fun j => A.left_law (selector (g s) j) (s.2.2.2.1 j))).mix (fun _ => κ.f_law ..)
  g_law s _ := (prodLaw (fun j => A.right_law (selector (g s) j) (s.2.2.2.1 j))).mix (fun _ => κ.g_law ..)

theorem central_run (A : InputFamily S I J) (g : CheckSeed G H S L R → G)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r))
    (s : CheckSeed G H S L R) (c : G × H → U × V) :
    (central A g κ).run (fun s => p (parentSeed s)) s (arrayEquiv _ _ _ c) =
      mixture (prodMass (aLaws A (g s) s.2.2.2.1))
        (fun y => κ.run p (parentSeed s) (rawEquiv G H I J U V (c,y))) := by
  funext t
  change rectLaw (mixture (prodMass (fun j => A.left (selector (g s) j) (s.2.2.2.1 j)))
      (fun y => κ.f (parentSeed s) (y,fun k => (c k).1)))
    (mixture (prodMass (fun j => A.right (selector (g s) j) (s.2.2.2.1 j)))
      (fun y => κ.g (parentSeed s) (y,fun k => (c k).2))) (p (parentSeed s)) t = _
  rw [rectLaw_mix_product _ _ _ _ (hp (parentSeed s))]
  unfold mixture
  rw [← Equiv.sum_comp (arrayEquiv G I J).symm]
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  change prodMass (fun j => A.left (selector (g s) j) (s.2.2.2.1 j)) y *
    (prodMass (fun j => A.right (selector (g s) j) (s.2.2.2.1 j)) z *
      rectLaw (κ.f (parentSeed s) (y,fun k => (c k).1)) (κ.g (parentSeed s) (z,fun k => (c k).2))
        (p (parentSeed s)) t) = _
  simp only [aLaws,InputFamily.raw,prodMass,Finset.prod_mul_distrib,LocalKernels.run]
  simp only [arrayEquiv,rawEquiv,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk]
  ring

/-- Embed the one external checker after generating all other B inputs.
The same full C is supplied to both the old and new central decoders. -/
def selfSeed (s : CheckSeed G H S L R) : Seed (G × H) L (CheckSeed G H S L R) :=
  ⟨s.1,(s.2.1,s)⟩

def embed (B : InputFamily L U V)
    (κ : LocalKernels (CheckSeed G H S L R) (G × H → U) (G × H → V) X Z) :
    LocalKernels (CheckSeed G H S L R) U V X Z where
  f s a := (embedKernels B κ).f (selfSeed s) a
  g s b := (embedKernels B κ).g (selfSeed s) b
  f_law s a := (embedKernels B κ).f_law (selfSeed s) a
  g_law s b := (embedKernels B κ).g_law (selfSeed s) b

theorem run_inserted (B : InputFamily L U V)
    (κ : LocalKernels (CheckSeed G H S L R) (G × H → U) (G × H → V) X Z)
    (p : CheckSeed G H S L R → X → Z → T) (hp : ∀ s, Rectangular (p s))
    (t : L × CheckSeed G H S L R) (b : Bool) (a : U × V) :
    (embed B κ).run p t.2 a =
      insertedChannel (bLaws B (merge t.2.1 t.1 t.2.2.1) b t.2.1)
        (fun q => κ.run p t.2 (arrayEquiv _ _ _ q)) t.2.1 a := by
  apply ChildSampling.run_inserted B κ p hp (selfSeed t.2) a
  intro j x
  change B.raw (OrFamily.active t.2.1 j.1 b) (merge t.2.1 t.1 t.2.2.1 j.1) x = _
  have hj : j.1 ≠ t.2.1 := j.2
  rw [OrFamily.active_other hj b,merge_other t.2.1 t.1 t.2.2.1 ⟨j.1,hj⟩]
  rfl

/-- All budgets of a checker embedding are the average of the suitable
coordinate informations. No independence after revealing T is needed. -/
theorem budget_average (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels (CheckSeed G H S L R) (G × H → U) (G × H → V) X Z)
    (p : CheckSeed G H S L R → X → Z → T) (hp : ∀ s, Rectangular (p s))
    (ν : R → ℝ) (K : (G × H) × Context G H S L R → (G × H → U × V) → T → ℝ)
    (hK : ∀ (t : L × CheckSeed G H S L R) q,
      κ.run p t.2 (arrayEquiv _ _ _ q) = K (fullEquiv G H S L R t) q) :
    B.budget (embed B κ) (seedLaw B (extraLaw A ν)) p =
      (∑ i : G × H, ∑ v : Context G H S L R, weight A B ν v *
        infoBits (bZero B v.2.2.1 i) (insertedChannel (bZero B v.2.2.1) (K (i,v)) i)) /
        Fintype.card (G × H) := by
  classical
  let f := fun iv : (G × H) × Context G H S L R =>
    uniform (G × H) iv.1 * (weight A B ν iv.2 *
      infoBits (bZero B iv.2.2.2.1 iv.1)
        (insertedChannel (bZero B iv.2.2.2.1) (K iv) iv.1))
  unfold InputFamily.budget condInfoBits
  calc
    _ = ∑ t : L × CheckSeed G H S L R, f (fullEquiv G H S L R t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      change B.context (seedLaw B (extraLaw A ν)) t * infoBits (B.raw false t.1) ((embed B κ).run p t.2) = f (fullEquiv G H S L R t)
      rw [context_mass A B ν t,funext (run_inserted B κ p hp t false),bLaws_zero]
      rw [show (fun q => κ.run p t.2 (arrayEquiv _ _ _ q)) = K (fullEquiv G H S L R t) from funext (hK t)]
      have hz : B.raw false t.1 =
          bZero B (fullEquiv G H S L R t).2.2.2.1 (fullEquiv G H S L R t).1 := by
        change B.raw false t.1 = B.raw false (merge t.2.1 t.1 t.2.2.1 t.2.1)
        rw [merge_self]
      rw [hz]
      unfold f
      rw [mul_assoc]
      rfl
    _ = ∑ iv, f iv := Equiv.sum_comp _ _
    _ = _ := by
      simp only [f,Fintype.sum_prod_type (α₁ := G × H) (α₂ := Context G H S L R),
        uniform,← Finset.mul_sum,one_div]
      ring

/-- If the central channel does not use either external index, sum
over all coordinates. This is the early divisor d*t. -/
theorem budget_le_all (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels (CheckSeed G H S L R) (G × H → U) (G × H → V) X Z)
    (p : CheckSeed G H S L R → X → Z → T) (hp : ∀ s, Rectangular (p s))
    (ν : R → ℝ) (hν : IsLaw ν) (hg : 0 < Fintype.card G)
    (K : Context G H S L R → (G × H → U × V) → T → ℝ)
    (hK : ∀ (t : L × CheckSeed G H S L R) q,
      κ.run p t.2 (arrayEquiv _ _ _ q) = K (fullEquiv G H S L R t).2 q)
    (hL : ∀ v q, IsLaw (K v q)) :
    B.budget (embed B κ) (seedLaw B (extraLaw A ν)) p ≤
      condInfoBits (weight A B ν) (fun v => prodMass (bZero B v.2.2.1)) K /
        Fintype.card (G × H) := by
  classical
  rw [budget_average A B κ p hp ν (fun iv => K iv.2) hK]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hW := (weight_law (H := H) A B hν hg).nonneg
  simp only [inserted_info]
  exact sum_condInfoBits_le (A := fun _ : G × H => U × V)
    (weight A B ν) (fun v => bZero B v.2.2.1) K hW
    (fun v i => (B.raw_law false (v.2.2.1 i)).nonneg) (fun v q => (hL v q).nonneg)

/-- If the central channel depends on the true group, but not its
candidate label, the exact direct sum instead divides by t. -/
theorem budget_le_group (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels (CheckSeed G H S L R) (G × H → U) (G × H → V) X Z)
    (p : CheckSeed G H S L R → X → Z → T) (hp : ∀ s, Rectangular (p s))
    (ν : R → ℝ) (hν : IsLaw ν) (hg : 0 < Fintype.card G)
    (K : G × Context G H S L R → (G × H → U × V) → T → ℝ)
    (hK : ∀ (t : L × CheckSeed G H S L R) q,
      κ.run p t.2 (arrayEquiv _ _ _ q) =
        K ((fullEquiv G H S L R t).1.1,(fullEquiv G H S L R t).2) q)
    (hL : ∀ v q, IsLaw (K v q)) :
    B.budget (embed B κ) (seedLaw B (extraLaw A ν)) p ≤
      condInfoBits (fun v : G × Context G H S L R => uniform G v.1 * weight A B ν v.2)
        (fun v => prodMass (bZero B v.2.2.2.1)) K / Fintype.card H := by
  classical
  rw [budget_average A B κ p hp ν (fun iv => K (iv.1.1,iv.2)) hK]
  let w := fun v : G × Context G H S L R => uniform G v.1 * weight A B ν v.2
  let μ := fun v : G × Context G H S L R => bZero B v.2.2.2.1
  have hw : ∀ v, 0 ≤ w v := (product_law (uniform_law hg) (weight_law (H := H) A B hν hg)).nonneg
  have hm (v : G × Context G H S L R) (i : G × H) : IsLaw (μ v i) :=
    B.raw_law false _
  have hchosen := SelectBudget.chosen_group_budget w μ K hw hm hL Prod.fst
  rw [show productJoint w μ K = fun r => w r.2.1 * (prodMass (μ r.2.1) r.1 * K r.2.1 r.1 r.2.2) from rfl,
    jointCondInfo_kernel w (fun v => prodMass (μ v)) K hw (fun v => prodLaw (hm v)) hL] at hchosen
  have hsum :
      (∑ i : G × H, ∑ v : Context G H S L R, weight A B ν v *
        infoBits (bZero B v.2.2.1 i) (insertedChannel (bZero B v.2.2.1) (K (i.1,v)) i)) /
        Fintype.card (G × H) =
      (∑ x : H, condInfoBits w (fun v => μ v (v.1,x))
        (fun v => insertedChannel (μ v) (K v) (v.1,x))) / Fintype.card H := by
    simp only [condInfoBits,w,μ,Fintype.sum_prod_type (α₁ := G) (α₂ := H),
      Fintype.sum_prod_type (α₁ := G) (α₂ := Context G H S L R),Fintype.card_prod,
      Nat.cast_mul,uniform,mul_assoc,← Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    ring
  rw [hsum]
  exact div_le_div_of_nonneg_right hchosen (by positivity)

section Corrected
variable {P C D E : Type} [Fintype P] [Fintype C] [Fintype D] [Fintype E]
  [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq D] [DecidableEq E]

open ChangeProtocol ChangeSampling ChangeLaw

/-- The correction layer is computed on the full C before the outer
local embedding. In particular other B inputs are retained across
the switch, not resampled from their priors. -/
def correctedCentral (N c : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) :
    LocalKernels (CheckSeed G H S L R) (G × H → U) (G × H → V)
      (Left N c P C D E X) (Right N c P C D E Z) :=
  ChangeSampling.kernels (central A fakeGroup κ) (central A trueGroup κ)
    (fun s => π.trace c (parentSeed s)) (fun s => π.prefix_rect c (parentSeed s))

def corrected (N c : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) :
    LocalKernels (CheckSeed G H S L R) U V (Left N c P C D E X) (Right N c P C D E Z) :=
  embed B (correctedCentral N c A κ π)

def correctedRounds (N c : Nat) (π : Rounds R X Z P C D E) (pad : C × D × E) :
    Rounds (CheckSeed G H S L R) (Left N c P C D E X) (Right N c P C D E Z) P (Journal N × C) D E :=
  (ChangeProtocol.rounds N c π pad).seedMap parentSeed

def recordChannel (N c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E)
    (s : CheckSeed G H S L R) (q : G × H → U × V) :
    ChangeLaw.Record N c n P C D E → ℝ :=
  recordMass N c n π pad (parentSeed s)
    ((central A trueGroup κ).f s (arrayEquiv _ _ _ q).1)
    ((central A fakeGroup κ).f s (arrayEquiv _ _ _ q).1)
    ((central A trueGroup κ).g s (arrayEquiv _ _ _ q).2)
    ((central A fakeGroup κ).g s (arrayEquiv _ _ _ q).2)

theorem recordChannel_law (N c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E)
    (s : CheckSeed G H S L R) (q : G × H → U × V) :
    IsLaw (recordChannel N c n A κ π pad s q) :=
  recordMass_law N c n π pad (parentSeed s)
    ((central A trueGroup κ).f_law s _) ((central A trueGroup κ).g_law s _)
    ((central A fakeGroup κ).f_law s _) ((central A fakeGroup κ).g_law s _)

theorem early {N c i : Nat} (hi : i ≤ c) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E)
    (s : CheckSeed G H S L R) (q : G × H → U × V) :
    (correctedCentral N c A κ π).run ((correctedRounds N c π pad).trace i) s (arrayEquiv _ _ _ q) =
      push (liftHistory c (blank N))
        ((central A fakeGroup κ).run (fun s => π.trace i (parentSeed s)) s (arrayEquiv _ _ _ q)) := by
  unfold LocalKernels.run
  rw [correctedRounds,Rounds.seedMap_trace]
  exact early_push hi π pad (parentSeed s)
    ((central A trueGroup κ).f_law s _) ((central A trueGroup κ).g_law s _)

theorem late {N c n : Nat} (hn : 0 < n) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E)
    (s : CheckSeed G H S L R) (q : G × H → U × V) :
    (correctedCentral N c A κ π).run ((correctedRounds N c π pad).trace (c+n)) s (arrayEquiv _ _ _ q) =
      push encodeRecord (recordChannel N c n A κ π pad s q) := by
  unfold LocalKernels.run
  rw [correctedRounds,Rounds.seedMap_trace]
  exact actual_push hn π pad (parentSeed s)
    ((central A trueGroup κ).f_law s _) ((central A trueGroup κ).g_law s _)

theorem late_decoded {N c n : Nat} (hn : 0 < n) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E)
    (s : CheckSeed G H S L R) (q : G × H → U × V) :
    push (decodeRecord pad)
      ((correctedCentral N c A κ π).run ((correctedRounds N c π pad).trace (c+n)) s (arrayEquiv _ _ _ q)) =
      recordChannel N c n A κ π pad s q := by
  unfold LocalKernels.run
  rw [correctedRounds,Rounds.seedMap_trace]
  exact decoded_push hn π pad (parentSeed s)
    ((central A trueGroup κ).f_law s _) ((central A trueGroup κ).g_law s _)

end Corrected
end CheckerEmbedding
end
end Reach285
