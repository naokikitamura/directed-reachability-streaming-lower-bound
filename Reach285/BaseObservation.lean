import Reach285.BaseAverage
import Reach285.KernelReweight

/-! The ordinary joint law retains precisely the public seed, active
site, and mark array. The additional site and the unforced mark at that
site are used only for the reweighted comparison. -/
namespace Reach285.Base
noncomputable section
open Reweight Matching OutputGap Proc

variable {d : Nat} {R X Z Y A B T : Type}
  [Fintype R] [DecidableEq R] [Fintype X] [Fintype Z]
  [Fintype Y] [Fintype A] [Fintype B] [Fintype T]

abbrev LatentLabel (R : Type) (d : Nat) := Ctx R d × Config (d+1)

def marksOf {G : Nat} (w : Coord G → Bool) : Config G :=
  fun i => (w (.inl (i,false)), w (.inr (.inl (i,false))))

theorem marksOf_assemble {G : Nat} (m x : Config G) (b : MatrixIn G) :
    marksOf (assemble m x b) = m := rfl

def rawFive {d : Nat} (h : Site (d+1)) (z : Bool) (w : Draw d) : Raw d :=
  let a := FiveLayers.left h z w
  let b := FiveLayers.right h w
  (fun i => (a.a i,a.a' i),a.matrix,fun i => (b.b i,b.b' i))

theorem rawFive_assemble {d : Nat} (h : Site (d+1)) (m x : Config (d+1))
    (b : MatrixIn (d+1)) (z : Bool) :
    rawFive h z (assemble m x (matrixFlip b)) =
      (visibleA h m x,setEntry h z b,visibleB h m x) := by
  unfold rawFive
  rw [five_left_eq,five_right_eq]
  rfl

theorem rawFive_views {d : Nat} (h : Site (d+1)) (z : Bool) (w : Draw d) :
    leftView (rawFive h z w).1 (rawFive h z w).2.1 = FiveLayers.left h z w ∧
      rightView (rawFive h z w).2.2 = FiveLayers.right h w := by
  constructor <;> rfl

theorem marksOf_latent {d : Nat} (h : Site (d+1)) (w : Draw d) :
    (h,(fun i => (marksOf w i).1),fun i => (marksOf w i).2) = FiveLayers.latent (h,w) := rfl

def latentPrior (ν : R → ℝ) (t : LatentLabel R d) : ℝ :=
  ctxLaw ν t.1 * prior (d+1) t.2

omit [DecidableEq R] in
theorem latentPrior_law {ν : R → ℝ} (hν : IsLaw ν) :
    IsLaw (latentPrior (d := d) ν) := by
  constructor
  · intro t
    exact mul_nonneg ((ctxLaw_law hν).nonneg _) ((prior_law _).nonneg _)
  · rw [Fintype.sum_prod_type]
    simp only [latentPrior,← Finset.mul_sum,(prior_law _).mass,mul_one,(ctxLaw_law hν).mass]

/-- The mark visible to the analyst after the extra position is forced.
The unforced mark array is not itself the observed mark array. -/
def forcedLatent (t : Label R d) : LatentLabel R d :=
  (t.1,put (inactive t.1.2 t.2.1).1 (inactive t.1.2 t.2.1).2 (true,true) t.2.2)

namespace Proc
variable (π : Proc d R X Z Y A B)

def conditional (P : R → X → Z → T) (c : Ctx R d) (m : Config (d+1)) (z : Bool) : T → ℝ :=
  mixture (matrixPrior (d+1)) (fun b => mixture (prior (d+1)) (fun x =>
    π.rawRun P c.1 (visibleA c.2 m x,setEntry c.2 z b,visibleB c.2 m x)))

omit [Fintype R] [DecidableEq R] [Fintype Y] [Fintype A] [Fintype B] [Fintype T] in
theorem conditional_eq_raw (P : R → X → Z → T) (c : Ctx R d) (m : Config (d+1)) (z : Bool) :
    π.conditional P c m z = mixture (rawFullLaw c m z) (π.rawRun P c.1) := by
  funext y
  unfold conditional mixture rawFullLaw
  rw [push_expect,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,mul_assoc]

/-- The true conditional law factorizes into independent private data,
even if Alice or Bob includes arbitrary finite private random tapes. -/
def localLeft (c : Ctx R d) (m : Config (d+1)) (z : Bool) : X → ℝ :=
  mixture (matrixPrior (d+1)) (fun b => mixture (prior (d+1)) (fun x =>
    π.f c.1 (visibleA c.2 m x) (setEntry c.2 z b)))

def localRight (c : Ctx R d) (m : Config (d+1)) : Z → ℝ :=
  mixture (prior (d+1)) (fun x => π.g c.1 (visibleB c.2 m x))

omit [Fintype R] [DecidableEq R] [Fintype Y] [Fintype A] [Fintype B] [Fintype T] in
theorem conditional_factor (P : R → X → Z → T) (hP : ∀ r, Rectangular (P r))
    (c : Ctx R d) (m : Config (d+1)) (z : Bool) :
    π.conditional P c m z = rectLaw (π.localLeft c m z) (π.localRight c m) (P c.1) := by
  unfold localLeft
  rw [rectLaw_mix_left _ _ (hP c.1)]
  apply congrArg (mixture (matrixPrior (d+1)))
  funext b
  exact marked_rect_mixture m
    (fun a => π.f c.1 (put c.2.1 c.2.2 (true,true) a) (setEntry c.2 z b))
    (fun a => π.g c.1 (put c.2.1 c.2.2 (true,true) a)) (hP c.1)

omit [Fintype R] [DecidableEq R] [Fintype Y] [Fintype A] [Fintype B] in
theorem localRight_law (c : Ctx R d) (m : Config (d+1)) :
    IsLaw (π.localRight c m) :=
  (prior_law _).mix (fun _ => π.g_law ..)

omit [Fintype R] [DecidableEq R] in
theorem conditional_full_tv (c : Ctx R d) (m : Config (d+1)) :
    tv (π.conditional π.full c m false) (π.conditional π.full c m true) =
      tv (π.conditional π.transcript c m false) (π.conditional π.transcript c m true) := by
  have hf (r : R) : Rectangular (π.full r) :=
    (π.transcript_rect r).addRight (fun t => π.sendB r t.1)
  rw [π.conditional_factor π.full hf,π.conditional_factor π.full hf,
    π.conditional_factor π.transcript π.transcript_rect,π.conditional_factor π.transcript π.transcript_rect]
  exact tv_rectLaw_addRight (π.transcript_rect c.1) _ _ (π.localRight_law c m).nonneg
    (fun t => π.sendB c.1 t.1)

def observation (P : R → X → Z → T) (z : Bool) (s : Ctx R d × Draw d) :
    LatentLabel R d × T → ℝ :=
  fun v => if (s.1,marksOf s.2) = v.1 then π.rawRun P s.1.1 (rawFive s.1.2 z s.2) v.2 else 0

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem observation_law (P : R → X → Z → T) (z : Bool) (s : Ctx R d × Draw d) :
    IsLaw (π.observation P z s) := by
  constructor
  · intro v
    unfold observation
    split
    · exact (π.rawRun_law _ _ _).nonneg _
    · exact le_rfl
  · rw [Fintype.sum_prod_type]
    have he (l : LatentLabel R d) :
        (∑ t : T, π.observation P z s (l,t)) = if (s.1,marksOf s.2) = l then 1 else 0 := by
      by_cases h : (s.1,marksOf s.2) = l
      · simp only [observation,h,if_true,(π.rawRun_law _ _ _).mass]
      · simp [observation,h]
    simp only [he,Finset.sum_ite_eq,Finset.mem_univ,if_true]

omit [Fintype R] [Fintype Y] [Fintype A] [Fintype B] [Fintype T] in
theorem observation_assemble (P : R → X → Z → T) (z : Bool) (c : Ctx R d)
    (m x : Config (d+1)) (b : MatrixIn (d+1)) (v : LatentLabel R d × T) :
    π.observation P z (c,assemble m x (matrixFlip b)) v =
      if (c,m) = v.1 then π.rawRun P c.1
        (visibleA c.2 m x,setEntry c.2 z b,visibleB c.2 m x) v.2 else 0 := by
  simp only [observation,marksOf_assemble,rawFive_assemble]

def originalJoint (ν : R → ℝ) (P : R → X → Z → T) (z : Bool) :
    LatentLabel R d × T → ℝ :=
  mixture (original (ctxLaw ν)) (π.observation P z)

def reweightedJoint (ν : R → ℝ) (P : R → X → Z → T) (z : Bool) :
    LatentLabel R d × T → ℝ :=
  mixture (reweighted (ctxLaw ν) (fun c => c.2)) (π.observation P z)

omit [Fintype Y] [Fintype A] [Fintype B] [Fintype T] in
theorem originalJoint_eq (ν : R → ℝ) (P : R → X → Z → T) (z : Bool) :
    π.originalJoint ν P z = tagged (latentPrior ν) (fun l => π.conditional P l.1 l.2 z) := by
  classical
  funext v
  unfold originalJoint mixture original
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc,← Finset.mul_sum]
  have he (c : Ctx R d) := fair_split_values (G := d+1) (fun w => π.observation P z (c,w) v)
  simp_rw [he]
  simp only [observation_assemble]
  calc
    _ = ∑ l : LatentLabel R d, if l = v.1 then latentPrior ν l * π.conditional P l.1 l.2 z v.2 else 0 := by
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases h : (c,m) = v.1
      · simp only [h,if_true,latentPrior,conditional,mixture, mul_assoc]
        have hm := congrFun (mixture_swap (matrixPrior (d+1)) (prior (d+1))
          (fun b x => π.rawRun P c.1 (visibleA c.2 m x,setEntry c.2 z b,visibleB c.2 m x))) v.2
        simp only [mixture] at hm
        rw [hm]
      · simp [h]
    _ = _ := by
      simp [tagged]

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem tv_originalJoint (ν : R → ℝ) (hν : IsLaw ν) (P : R → X → Z → T) :
    tv (π.originalJoint ν P false) (π.originalJoint ν P true) =
      ∑ c : Ctx R d, ctxLaw ν c * (∑ m, prior (d+1) m *
        tv (π.conditional P c m false) (π.conditional P c m true)) := by
  rw [π.originalJoint_eq,π.originalJoint_eq,tagged_tv (latentPrior_law hν), Fintype.sum_prod_type]
  simp only [latentPrior,mul_assoc,← Finset.mul_sum]

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem tv_reweightedJoint (hd : 0 < d) {ν : R → ℝ} (hν : IsLaw ν) (P : R → X → Z → T)
    (z : Bool) :
    tv (π.reweightedJoint ν P z) (π.originalJoint ν P z) ≤ Real.sqrt (6*(d:ℝ)+25) / d / 2 :=
  tv_reweighted_kernel hd (ctxLaw_law hν) (fun c => c.2) _ (π.observation_law P z)

omit [Fintype B] in
theorem forcedJoint_eq [DecidableEq Y] [DecidableEq A] (ν : R → ℝ) (z : Bool) :
    π.reweightedJoint ν π.transcript z =
      push (fun w : Label R d × (Y × A) => (forcedLatent w.1,w.2))
        (tagged (labelLaw ν) (fun t => (π.transfer t).atSite false z)) := by
  classical
  rw [mixture_tagged_push]
  funext v
  unfold reweightedJoint mixture
  rw [reweighted_expect_overwrite,label_average]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun k _ => congrArg (ctxLaw ν c / (d:ℝ)^2 * ·) ?_
  rw [fair_split_values]
  refine Finset.sum_congr rfl fun m _ => congrArg (prior (d+1) m * ·) ?_
  simp only [overwrite_assemble,observation_assemble]
  by_cases he : forcedLatent (c,k,m) = v.1
  · have he' : (c,put (inactive c.2 k).1 (inactive c.2 k).2 (true,true) m) = v.1 := he
    simp only [he,he',if_true]
    rw [π.forced_original]
    exact congrFun (mixture_swap (matrixPrior (d+1)) (prior (d+1)) (fun b x =>
      π.rawRun π.transcript c.1
        (visibleA c.2 (put (inactive c.2 k).1 (inactive c.2 k).2 (true,true) m)
          (put (inactive c.2 k).1 (inactive c.2 k).2 (true,true) x),
         setEntry c.2 z (setEntry (inactive c.2 k) false b),
         visibleB c.2 (put (inactive c.2 k).1 (inactive c.2 k).2 (true,true) m)
          (put (inactive c.2 k).1 (inactive c.2 k).2 (true,true) x)))) v.2
  · have he' : (c,put (inactive c.2 k).1 (inactive c.2 k).2 (true,true) m) ≠ v.1 := he
    simp [he,he']

omit [Fintype R] [DecidableEq R] [Fintype Y] [Fintype A] [Fintype B] in
theorem budget_nonneg_local (P : R → X → Z → T) (c : Ctx R d) (m : Config d) :
    0 ≤ infoBits (rawLaw c m false) (π.rawRun P c.1) :=
  infoBits_nonneg _ _ (rawLaw_law ..).nonneg (rawLaw_law ..).mass
    (fun _ => (π.rawRun_law ..).nonneg) (fun _ => (π.rawRun_law ..).mass)

omit [DecidableEq R] [Fintype Y] [Fintype A] [Fintype B] in
theorem budget_nonneg {ν : R → ℝ} (hν : IsLaw ν) (P : R → X → Z → T) :
    0 ≤ π.budget ν P := by
  unfold budget
  exact Finset.sum_nonneg fun c _ => mul_nonneg ((ctxLaw_law hν).nonneg c)
    (Finset.sum_nonneg fun m _ => mul_nonneg ((prior_law _).nonneg m) (π.budget_nonneg_local P c m))

/-- v7 Lemma 2, quantitative conclusion for the original raw input
distribution, with full latent marks and final simultaneous transmission.
Only the two zero-input information budgets are assumptions. -/
theorem lemma2 [DecidableEq Y] [DecidableEq A] (hd : 2 ≤ d) {ν : R → ℝ} (hν : IsLaw ν) {L S : ℝ}
    (hL : π.budget ν π.pre ≤ L) (hS : π.budget ν π.full ≤ S) :
    tv (π.originalJoint ν π.full false) (π.originalJoint ν π.full true) ≤
      30 * (Real.sqrt (L/d) + Real.sqrt S/d + 1/Real.sqrt d) := by
  have hd' : 0 < d := by omega
  have hL0 := (π.budget_nonneg hν π.pre).trans hL
  have hS0 := (π.budget_nonneg hν π.full).trans hS
  have hT := (π.budget_transcript_le_full ν hν).trans hS
  have hF : tv (π.originalJoint ν π.full false) (π.originalJoint ν π.full true) =
      tv (π.originalJoint ν π.transcript false) (π.originalJoint ν π.transcript true) := by
    rw [π.tv_originalJoint ν hν,π.tv_originalJoint ν hν]
    simp only [π.conditional_full_tv]
  rw [hF]
  have h₀ := π.tv_reweightedJoint hd' hν π.transcript false
  have h₁ := π.tv_reweightedJoint hd' hν π.transcript true
  have h₂ : tv (π.reweightedJoint ν π.transcript false) (π.reweightedJoint ν π.transcript true) ≤
      2 * Real.sqrt (320 * Real.log 2 * L/d) + Real.sqrt (32 * Real.log 2 * S)/d := by
    rw [π.forcedJoint_eq,π.forcedJoint_eq]
    exact (tv_push _ _ _).trans (π.transfer_average_bound hd' hν hL hT)
  have htri := tv_triangle (π.originalJoint ν π.transcript false)
    (π.reweightedJoint ν π.transcript false) (π.originalJoint ν π.transcript true)
  have htri' := tv_triangle (π.reweightedJoint ν π.transcript false)
    (π.reweightedJoint ν π.transcript true) (π.originalJoint ν π.transcript true)
  rw [tv_symm (π.originalJoint ν π.transcript false) (π.reweightedJoint ν π.transcript false)] at htri
  apply le_trans _ (base_constant (d := d) (by exact_mod_cast hd) hL0 hS0)
  linarith only [h₀,h₁,h₂,htri,htri']

/-- Equivalent statement with the conditioning by all the original marks
made explicit in both the hypotheses and the conclusion. -/
theorem lemma2_conditional [DecidableEq Y] [DecidableEq A] (hd : 2 ≤ d)
    {ν : R → ℝ} (hν : IsLaw ν) {L S : ℝ}
    (hL : π.fullMarksBudget ν π.pre ≤ L) (hS : π.fullMarksBudget ν π.full ≤ S) :
    ∑ c : Ctx R d, ctxLaw ν c * (∑ m, prior (d+1) m *
      tv (mixture (rawFullLaw c m false) (π.rawRun π.full c.1))
         (mixture (rawFullLaw c m true) (π.rawRun π.full c.1))) ≤
      30 * (Real.sqrt (L/d) + Real.sqrt S/d + 1/Real.sqrt d) := by
  rw [π.fullMarksBudget_eq] at hL hS
  simp_rw [← π.conditional_eq_raw]
  rw [← π.tv_originalJoint ν hν]
  exact π.lemma2 hd hν hL hS

end Proc
end
end Reach285.Base
