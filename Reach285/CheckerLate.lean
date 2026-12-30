import Reach285.CheckerBudget

/-! Late budget of the actual corrected checker protocol. -/
namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap SelectFamily CheckerEmbedding CheckerBudget
open Correction ChangeProtocol ChangeSampling ChangeLaw

namespace CheckerLate
set_option synthInstance.maxSize 4096
variable {G H S L I J U V R X Z P C D E : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype R] [Fintype X] [Fintype Z] [Fintype P] [Fintype C] [Fintype D] [Fintype E]
  [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq D] [DecidableEq E]

abbrev GroupContext (G H S L R : Type) := G × CheckerEmbedding.Context G H S L R

def groupWeight (A : InputFamily S I J) (B : InputFamily L U V) (ν : R → ℝ)
    (v : GroupContext G H S L R) : ℝ := uniform G v.1 * weight A B ν v.2

theorem groupWeight_law (A : InputFamily S I J) (B : InputFamily L U V)
    {ν : R → ℝ} (hν : IsLaw ν) (hg : 0 < Fintype.card G) :
    IsLaw (groupWeight (G := G) (H := H) A B ν) :=
  product_law (uniform_law hg) (weight_law (H := H) A B hν hg)

def seedOf (v : GroupContext G H S L R) (x : H) : CheckSeed G H S L R :=
  ⟨(v.1,x),(fun j => v.2.2.2.1 j.1,(v.2.1,(v.2.2.1,v.2.2.2.2)))⟩

def swap (G H S L R : Type) : GroupContext G H S L R ≃ GroupContext G H S L R where
  toFun v := (v.2.1,(v.1,v.2.2))
  invFun v := (v.2.1,(v.1,v.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem swap_mass (A : InputFamily S I J) (B : InputFamily L U V) (ν : R → ℝ)
    (v : GroupContext G H S L R) :
    groupWeight A B ν (swap G H S L R v) = groupWeight A B ν v := by
  let a := prodMass (fun _ => A.latent) v.2.2.1 *
      (prodMass (fun _ => B.latent) v.2.2.2.1 * ν v.2.2.2.2)
  change uniform G v.2.1 * (uniform G v.1 * a) = uniform G v.1 * (uniform G v.2.1 * a)
  ring

def centralLaw (N c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H)
    (v : GroupContext G H S L R) (q : G × H → U × V) : ChangeLaw.Record N c n P C D E → ℝ :=
  recordChannel N c n A κ π pad (seedOf v x₀) q

theorem centralLaw_law (N c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H)
    (v : GroupContext G H S L R) (q : G × H → U × V) : IsLaw (centralLaw N c n A κ π pad x₀ v q) :=
  recordChannel_law N c n A κ π pad (seedOf v x₀) q

/-- The full C record channel cannot depend on candidate x_* or its
latent value beyond what is contained in C. -/
theorem record_at (N c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H)
    (t : L × CheckSeed G H S L R) (q : G × H → U × V) :
    recordChannel N c n A κ π pad t.2 q =
      centralLaw N c n A κ π pad x₀
        ((fullEquiv G H S L R t).1.1,(fullEquiv G H S L R t).2) q := rfl

theorem record_budget {N c n : Nat} (hn : 0 < n) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H) :
    B.budget (corrected N c A B κ π) (seedLaw B (extraLaw A ν)) ((correctedRounds N c π pad).trace (c+n)) ≤
      condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1))
        (centralLaw N c n A κ π pad x₀) / Fintype.card H := by
  classical
  let K := fun (v : GroupContext G H S L R) q => push encodeRecord (centralLaw N c n A κ π pad x₀ v q)
  have he (t : L × CheckSeed G H S L R) (q : G × H → U × V) :
      (correctedCentral N c A κ π).run ((correctedRounds N c π pad).trace (c+n)) t.2 (arrayEquiv _ _ _ q) =
        K ((fullEquiv G H S L R t).1.1,(fullEquiv G H S L R t).2) q := by
    rw [CheckerEmbedding.late hn A κ π pad t.2 q,record_at N c n A κ π pad x₀ t q]
  have hL (v : GroupContext G H S L R) (q : G × H → U × V) : IsLaw (K v q) :=
    push_isLaw _ (centralLaw_law N c n A κ π pad x₀ v q)
  have hb := budget_le_group A B (correctedCentral N c A κ π) ((correctedRounds N c π pad).trace (c+n))
    ((correctedRounds N c π pad).prefix_rect (c+n)) ν hν hg K he hL
  apply hb.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold condInfoBits
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_
    ((groupWeight_law (H := H) A B hν hg).nonneg v)
  exact infoBits_push_output_le encodeRecord
    (prodLaw (fun k => B.raw_law false (v.2.2.2.1 k))) (centralLaw_law N c n A κ π pad x₀ v)

theorem comparison_group_budget (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (i : Nat) :
    condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1))
      (fun v => comparison A κ (π.trace i) v.2) ≤ (family A B hg hh).budget κ ν (π.trace i) := by
  have he : condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1))
      (fun v => comparison A κ (π.trace i) v.2) =
      condInfoBits (weight A B ν) (fun v => prodMass (bZero B v.2.2.1)) (comparison A κ (π.trace i)) := by
    unfold condInfoBits
    simp only [groupWeight,Fintype.sum_prod_type (α₁ := G) (α₂ := CheckerEmbedding.Context G H S L R),
      mul_assoc,← Finset.mul_sum,← Finset.sum_mul,(uniform_law hg).mass,one_mul]
  rw [he]
  exact comparison_budget A B hg hh κ ν hν (π.trace i)

theorem true_group_budget (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (i : Nat) :
    condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1))
      (fun v => comparison A κ (π.trace i) (v.1,v.2.2)) ≤ (family A B hg hh).budget κ ν (π.trace i) := by
  have he : condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1))
      (fun v => comparison A κ (π.trace i) (v.1,v.2.2)) =
      condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1))
        (fun v => comparison A κ (π.trace i) v.2) := by
    unfold condInfoBits
    rw [← Equiv.sum_comp (swap G H S L R)
      (fun v => groupWeight A B ν v * infoBits (prodMass (bZero B v.2.2.2.1))
        (comparison A κ (π.trace i) v.2))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [swap_mass]
    rfl
  rw [he]
  exact comparison_group_budget A B hg hh κ ν hν π i

/-- Pushforward of a rectangular-law trace along a deterministic map. -/
theorem rect_map {T W : Type} [Fintype T] [Fintype W] [DecidableEq T] [DecidableEq W]
    (f : T → W) (μ : X → ℝ) (ν : Z → ℝ) (p : X → Z → T) :
    push f (rectLaw μ ν p) = rectLaw μ ν (fun a b => f (p a b)) := by
  rw [rectLaw_push,push_comp,rectLaw_push]
  rfl

/-- The old-prefix information is at most the budget of every later
parent prefix, even if the supplied numerical bound is not monotone. -/
theorem parent_prefix_mono (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E)
    (c j : Nat) (hc : c ≤ j) :
    (family A B hg hh).budget κ ν (π.trace c) ≤ (family A B hg hh).budget κ ν (π.trace j) := by
  classical
  unfold InputFamily.budget condInfoBits
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_
    (((family A B hg hh).context_law hν).nonneg t)
  have he (q : ((G → I) × (G × H → U)) × ((G → J) × (G × H → V))) :
      push (takePrefix c pad) (κ.run (π.trace j) t.2 q) = κ.run (π.trace c) t.2 q := by
    unfold LocalKernels.run
    rw [rect_map]
    congr 1
    funext a b
    exact takePrefix_trace π pad t.2 a b c j hc
  have h := infoBits_push_output_le (takePrefix c pad) ((family A B hg hh).raw_law false t.1)
    (κ.run_law (π.trace j) t.2)
  simpa only [he] using h

def truePair (c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E)
    (v : GroupContext G H S L R) (q : G × H → U × V) :
    History P C D E c × History P C D E (c+n) → ℝ :=
  push (fun t => (takePrefix c pad t,t)) (comparison A κ (π.trace (c+n)) (v.1,v.2.2) q)

theorem truePair_law (c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E)
    (v : GroupContext G H S L R) (q : G × H → U × V) : IsLaw (truePair c n A κ π pad v q) :=
  push_isLaw _ (comparison_law A κ (π.trace (c+n)) (v.1,v.2.2) q)

theorem truePair_rect (c n : Nat) (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (π : Rounds R X Z P C D E) (pad : C × D × E) (x₀ : H)
    (v : GroupContext G H S L R) (q : G × H → U × V) :
    truePair c n A κ π pad v q =
      rectLaw ((central A trueGroup κ).f (seedOf v x₀) (arrayEquiv _ _ _ q).1)
        ((central A trueGroup κ).g (seedOf v x₀) (arrayEquiv _ _ _ q).2)
        (fun a b => (π.trace c (parentSeed (seedOf v x₀)) a b,
          π.trace (c+n) (parentSeed (seedOf v x₀)) a b)) := by
  have he := central_run A trueGroup κ (π.trace (c+n)) (π.prefix_rect (c+n)) (seedOf v x₀) q
  change _ = _
  unfold truePair
  rw [show comparison A κ (π.trace (c+n)) (v.1,v.2.2) q = _ from he.symm]
  unfold LocalKernels.run
  rw [rect_map]
  congr 1
  funext a b
  rw [takePrefix_trace π pad _ _ _ c (c+n) (by omega)]

theorem pair_budget (c n : Nat) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E) :
    condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1)) (truePair c n A κ π pad) ≤
      (family A B hg hh).budget κ ν (π.trace (c+n)) := by
  refine le_trans ?_ (true_group_budget A B hg hh κ ν hν π (c+n))
  unfold condInfoBits
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_
    ((groupWeight_law (H := H) A B hν hg).nonneg v)
  exact infoBits_push_output_le (fun t => (takePrefix c pad t,t))
    (prodLaw (fun k => B.raw_law false (v.2.2.2.1 k)))
    (comparison_law A κ (π.trace (c+n)) (v.1,v.2.2))

set_option maxHeartbeats 400000 in
/-- Equation (2), late side: full information accounting for the actual
checker, not an assumed abstract corrected law. -/
theorem late_joint_bound {c n m : Nat} (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E)
    (x₀ : H) (a₀ : X) (b₀ : Z) {M : ℝ}
    (hM : (family A B hg hh).budget κ ν (π.trace (c+n)) ≤ M) :
    jointCondInfo (productJoint (groupWeight A B ν) (fun v => bZero B v.2.2.2.1)
        (centralLaw (2^m) c n A κ π pad x₀)) ≤ 2*M + (8*m+64 : Nat) + 2 := by
  classical
  let w := groupWeight (G := G) (H := H) A B ν
  let μ := fun v : GroupContext G H S L R => bZero B v.2.2.2.1
  let K := centralLaw (L := L) (2^m) c n A κ π pad x₀
  let TK := truePair (L := L) c n A κ π pad
  let sim := productJoint w μ K
  let trueLaw := productJoint w μ TK
  have hw : IsLaw w := groupWeight_law (G := G) (H := H) A B hν hg
  have hm (v : GroupContext G H S L R) (i : G × H) : IsLaw (μ v i) := B.raw_law false _
  have hK : ∀ v q, IsLaw (K v q) := centralLaw_law (L := L) (2^m) c n A κ π pad x₀
  have hL : ∀ v q, IsLaw (TK v q) := truePair_law (L := L) c n A κ π pad
  have hsim : IsLaw sim := by
    change IsLaw (fun (r : (G × H → U × V) × GroupContext G H S L R × ChangeLaw.Record (2^m) c n P C D E) => w r.2.1 * (prodMass (μ r.2.1) r.1 * K r.2.1 r.1 r.2.2))
    constructor
    · exact fun r => mul_nonneg (hw.nonneg _) (mul_nonneg ((prodLaw (hm r.2.1)).nonneg _) ((hK _ _).nonneg _))
    · simp only [Fintype.sum_prod_type (α₁ := G × H → U × V),
        Fintype.sum_prod_type (α₁ := GroupContext G H S L R),← Finset.mul_sum,(hK _ _).mass,mul_one]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,(prodLaw (hm _)).mass,mul_one,hw.mass]
  have htrue : IsLaw trueLaw := by
    change IsLaw (fun (r : (G × H → U × V) × GroupContext G H S L R × History P C D E c × History P C D E (c+n)) => w r.2.1 * (prodMass (μ r.2.1) r.1 * TK r.2.1 r.1 r.2.2))
    constructor
    · exact fun r => mul_nonneg (hw.nonneg _) (mul_nonneg ((prodLaw (hm r.2.1)).nonneg _) ((hL _ _).nonneg _))
    · simp only [Fintype.sum_prod_type (α₁ := G × H → U × V),
        Fintype.sum_prod_type (α₁ := GroupContext G H S L R),← Finset.mul_sum,(hL _ _).mass,mul_one]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,(prodLaw (hm _)).mass,mul_one,hw.mass]
  have hdom (u : (G × H → U × V) × (GroupContext G H S L R × History P C D E c) × History P C D E (c+n)) :
      simSlice sim true u ≤ JointInfo.condThird trueLaw u := by
    rcases u with ⟨q,⟨v,t⟩,h⟩
    change (∑ j, w v * (prodMass (μ v) q * K v q (t,true,h,j))) ≤
      w v * (prodMass (μ v) q * TK v q (t,h))
    simp only [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hw.nonneg v)
    apply mul_le_mul_of_nonneg_left _ ((prodLaw (hm v)).nonneg q)
    unfold K centralLaw recordChannel TK
    rw [truePair_rect c n A κ π pad x₀ v q]
    exact accepted_domination (2^m) c n (by positivity) π pad _
      ((central A trueGroup κ).f_law ..) ((central A trueGroup κ).g_law ..)
      ((central A fakeGroup κ).f_law ..) ((central A fakeGroup κ).g_law ..) t h
  let pad' := fun v : GroupContext G H S L R × History P C D E c =>
    resume π pad (parentSeed (seedOf v.1 x₀)) a₀ b₀ false v.2 n
  have hpad (q : G × H → U × V) (v : GroupContext G H S L R × History P C D E c)
      (h : History P C D E (c+n)) (hv : h ≠ pad' v) : simSlice sim false (q,v,h) = 0 := by
    change (∑ j, w v.1 * (prodMass (μ v.1) q * K v.1 q (v.2,false,h,j))) = 0
    simp only [← Finset.mul_sum]
    unfold K centralLaw recordChannel
    rw [rejected_padding (2^m) c n π pad _ _ _ _ _ v.2 h a₀ b₀ hv,mul_zero,mul_zero]
  have hd : JointInfo.dropLast sim = productJoint w μ (fun v => comparison A κ (π.trace c) v.2) := by
    funext r
    rcases r with ⟨q,v,t⟩
    change (∑ j : Bool × History P C D E (c+n) × (Code (2^m) × Code (2^m)),
      w v * (prodMass (μ v) q * K v q (t,j))) =
      w v * (prodMass (μ v) q * comparison A κ (π.trace c) v.2 q t)
    simp only [← Finset.mul_sum,Fintype.sum_prod_type (α₁ := Bool)
      (α₂ := History P C D E (c+n) × (Code (2^m) × Code (2^m))),
      Fintype.sum_prod_type (α₁ := History P C D E (c+n)) (α₂ := Code (2^m) × Code (2^m))]
    apply congrArg (w v * ·)
    apply congrArg (prodMass (μ v) q * ·)
    unfold K centralLaw recordChannel
    rw [old_marginal (2^m) c n π pad _ ((central A trueGroup κ).f_law ..) ((central A trueGroup κ).g_law ..)]
    have he := central_run A fakeGroup κ (π.trace c) (π.prefix_rect c) (seedOf v x₀) q
    exact congrFun he t
  have hMc : jointCondInfo (JointInfo.dropLast sim) ≤ M := by
    rw [hd,show productJoint w μ (fun v => comparison A κ (π.trace c) v.2) =
      fun r => w r.2.1 * (prodMass (μ r.2.1) r.1 * comparison A κ (π.trace c) r.2.1.2 r.1 r.2.2) from rfl,
      jointCondInfo_kernel _ _ _ hw.nonneg (fun v => prodLaw (hm v)) (fun v q => comparison_law A κ (π.trace c) v.2 q)]
    exact (comparison_group_budget A B hg hh κ ν hν π c).trans
      ((parent_prefix_mono A B hg hh κ ν hν π pad c (c+n) (by omega)).trans hM)
  have hMj : jointCondInfo trueLaw ≤ M := by
    change jointCondInfo (fun r => w r.2.1 * (prodMass (μ r.2.1) r.1 * TK r.2.1 r.1 r.2.2)) ≤ M
    rw [jointCondInfo_kernel _ _ _ hw.nonneg (fun v => prodLaw (hm v)) hL]
    exact (pair_budget c n A B hg hh κ ν hν π pad).trans hM
  have hwidth : Fintype.card (Code (2^m) × Code (2^m)) ≤ 2^(3*m+1+ (3*m+1)) :=
    (code_fits m).pair (code_fits m)
  have hb := correction_information_budget hsim htrue hdom pad' hpad hwidth hMc hMj le_rfl
  change jointCondInfo sim ≤ _
  apply hb.trans
  push_cast
  linarith only [show (0:ℝ) ≤ m by positivity]

end CheckerLate
end
end Reach285
