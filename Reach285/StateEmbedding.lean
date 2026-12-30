import Reach285.SelectFamily

/-! Insertion into a product in which the other coordinates may have
specified states. The external latent coordinate is still absent from
the public seed. -/
namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling

namespace StateEmbedding

variable {ι Θ I J R X Z T : Type}
  [Fintype ι] [DecidableEq ι] [Fintype Θ] [Fintype I] [Fintype J]
  [Fintype X] [Fintype Z]

def kernels (D : InputFamily Θ I J)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (state : R → ι → Bool) :
    LocalKernels (Seed ι Θ R) I J X Z where
  f s a := mixture (prodMass (fun j => D.left (state s.2.2 j.1) (s.2.1 j)))
    (fun w => κ.f s.2.2 (merge s.1 a w))
  g s b := mixture (prodMass (fun j => D.right (state s.2.2 j.1) (s.2.1 j)))
    (fun w => κ.g s.2.2 (merge s.1 b w))
  f_law s _ := (prodLaw (fun j => D.left_law (state s.2.2 j.1) (s.2.1 j))).mix (fun _ => κ.f_law ..)
  g_law s _ := (prodLaw (fun j => D.right_law (state s.2.2 j.1) (s.2.1 j))).mix (fun _ => κ.g_law ..)

theorem run_inserted (D : InputFamily Θ I J)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (state : R → ι → Bool)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r))
    (s : Seed ι Θ R) (a : I × J) (μ : ι → I × J → ℝ)
    (hrest : ∀ (j : {j : ι // j ≠ s.1}) (x : I × J),
      μ j.1 x = D.raw (state s.2.2 j.1) (s.2.1 j) x) :
    (kernels D κ state).run (fun s => p s.2.2) s a =
      insertedChannel μ (fun x => κ.run p s.2.2 (arrayEquiv ι I J x)) s.1 a := by
  funext y
  change rectLaw (mixture (prodMass (fun j => D.left (state s.2.2 j.1) (s.2.1 j)))
      (fun w => κ.f s.2.2 (merge s.1 a.1 w)))
    (mixture (prodMass (fun j => D.right (state s.2.2 j.1) (s.2.1 j)))
      (fun w => κ.g s.2.2 (merge s.1 a.2 w))) (p s.2.2) y = _
  rw [rectLaw_mix_product _ _ _ _ (hp s.2.2)]
  unfold insertedChannel
  rw [← Equiv.sum_comp (arrayEquiv {j : ι // j ≠ s.1} I J).symm]
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  change prodMass (fun j => D.left (state s.2.2 j.1) (s.2.1 j)) w *
    (prodMass (fun j => D.right (state s.2.2 j.1) (s.2.1 j)) v *
      rectLaw (κ.f s.2.2 (merge s.1 a.1 w)) (κ.g s.2.2 (merge s.1 a.2 v)) (p s.2.2) y) =
    restMass μ s.1 (fun j => (w j,v j)) *
      κ.run p s.2.2 (arrayEquiv ι I J (merge s.1 a (fun j => (w j,v j)))) y
  rw [merge_pairs]
  simp only [LocalKernels.run,restMass,hrest,InputFamily.raw,Finset.prod_mul_distrib,prodMass]
  ring

end StateEmbedding

namespace IsLaw
variable {A : Type} [Fintype A]

theorem type_nonempty {μ : A → ℝ} (h : IsLaw μ) : Nonempty A := by
  by_contra he
  have : IsEmpty A := not_nonempty_iff.mp he
  simpa using h.mass

end IsLaw

variable {A T : Type} [Fintype A] [Fintype T]

omit [Fintype T] in
theorem mixture_constant {μ : A → ℝ} (h : IsLaw μ) (q : T → ℝ) :
    mixture μ (fun _ => q) = q := by
  funext t
  simp only [mixture,← Finset.sum_mul,h.mass,one_mul]

theorem infoBits_constant {μ : A → ℝ} (h : IsLaw μ) (q : T → ℝ) :
    infoBits μ (fun _ => q) = 0 := by
  unfold infoBits
  rw [mixture_constant h]
  have hkl : klBits q q = 0 := by
    unfold klBits
    apply div_eq_zero_iff.mpr
    left
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : q t = 0 <;> simp [ht,div_self]
  simp [hkl]

end
end Reach285
