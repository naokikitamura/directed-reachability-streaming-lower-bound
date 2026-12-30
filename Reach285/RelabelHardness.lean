import Reach285.LogicalSupport
import Reach285.Lemma3

/-! Raw-input relabelling preserves the generic communication hardness
property. This is needed because the graph uses uncurried A arrays. -/
namespace Reach285.RecGraph
noncomputable section
open OutputGap

variable {Θ I J I' J' R X Y Z T : Type}
  [Fintype Θ] [Fintype I] [Fintype J] [Fintype I'] [Fintype J']
  [Fintype R] [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]

omit [Fintype Θ] [Fintype J] [Fintype J'] [Fintype R] [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] in
theorem mixture_reindex (e : I ≃ I') (μ : I → ℝ) (K : I' → Y → ℝ) :
    mixture (fun i => μ (e.symm i)) K = mixture μ (fun i => K (e i)) := by
  funext y
  unfold mixture
  calc
    _ = ∑ i, μ (e.symm (e i))*K (e i) y :=
      (Equiv.sum_comp e (fun i => μ (e.symm i)*K i y)).symm
    _ = _ := by simp

omit [Fintype Θ] [Fintype J] [Fintype J'] [Fintype R] [Fintype X] [Fintype Z] [Fintype T] in
theorem info_reindex (e : I ≃ I') (μ : I → ℝ) (K : I' → Y → ℝ) :
    infoBits (fun i => μ (e.symm i)) K = infoBits μ (fun i => K (e i)) := by
  unfold infoBits
  rw [mixture_reindex e μ K]
  calc
    _ = ∑ i, μ (e.symm (e i))*klBits (K (e i)) (mixture μ (fun j => K (e j))) :=
      (Equiv.sum_comp e (fun i => μ (e.symm i)*klBits (K i) (mixture μ (fun j => K (e j))))).symm
    _ = _ := by simp

def pullKernels (e : I ≃ I') (f : J ≃ J') (κ : LocalKernels R I' J' X Z) :
    LocalKernels R I J X Z where
  f r i := κ.f r (e i)
  g r j := κ.g r (f j)
  f_law r i := κ.f_law r (e i)
  g_law r j := κ.g_law r (f j)

omit [Fintype Y] in
theorem relabel_budget (D : InputFamily Θ I J) (e : I ≃ I') (f : J ≃ J')
    (κ : LocalKernels R I' J' X Z) (ν : R → ℝ) (p : R → X → Z → T) :
    (relabelFamily D e f).budget κ ν p = D.budget (pullKernels e f κ) ν p := by
  unfold InputFamily.budget condInfoBits
  apply Finset.sum_congr rfl
  intro t _
  congr 1
  exact info_reindex (Equiv.prodCongr e f) (D.raw false t.1) (κ.run p t.2)

omit [Fintype R] [Fintype Y] [Fintype T] in
theorem relabel_obs (D : InputFamily Θ I J) (e : I ≃ I') (f : J ≃ J')
    (κ : LocalKernels R I' J' X Z) (ν : R → ℝ) (p : R → X → Z → T) (z : Bool) :
    (relabelFamily D e f).obs κ ν p z = D.obs (pullKernels e f κ) ν p z := by
  funext x
  unfold InputFamily.obs tagged
  congr 1
  exact congrFun (mixture_reindex (Equiv.prodCongr e f) (D.raw z x.1.1) (κ.run p x.1.2)) x.2

omit [Fintype R] [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] in
theorem relabel_Hu (D : InputFamily Θ I J) (e : I ≃ I') (f : J ≃ J')
    {u r : Nat} {M : Nat → ℝ} {eps : ℝ} (h : Hu D u r M eps) :
    Hu (relabelFamily D e f) u r M eps := by
  intro R X Z P C A B _ _ _ _ _ _ _ ν κ π hν hu hM
  have hb (i : Nat) (hi : i ≤ r) := hM i hi
  simp_rw [relabel_budget] at hb
  rw [relabel_obs,relabel_obs]
  exact h R X Z P C A B ν (pullKernels e f κ) π hν hu hb

omit [Fintype I'] [Fintype J'] [Fintype R] [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] in
theorem Hu_error_mono (D : InputFamily Θ I J) {u r : Nat} {M : Nat → ℝ}
    {e e' : ℝ} (h : Hu D u r M e) (hle : e ≤ e') : Hu D u r M e' := by
  intro R X Z P C A B _ _ _ _ _ _ _ ν κ π hν hu hM
  exact (h R X Z P C A B ν κ π hν hu hM).trans hle

end
end Reach285.RecGraph
