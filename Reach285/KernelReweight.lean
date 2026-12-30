import Reach285.BaseBudget
import Reach285.ForceEvent

/-! A stochastic observation (including independent private randomness)
cannot increase the total-variation cost of reweighting the input law. -/
namespace Reach285
noncomputable section
open OutputGap

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

omit [Fintype W] in
theorem tv_kernel_le (p q : U → ℝ) (K : U → V → ℝ) (hK : ∀ u, IsLaw (K u)) :
    tv (mixture p K) (mixture q K) ≤ tv p q := by
  unfold tv mixture
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ = ∑ v, |∑ u, (p u - q u) * K u v| := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    _ ≤ ∑ v, ∑ u, |p u - q u| * K u v := by
      refine Finset.sum_le_sum fun v _ => ?_
      simpa only [abs_mul, abs_of_nonneg ((hK _).nonneg v)] using
        (Finset.abs_sum_le_sum_abs (s := Finset.univ) (f := fun u => (p u - q u) * K u v))
    _ = ∑ u, |p u - q u| := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (hK _).mass, mul_one]

omit [Fintype W] in
theorem mixture_tagged_push [DecidableEq W] [DecidableEq V] (μ : U → ℝ) (K : U → V → ℝ) (f : U → W) :
    push (fun w : U × V => (f w.1,w.2)) (tagged μ K) =
      mixture μ (fun u (v : W × V) => if f u = v.1 then K u v.2 else 0) := by
  classical
  funext vw
  rcases vw with ⟨v,w⟩
  rw [push,Finset.sum_filter,Fintype.sum_prod_type]
  unfold mixture tagged
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Prod.mk.injEq]
  by_cases h : f u = v
  · simp [h]
  · simp [h]

namespace Reweight

variable {d : Nat} {C T : Type} [Fintype C] [Fintype T]

/-- Pointwise expectation after forgetting the extra site. This statement
allows any real-valued statistic, not only deterministic observations. -/
theorem reweighted_expect_overwrite (ν : C → ℝ) (h : C → Site (d+1)) (f : C × Draw d → ℝ) :
    ∑ s, reweighted ν h s * f s =
      ∑ c, ∑ k : Site d, (ν c / (d:ℝ)^2) *
        (∑ w : Draw d, fair _ w * f (c,overwrite (needed (inactive (h c) k)) w)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  calc
    _ = ∑ w : Draw d, ∑ k : Site d, (ν c / (d:ℝ)^2) *
        (fair _ w * (32 * inactiveEvent (h c) k w * f (c,w))) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [reweighted,weighted_eq_mixture, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = ∑ k : Site d, ∑ w : Draw d, (ν c / (d:ℝ)^2) *
        (fair _ w * (32 * inactiveEvent (h c) k w * f (c,w))) := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, force_inactive (h c) k (fun w => f (c,w))]

theorem tv_reweighted_kernel (hd : 0 < d) {ν : C → ℝ} (hν : IsLaw ν)
    (h : C → Site (d+1)) (K : C × Draw d → T → ℝ) (hK : ∀ s, IsLaw (K s)) :
    tv (mixture (reweighted ν h) K) (mixture (original ν) K) ≤
      Real.sqrt (6*(d:ℝ)+25) / d / 2 := by
  apply (tv_kernel_le _ _ K hK).trans
  unfold reweighted original
  rw [tv_joint ν hν.nonneg (fun a => weighted (fair _) (inactiveEvent (h a)))
    (fun _ => fair (Coord (d+1)))]
  have hb (c : C) := (inactive_reweight hd (h c)).2.2
  calc
    _ ≤ ∑ c, ν c * (Real.sqrt ((6*(d:ℝ)+25)/(d:ℝ)^2)/2) :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hb c) (hν.nonneg c)
    _ = _ := by
      rw [← Finset.sum_mul,hν.mass,one_mul,Real.sqrt_div (by positivity),Real.sqrt_sq (by positivity)]

end Reweight
end
end Reach285
