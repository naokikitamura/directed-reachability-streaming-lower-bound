import Reach285.BaseProtocol

/-! Information budgets are on the visible raw inputs and full latent marks,
not on the extra independent sampling bits or the private random tapes. -/
namespace Reach285
noncomputable section
open Reweight Matching OutputGap

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

theorem klBits_push_le [DecidableEq V] (f : U → V) {p q : U → ℝ}
    (hp : ∀ u, 0 ≤ p u) (hq : ∀ u, 0 ≤ q u) (hs : ∀ u, 0 < p u → 0 < q u) :
    klBits (push f p) (push f q) ≤ klBits p q := by
  unfold klBits
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  rw [← Finset.sum_fiberwise Finset.univ f (fun u => p u * Real.log (p u / q u))]
  apply Finset.sum_le_sum
  intro v _
  exact log_sum_ineq (Finset.univ.filter (fun u => f u = v)) p q
    (fun u _ => hp u) (fun u _ => hq u) (fun u _ => hs u)

omit [Fintype W] in
theorem push_mixture [DecidableEq W] (f : U → W) (μ : V → ℝ) (K : V → U → ℝ) :
    push f (mixture μ K) = mixture μ (fun v => push f (K v)) := by
  funext w
  simp only [push, mixture, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem infoBits_push_output_le [DecidableEq W] (f : V → W) {μ : U → ℝ} {K : U → V → ℝ}
    (hμ : IsLaw μ) (hK : ∀ u, IsLaw (K u)) :
    infoBits μ (fun u => push f (K u)) ≤ infoBits μ K := by
  unfold infoBits
  rw [← push_mixture f μ K]
  apply Finset.sum_le_sum
  intro u _
  rcases (hμ.nonneg u).eq_or_lt with he | he
  · simp [← he]
  apply mul_le_mul_of_nonneg_left _ he.le
  exact klBits_push_le f (hK u).nonneg (mixture_nonneg μ K hμ.nonneg (fun v => (hK v).nonneg))
    (fun _ hv => mixture_pos μ K hμ.nonneg (fun v => (hK v).nonneg) he hv)

omit [Fintype W] in
theorem push_comp [DecidableEq V] [DecidableEq W] (f : U → V) (g : V → W) (μ : U → ℝ) :
    push g (push f μ) = push (g ∘ f) μ := by
  funext w
  have he := push_expect f μ (fun v => if g v = w then (1:ℝ) else 0)
  simpa only [mul_ite,mul_one,mul_zero,← Finset.sum_filter,Function.comp_apply,push] using he


namespace Base
namespace Proc
variable {d : Nat} {R X Z Y A B : Type}
  [Fintype R] [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B]
variable (π : Proc d R X Z Y A B)

/-- The full array is retained in the original latent data. -/
def rawFullLaw (t : Ctx R d) (m : Config (d+1)) (z : Bool) : Raw d → ℝ :=
  push (fun w : MatrixIn (d+1) × Config (d+1) =>
    (visibleA t.2 m w.2, setEntry t.2 z w.1, visibleB t.2 m w.2))
    (fun w => matrixPrior (d+1) w.1 * prior (d+1) w.2)

omit [Fintype R] in
theorem rawFullLaw_eq (t : Ctx R d) (m : Config (d+1)) (z : Bool) :
    rawFullLaw t m z = rawLaw t (shrink t.2 m) z := by
  funext w
  rw [rawFullLaw, rawLaw, push, push, Finset.sum_filter, Finset.sum_filter]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [visibleA_shrink, visibleB_shrink, rawPrior, pairRaw, ← mul_ite_zero, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he := active_ignore t.2 (fun x =>
    if (extend t.2 (true,true) (alice (shrink t.2 m) x), setEntry t.2 z b,
        extend t.2 (true,true) (bob (shrink t.2 m) x)) = w then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at he
  rw [he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split <;> simp_all

def fullMarksBudget {T : Type} [Fintype T] (ν : R → ℝ) (P : R → X → Z → T) : ℝ :=
  ∑ t : Ctx R d, ctxLaw ν t * (∑ m, prior (d+1) m *
    infoBits (rawFullLaw t m false) (π.rawRun P t.1))

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem fullMarksBudget_eq {T : Type} [Fintype T] (ν : R → ℝ) (P : R → X → Z → T) :
    π.fullMarksBudget ν P = π.budget ν P := by
  simp only [fullMarksBudget, budget, rawFullLaw_eq]
  exact Finset.sum_congr rfl fun t _ => congrArg (ctxLaw ν t * ·)
    (active_ignore t.2 (fun m => infoBits (rawLaw t m false) (π.rawRun P t.1)))

omit [Fintype R] [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B] in
theorem rawLaw_law (t : Ctx R d) (m : Config d) (z : Bool) :
    IsLaw (rawLaw t m z) := by
  constructor
  · intro w
    exact Finset.sum_nonneg (fun u _ => (rawPrior_law d).nonneg u)
  · unfold rawLaw
    have h := push_expect
      (fun w : MatrixIn (d+1) × Config d => pairRaw t m w.2 w.1 z) (rawPrior d) (fun _ => (1:ℝ))
    simpa only [mul_one, (rawPrior_law d).mass] using h

omit [Fintype R] in
theorem rawRun_transcript (r : R) (w : Raw d) [DecidableEq Y] [DecidableEq A] [DecidableEq B] :
    π.rawRun π.transcript r w = push Prod.fst (π.rawRun π.full r w) := by
  simp only [rawRun,rectLaw_push,push_comp,Function.comp_def,full,addRight]

theorem budget_transcript_le_full (ν : R → ℝ) (hν : IsLaw ν) :
    π.budget ν π.transcript ≤ π.budget ν π.full := by
  classical
  unfold budget
  refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ ((ctxLaw_law hν).nonneg t)
  refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ ((prior_law d).nonneg m)
  have he : π.rawRun π.transcript t.1 = fun w => push Prod.fst (π.rawRun π.full t.1 w) :=
    funext (fun w => π.rawRun_transcript t.1 w)
  rw [he]
  exact infoBits_push_output_le Prod.fst (rawLaw_law _ _ _) (π.rawRun_law π.full t.1)


end Proc
end Base
end
end Reach285
