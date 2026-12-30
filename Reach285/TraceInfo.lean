import Reach285.Marginal
import Reach285.InfoChain

/-! Information budgets for all prefixes of the root protocol, and the
    conditional-TV form of its remaining lower-bound obligation. -/
namespace Reach285
noncomputable section
open OutputGap

variable {Θ X : Type} [Fintype Θ] [Fintype X] {B W q : Nat}

theorem trace_condInfo_le (ν : Θ → ℝ) (μ : Θ → X → ℝ) (K : Θ → X → Trace B W q → ℝ)
    (hν : ∀ a, 0 ≤ ν a) (hν1 : ∑ a, ν a = 1)
    (hμ : ∀ a x, 0 ≤ μ a x) (hμ1 : ∀ a, ∑ x, μ a x = 1)
    (hK : ∀ a x y, 0 ≤ K a x y) (hK1 : ∀ a x, ∑ y, K a x y = 1) :
    condInfoBits ν μ K ≤ (traceWidth B W q : ℝ) :=
  condInfoBits_le_width ν μ K hν hν1 hμ hμ1 hK hK1 (trace_fits B W q)

/-- Every prefix satisfies the *same* final budget. The bound is uniform in the
    input law and works even for stochastic channels to the prefix alphabet. -/
theorem trace_prefix_condInfo_le {i bits : Nat} (hi : i ≤ q) (hw : traceWidth B W q ≤ bits)
    (ν : Θ → ℝ) (μ : Θ → X → ℝ) (K : Θ → X → Trace B W i → ℝ)
    (hν : ∀ a, 0 ≤ ν a) (hν1 : ∑ a, ν a = 1)
    (hμ : ∀ a x, 0 ≤ μ a x) (hμ1 : ∀ a, ∑ x, μ a x = 1)
    (hK : ∀ a x y, 0 ≤ K a x y) (hK1 : ∀ a x, ∑ y, K a x y = 1) :
    condInfoBits ν μ K ≤ (bits : ℝ) := by
  have hle : traceWidth B W i ≤ traceWidth B W q :=
    Nat.add_le_add_left (Nat.mul_le_mul_left W hi) _
  exact (trace_condInfo_le ν μ K hν hν1 hμ hμ1 hK hK1).trans
    (Nat.cast_le.mpr (hle.trans hw))

variable {n : Nat} {s t : Fin n} {z : Bool} [DecidableEq Θ]

def Samples.latentLaw (D : Samples s t z) (θ : D.X → Θ) : Θ → ℝ :=
  law D.μ (fun i (_ : Unit) => θ i)

omit [Fintype Θ] in
theorem Samples.latent_nonneg (D : Samples s t z) (θ : D.X → Θ) (a : Θ) :
    0 ≤ D.latentLaw θ a :=
  law_nonneg _ _ D.nonneg a

theorem Samples.latent_sum (D : Samples s t z) (θ : D.X → Θ) :
    ∑ a, D.latentLaw θ a = 1 := sum_law _ _ D.mass

theorem Samples.sum_joint_at (D : Samples s t z) (θ : D.X → Θ) (π : Alternating B W)
    (q : Nat) (a : Θ) :
    ∑ y, D.jointLaw θ π q (a, y) = D.latentLaw θ a := by
  have he : push Prod.fst (D.jointLaw θ π q) = D.latentLaw θ := by
    rw [Samples.jointLaw, push_law]
    rfl
  conv_rhs => rw [← he, push, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp

/-- For a null context take the unconditional law, which is always normalized. -/
def Samples.condTrace (D : Samples s t z) (θ : D.X → Θ) (π : Alternating B W)
    (q : Nat) (a : Θ) (y : Trace B W q) : ℝ :=
  if D.latentLaw θ a = 0 then D.traceLaw π q y
  else D.jointLaw θ π q (a, y) / D.latentLaw θ a

omit [Fintype Θ] in
theorem Samples.condTrace_nonneg (D : Samples s t z) (θ : D.X → Θ) (π : Alternating B W)
    (q : Nat) (a : Θ) (y : Trace B W q) : 0 ≤ D.condTrace θ π q a y := by
  rw [Samples.condTrace]
  split
  · exact law_nonneg _ _ D.nonneg _
  exact div_nonneg (law_nonneg _ _ D.nonneg _) (D.latent_nonneg θ a)

theorem Samples.condTrace_sum (D : Samples s t z) (θ : D.X → Θ) (π : Alternating B W)
    (q : Nat) (a : Θ) : ∑ y, D.condTrace θ π q a y = 1 := by
  by_cases h : D.latentLaw θ a = 0
  · simp only [Samples.condTrace, if_pos h]
    exact sum_law _ _ D.mass
  simp only [Samples.condTrace, if_neg h, ← Finset.sum_div, D.sum_joint_at, div_self h]

theorem Samples.joint_factor (D : Samples s t z) (θ : D.X → Θ) (π : Alternating B W)
    (q : Nat) :
    D.jointLaw θ π q = fun u => D.latentLaw θ u.1 * D.condTrace θ π q u.1 u.2 := by
  funext ⟨a,y⟩
  by_cases h : D.latentLaw θ a = 0
  · rw [h, zero_mul]
    have hz := (D.sum_joint_at θ π q a).trans h
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => law_nonneg _ _ D.nonneg _)).mp hz
      y (Finset.mem_univ _)
  rw [Samples.condTrace, if_neg h, mul_div_cancel₀ _ h]

theorem trace_tv_joint_eq_average (D₀ : Samples s t false) (D₁ : Samples s t true)
    (θ₀ : D₀.X → Θ) (θ₁ : D₁.X → Θ) (hθ : D₀.latentLaw θ₀ = D₁.latentLaw θ₁)
    (π : Alternating B W) (q : Nat) :
    tv (D₀.jointLaw θ₀ π q) (D₁.jointLaw θ₁ π q) =
      ∑ a, D₀.latentLaw θ₀ a * tv (D₀.condTrace θ₀ π q a) (D₁.condTrace θ₁ π q a) := by
  rw [D₀.joint_factor, D₁.joint_factor, ← hθ]
  exact tv_joint _ (D₀.latent_nonneg θ₀) _ _

theorem hardPair_of_avg_trace (D₀ : Samples s t false) (D₁ : Samples s t true)
    (θ₀ : D₀.X → Θ) (θ₁ : D₁.X → Θ) {rounds bits : Nat}
    (hθ : D₀.latentLaw θ₀ = D₁.latentLaw θ₁)
    (h : ∀ (B W q : Nat) (π : Alternating B W), q+1 ≤ rounds → traceWidth B W q ≤ bits →
      ∑ a, D₀.latentLaw θ₀ a * tv (D₀.condTrace θ₀ π q a) (D₁.condTrace θ₁ π q a) ≤
        (1:ℝ)/6) :
    HardPair D₀ D₁ rounds bits := by
  apply hardPair_of_joint D₀ D₁ θ₀ θ₁
  intro B W q π hr hw
  rw [trace_tv_joint_eq_average D₀ D₁ θ₀ θ₁ hθ]
  exact h B W q π hr hw

end
end Reach285
