import Reach285.Reduction

/-! The analyst may include the latent variable in the compared laws at the
root. The protocol never receives this variable. -/
namespace Reach285
noncomputable section
namespace OutputGap

variable {X Y Z R : Type*} [Fintype X] [Fintype Y] [Fintype R]
  [DecidableEq Z]

def push (f : Y → Z) (p : Y → ℝ) (z : Z) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y => f y = z), p y

theorem tv_push [Fintype Z] (f : Y → Z) (p q : Y → ℝ) :
    tv (push f p) (push f q) ≤ tv p q := by
  unfold tv push
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ z, ∑ y ∈ Finset.univ.filter (fun y => f y = z), |p y - q y| := by
      apply Finset.sum_le_sum
      intro z _
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_fiberwise Finset.univ f (fun y => |p y - q y|)

theorem push_law [DecidableEq Y] (μ : X → ℝ) (g : X → R → Y) (f : Y → Z) :
    push f (law μ g) = law μ (fun x r => f (g x r)) := by
  funext z
  rw [push, law_event]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, law]

/-- Common mixing weights: TV of the joint laws is average conditional TV. -/
theorem tv_joint (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (p q : X → Y → ℝ) :
    tv (fun u : X × Y => μ u.1 * p u.1 u.2) (fun u => μ u.1 * q u.1 u.2) =
      ∑ x, μ x * tv (p x) (q x) := by
  unfold tv
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro x _
  simp only [← mul_sub, abs_mul, abs_of_nonneg (hμ x), ← Finset.mul_sum, mul_div_assoc]

end OutputGap

variable {n B W : Nat} {s t : Fin n} {z : Bool} {Θ : Type} [Fintype Θ] [DecidableEq Θ]

def Samples.jointLaw (D : Samples s t z) (θ : D.X → Θ) (π : Alternating B W) (q : Nat) :
    Θ × Trace B W q → ℝ :=
  OutputGap.law D.μ (fun i (_ : Unit) => (θ i, π.trace q (D.alice i) (D.bob i)))

theorem Samples.forget_latent (D : Samples s t z) (θ : D.X → Θ)
    (π : Alternating B W) (q : Nat) :
    OutputGap.push Prod.snd (D.jointLaw θ π q) = D.traceLaw π q := by
  rw [Samples.jointLaw, OutputGap.push_law]
  rfl

theorem hardPair_of_joint (D₀ : Samples s t false) (D₁ : Samples s t true)
    (θ₀ : D₀.X → Θ) (θ₁ : D₁.X → Θ) {rounds bits : Nat}
    (h : ∀ (B W q : Nat) (π : Alternating B W), q+1 ≤ rounds → traceWidth B W q ≤ bits →
      OutputGap.tv (D₀.jointLaw θ₀ π q) (D₁.jointLaw θ₁ π q) ≤ (1:ℝ)/6) :
    HardPair D₀ D₁ rounds bits := by
  intro B W q π hr hw
  rw [← D₀.forget_latent θ₀, ← D₁.forget_latent θ₁]
  exact (OutputGap.tv_push Prod.snd _ _).trans (h B W q π hr hw)

end
end Reach285
