import Reach285.Entropy

/-! Chain rule for a finite input and a finite transcript. The auxiliary variable
    may be a latent variable, a public seed, or another coordinate of the input. -/
namespace Reach285
noncomputable section
variable {Θ X Y : Type} [Fintype Θ] [Fintype X] [Fintype Y]

/-- I(X;Y | Θ), with input and transcript laws given by successive kernels. -/
def condInfoBits (ν : Θ → ℝ) (μ : Θ → X → ℝ) (K : Θ → X → Y → ℝ) : ℝ :=
  ∑ t, ν t * infoBits (μ t) (K t)

theorem condInfoBits_le_width (ν : Θ → ℝ) (μ : Θ → X → ℝ) (K : Θ → X → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hν1 : ∑ t, ν t = 1)
    (hμ : ∀ t x, 0 ≤ μ t x) (hμ1 : ∀ t, ∑ x, μ t x = 1)
    (hK : ∀ t x y, 0 ≤ K t x y) (hK1 : ∀ t x, ∑ y, K t x y = 1)
    {w : Nat} (hcard : Fintype.card Y ≤ 2^w) : condInfoBits ν μ K ≤ (w : ℝ) := by
  calc
    _ ≤ ∑ t, ν t * (w : ℝ) := Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (infoBits_le_width _ _ (hμ t) (hμ1 t) (hK t) (hK1 t) hcard) (hν t)
    _ = _ := by rw [← Finset.sum_mul, hν1, one_mul]

omit [Fintype Y] in
theorem mixture_joint (ν : Θ → ℝ) (μ : Θ → X → ℝ) (K : Θ → X → Y → ℝ) :
    mixture (fun a : Θ × X => ν a.1 * μ a.1 a.2) (fun a => K a.1 a.2) =
      mixture ν (fun t => mixture (μ t) (K t)) := by
  funext y
  simp only [mixture, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- I((Θ,X);Y) = I(Θ;Y) + I(X;Y | Θ). -/
theorem infoBits_chain (ν : Θ → ℝ) (μ : Θ → X → ℝ) (K : Θ → X → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hμ : ∀ t x, 0 ≤ μ t x) (hK : ∀ t x y, 0 ≤ K t x y) :
    infoBits (fun a : Θ × X => ν a.1 * μ a.1 a.2) (fun a => K a.1 a.2) =
      infoBits ν (fun t => mixture (μ t) (K t)) + condInfoBits ν μ K := by
  rw [infoBits_eq_entropy_sub (fun a : Θ × X => ν a.1 * μ a.1 a.2) (fun a => K a.1 a.2)
        (fun a => mul_nonneg (hν a.1) (hμ a.1 a.2))
        (fun a => hK a.1 a.2), mixture_joint,
      infoBits_eq_entropy_sub ν _ hν (fun t => mixture_nonneg _ _ (hμ t) (hK t))]
  simp only [condInfoBits, fun t => infoBits_eq_entropy_sub _ _ (hμ t) (hK t),
    Fintype.sum_prod_type, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  ring

theorem condInfoBits_le_joint (ν : Θ → ℝ) (μ : Θ → X → ℝ) (K : Θ → X → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hν1 : ∑ t, ν t = 1)
    (hμ : ∀ t x, 0 ≤ μ t x) (hμ1 : ∀ t, ∑ x, μ t x = 1)
    (hK : ∀ t x y, 0 ≤ K t x y) (hK1 : ∀ t x, ∑ y, K t x y = 1) :
    condInfoBits ν μ K ≤
      infoBits (fun a : Θ × X => ν a.1 * μ a.1 a.2) (fun a => K a.1 a.2) := by
  rw [infoBits_chain ν μ K hν hμ hK]
  exact le_add_of_nonneg_left (infoBits_nonneg _ _ hν hν1
    (fun t => mixture_nonneg _ _ (hμ t) (hK t))
    (fun t => mixture_sum _ _ (hμ1 t) (hK1 t)))

omit [Fintype X] in
/-- Mixing both sides with common weights cannot increase average KL. -/
theorem klBits_mixture_le (ν : Θ → ℝ) (p q : Θ → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hp : ∀ t y, 0 ≤ p t y) (hq : ∀ t y, 0 ≤ q t y)
    (hs : ∀ t y, 0 < p t y → 0 < q t y) :
    klBits (mixture ν p) (mixture ν q) ≤ ∑ t, ν t * klBits (p t) (q t) := by
  simp only [klBits, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  refine Finset.sum_le_sum ?_
  intro y _
  have hs' (t : Θ) (_ : t ∈ Finset.univ) (ht : 0 < ν t * p t y) : 0 < ν t * q t y := by
    have hv := pos_of_mul_pos_left ht (hp t y)
    exact mul_pos hv (hs t y (pos_of_mul_pos_right ht (hν t)))
  refine (log_sum_ineq Finset.univ (fun t => ν t * p t y) (fun t => ν t * q t y)
    (fun t _ => mul_nonneg (hν t) (hp t y))
    (fun t _ => mul_nonneg (hν t) (hq t y)) hs').trans_eq ?_
  refine Finset.sum_congr rfl ?_
  intro t _
  rcases (hν t).eq_or_lt with h | h
  · simp [← h]
  rw [mul_div_mul_left _ _ h.ne', mul_assoc]

omit [Fintype Y] in
theorem mixture_swap (ν : Θ → ℝ) (μ : X → ℝ) (K : Θ → X → Y → ℝ) :
    mixture μ (fun x => mixture ν (fun t => K t x)) =
      mixture ν (fun t => mixture μ (K t)) := by
  funext y
  simp only [mixture, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

/-- Independent inputs Θ and X. Marginalizing Θ out of the channel can only
    decrease the information available about X. -/
theorem infoBits_le_cond_indep (ν : Θ → ℝ) (μ : X → ℝ) (K : Θ → X → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ t x y, 0 ≤ K t x y) :
    infoBits μ (fun x => mixture ν (fun t => K t x)) ≤ condInfoBits ν (fun _ => μ) K := by
  simp only [infoBits, condInfoBits, Finset.mul_sum]
  rw [mixture_swap ν μ K]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum ?_
  intro x _
  rcases (hμ x).eq_or_lt with h | h
  · simp [← h]
  have hle := klBits_mixture_le ν (fun t => K t x) (fun t => mixture μ (K t)) hν
    (fun t => hK t x) (fun t => mixture_nonneg _ _ hμ (hK t))
    (fun t _ => mixture_pos _ _ hμ (hK t) h)
  refine (mul_le_mul_of_nonneg_left hle h.le).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _

/-- Superadditivity for two independent inputs, with the same channel for all terms. -/
theorem infoBits_superadd (ν : Θ → ℝ) (μ : X → ℝ) (K : Θ → X → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ t x y, 0 ≤ K t x y) :
    infoBits ν (fun t => mixture μ (K t)) + infoBits μ (fun x => mixture ν (fun t => K t x)) ≤
      infoBits (fun a : Θ × X => ν a.1 * μ a.2) (fun a => K a.1 a.2) := by
  rw [infoBits_chain ν (fun _ => μ) K hν (fun _ => hμ) hK]
  exact add_le_add le_rfl (infoBits_le_cond_indep ν μ K hν hμ hK)

end
end Reach285
