import Reach285.Independent
import Reach285.Move

/-! v7 p.5. A fair matrix of independent entries, with an arbitrary channel
conditioned on the public analysis variable. The reweighted law on (F,entry)
may correlate the entry with F, subject to the indicated density bound. -/
namespace Reach285
noncomputable section
open OutputGap Independent Reweight

variable {d : Nat} {Θ Y : Type} [Fintype Θ] [Fintype Y]

def randomSite (d : Nat) (μ : Θ → ℝ) (u : Θ × Site d) : ℝ := μ u.1 / (d:ℝ)^2

theorem randomSite_law (hd : 0 < d) {μ : Θ → ℝ} (hμ : IsLaw μ) :
    IsLaw (randomSite d μ) := by
  constructor
  · intro u; exact div_nonneg (hμ.nonneg _) (sq_nonneg _)
  · rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl ?_) hμ.mass
    intro t _
    simp only [randomSite, Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    field_simp

theorem randomSite_average (μ : Θ → ℝ) (c : Θ → Site d → ℝ) :
    ∑ u, randomSite d μ u * c u.1 u.2 =
      (∑ i, ∑ t, μ t * c t i)/(d:ℝ)^2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm (f := fun i t => μ t * c t i)]
  simp only [randomSite, div_mul_eq_mul_div, Finset.sum_div]

abbrev MatrixIn (d : Nat) := Site d → Bool

def matrixPrior (d : Nat) : MatrixIn d → ℝ :=
  prodMass (A := fun _ : Site d => Bool) (fun _ => fairBit)

def entryChannel (K : Θ → MatrixIn d → Y → ℝ) (u : Θ × Site d) : Bool → Y → ℝ :=
  coordLaw (A := fun _ : Site d => Bool) (fun _ => fairBit) (K u.1) u.2

omit [Fintype Θ] in
theorem entryChannel_law {K : Θ → MatrixIn d → Y → ℝ} (hK : ∀ t x, IsLaw (K t x))
    (u : Θ × Site d) (b : Bool) : IsLaw (entryChannel K u b) := by
  refine ⟨coordLaw_nonneg (A := fun _ : Site d => Bool) (fun _ => fairBit) _
    (fun _ => fairBit_law.nonneg) (fun x => (hK _ x).nonneg) _ b, ?_⟩
  exact coordLaw_sum (A := fun _ : Site d => Bool) (fun _ => fairBit) _
    (fun _ => fairBit_law.mass) (fun x => (hK _ x).mass) (by norm_num [fairBit])

theorem matrix_information {μ : Θ → ℝ} (hμ : IsLaw μ)
    {K : Θ → MatrixIn d → Y → ℝ} (hK : ∀ t x, IsLaw (K t x)) :
    ∑ u, randomSite d μ u * infoBits fairBit (entryChannel K u) ≤
      condInfoBits μ (fun _ => matrixPrior d) K / (d:ℝ)^2 := by
  rw [randomSite_average μ (fun t i => infoBits fairBit (entryChannel K (t,i)))]
  exact div_le_div_of_nonneg_right
    (sum_condInfoBits_le (A := fun _ : Site d => Bool) μ (fun _ _ => fairBit) K
      hμ.nonneg (fun _ _ => fairBit_law.nonneg) (fun t x => (hK t x).nonneg)) (sq_nonneg _)

theorem matrix_average (hd : 0 < d) {μ : Θ → ℝ} {ν : Θ × Site d → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) (hdom : ∀ u, ν u ≤ 16 * randomSite d μ u)
    {K : Θ → MatrixIn d → Y → ℝ} (hK : ∀ t x, IsLaw (K t x))
    {S : ℝ} (hS : condInfoBits μ (fun _ => matrixPrior d) K ≤ S) :
    ∑ u, ν u * tv (entryChannel K u false) (entryChannel K u true) ≤
      Real.sqrt (32 * Real.log 2 * S) / d := by
  have hs := (matrix_information hμ hK).trans (div_le_div_of_nonneg_right hS (sq_nonneg (d:ℝ)))
  have hc : 0 ≤ 2 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le
  refine (average_cost (randomSite_law hd hμ) hν (by norm_num) hc hdom
    (fun u => fairBit_information _ (entryChannel_law hK u)) hs).trans_eq ?_
  rw [show 2 * Real.log 2 * (16 * (S / (d:ℝ)^2)) = 32 * Real.log 2 * S / (d:ℝ)^2 by ring,
    Real.sqrt_div' _ (sq_nonneg (d:ℝ)), Real.sqrt_sq (by positivity)]

end
end Reach285
