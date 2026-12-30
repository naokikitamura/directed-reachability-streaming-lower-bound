import Reach285.Entropy
import Reach285.Hellinger
import Reach285.Rectangle

/-! v7, equation (1b). Two sites are fixed, and the other private data
may have arbitrary independent distributions on the two sides. -/
namespace Reach285
noncomputable section
open OutputGap

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem IsLaw.mix {μ : X → ℝ} {K : X → Y → ℝ} (hμ : IsLaw μ) (hK : ∀ i, IsLaw (K i)) :
    IsLaw (mixture μ K) :=
  ⟨mixture_nonneg _ _ hμ.nonneg (fun i => (hK i).nonneg),
    mixture_sum _ _ hμ.mass (fun i => (hK i).mass)⟩

theorem IsLaw.info_nonneg {μ : X → ℝ} {K : X → Y → ℝ}
    (hμ : IsLaw μ) (hK : ∀ i, IsLaw (K i)) : 0 ≤ infoBits μ K :=
  infoBits_nonneg _ _ hμ.nonneg hμ.mass (fun i => (hK i).nonneg) (fun i => (hK i).mass)

theorem IsLaw.rect {τ : Type} [Fintype τ] {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) (P : X → Y → τ) : IsLaw (rectLaw μ ν P) :=
  ⟨rectLaw_nonneg hμ.nonneg hν.nonneg P, rectLaw_normalized hμ.mass hν.mass P⟩

theorem hellingerSq_via_center {p q r : Y → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (hr : IsLaw r) (hs : ∀ y, 0 < p y → 0 < r y) (ht : ∀ y, 0 < q y → 0 < r y) :
    hellingerSq p q ≤ Real.log 2 * (klBits p r + klBits q r) := by
  have a : hellingerSq p r ≤ Real.log 2 * klBits p r / 2 :=
    hellingerSq_le_kl p r hp.nonneg hr.nonneg hp.mass hs
  have b : hellingerSq q r ≤ Real.log 2 * klBits q r / 2 :=
    hellingerSq_le_kl q r hq.nonneg hr.nonneg hq.mass ht
  have h := hellinger_triangle hp hr hq
  have hu := pow_le_pow_left₀ (show 0 ≤ hellinger p q from Real.sqrt_nonneg _) h 2
  have h2 := sq_nonneg (hellinger p r - hellinger r q)
  rw [hellingerSq_comm q r] at b
  nlinarith only [a, b, hu, h2, hellinger_squared hp hq, hellinger_squared hp hr,
    hellinger_squared hr hq]

namespace TwoSite

abbrev Pair := Bool × Bool

def unif : Pair → ℝ := fun _ => 1/4

theorem unif_law : IsLaw unif := by
  constructor
  · intro i; norm_num [unif]
  · norm_num [unif, Fintype.sum_prod_type, Fintype.sum_bool]

theorem corners_le (f : Pair → ℝ) (hf : ∀ u, 0 ≤ f u) :
    f (false,false) + f (true,true) ≤ 4 * ∑ u, unif u * f u := by
  simp only [unif, Fintype.sum_prod_type, Fintype.sum_bool]
  linarith [hf (false,true), hf (true,false)]

/-- The cost of comparing the two extreme settings in a four-way fair experiment. -/
theorem corners_hellinger (K : Pair → Y → ℝ) (hK : ∀ u, IsLaw (K u)) :
    hellingerSq (K (false,false)) (K (true,true)) ≤ 4 * Real.log 2 * infoBits unif K := by
  have h := unif_law.mix hK
  have hs (u : Pair) (y : Y) (hy : 0 < K u y) : 0 < mixture unif K y :=
    mixture_pos unif K unif_law.nonneg (fun i => (hK i).nonneg)
      (x := u) (by norm_num [unif]) hy
  have hn (u : Pair) := klBits_nonneg _ _ (hK u).nonneg h.nonneg (hK u).mass h.mass (hs u)
  refine (hellingerSq_via_center (hK _) (hK _) h (hs _) (hs _)).trans ?_
  have hδ := corners_le (fun u => klBits (K u) (mixture unif K)) hn
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hδ (Real.log_pos (by norm_num : (1:ℝ) < 2)).le

/-- The analytic part of the switch, with the exact factor 5 before converting
squared Hellinger to squared TV. -/
theorem switch_sq {p₀₀ p₁₀ p₀₁ p₁₁ : Y → ℝ} (h₀₀ : IsLaw p₀₀) (h₁₀ : IsLaw p₁₀)
    (h₀₁ : IsLaw p₀₁) (h₁₁ : IsLaw p₁₁) (h : ∀ y, p₀₀ y * p₁₁ y = p₁₀ y * p₀₁ y) :
    (tv p₁₀ p₁₁)^2 ≤ 10 * (hellingerSq p₀₀ p₁₀ + hellingerSq p₀₀ p₀₁) := by
  have ht := hellinger_triangle h₁₀ h₀₀ h₁₁
  rw [hellinger_cut_paste _ _ _ _ h] at ht
  have hu : hellinger p₁₀ p₁₁ ≤ 2 * hellinger p₁₀ p₀₀ + hellinger p₀₀ p₀₁ := by
    linarith [hellinger_triangle h₁₀ h₀₀ h₀₁]
  have hsq := pow_le_pow_left₀ (show 0 ≤ hellinger p₁₀ p₁₁ from Real.sqrt_nonneg _) hu 2
  have hv : tv p₁₀ p₁₁ ^ 2 ≤ 2 * hellingerSq p₁₀ p₁₁ :=
    tv_sq_le_two_hellingerSq _ _ h₁₀.nonneg h₁₁.nonneg h₁₀.mass h₁₁.mass
  rw [hellingerSq_comm p₀₀ p₁₀]
  nlinarith only [hv, hsq, hellinger_squared h₁₀ h₁₁, hellinger_squared h₁₀ h₀₀,
    hellinger_squared h₀₀ h₀₁, sq_nonneg (hellinger p₁₀ p₀₀ - 2 * hellinger p₀₀ p₀₁)]


/-- A true mark assigns that site to Alice. The same fair pair u supplies
one private bit at each site, and the unmarked party receives zero there. -/
def channel {τ : Type} (μ : Pair → X → ℝ) (ν : Pair → Y → ℝ) (P : X → Y → τ)
    (σ u : Pair) : τ → ℝ :=
  rectLaw (μ (σ.1 && u.1, σ.2 && u.2)) (ν (!σ.1 && u.1, !σ.2 && u.2)) P

variable {τ : Type} [Fintype τ] {μ : Pair → X → ℝ} {ν : Pair → Y → ℝ}
  {P : X → Y → τ}

/-- Expected information cost over the two independent fair marks. -/
def cost (μ : Pair → X → ℝ) (ν : Pair → Y → ℝ) (P : X → Y → τ) : ℝ :=
  ∑ σ, unif σ * infoBits unif (channel μ ν P σ)

theorem cost_nonneg (hμ : ∀ u, IsLaw (μ u)) (hν : ∀ u, IsLaw (ν u)) (P : X → Y → τ) :
    0 ≤ cost μ ν P :=
  Finset.sum_nonneg fun σ _ => mul_nonneg (unif_law.nonneg σ)
    (unif_law.info_nonneg (K := channel μ ν P σ) (fun _ => (hμ _).rect (hν _) P))

/-- v7 (1b). This uses the actual average of four informations. The two
mixed-mark cases are dropped only by nonnegativity. No cost for the
artificial double-active input is assumed. -/
theorem switch_information_sq (hμ : ∀ u, IsLaw (μ u)) (hν : ∀ u, IsLaw (ν u))
    (hP : Rectangular P) :
    tv (rectLaw (μ (true,true)) (ν (false,false)) P)
       (rectLaw (μ (true,true)) (ν (true,true)) P) ^ 2 ≤
      160 * Real.log 2 * cost μ ν P := by
  have hK (σ u : Pair) : IsLaw (channel μ ν P σ u) := (hμ _).rect (hν _) P
  have hI := corners_le (fun σ => infoBits unif (channel μ ν P σ))
    (fun σ => unif_law.info_nonneg (hK σ))
  have hc := mul_le_mul_of_nonneg_left hI
    (show 0 ≤ Real.log 2 from (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
  have hA := corners_hellinger _ (hK (true,true))
  have hB := corners_hellinger _ (hK (false,false))
  have hs := switch_sq ((hμ (false,false)).rect (hν (false,false)) P)
    ((hμ (true,true)).rect (hν (false,false)) P)
    ((hμ (false,false)).rect (hν (true,true)) P)
    ((hμ (true,true)).rect (hν (true,true)) P) (rectLaw_cross hP _ _ _ _)
  change hellingerSq (rectLaw (μ (false,false)) (ν (false,false)) P)
    (rectLaw (μ (true,true)) (ν (false,false)) P) ≤
      4 * Real.log 2 * infoBits unif (channel μ ν P (true,true)) at hA
  change hellingerSq (rectLaw (μ (false,false)) (ν (false,false)) P)
    (rectLaw (μ (false,false)) (ν (true,true)) P) ≤
      4 * Real.log 2 * infoBits unif (channel μ ν P (false,false)) at hB
  unfold cost
  linarith only [hs, hA, hB, hc]

/-- The same bound after Alice's last message. -/
theorem switch_information {A : Type} [Fintype A] (hμ : ∀ u, IsLaw (μ u))
    (hν : ∀ u, IsLaw (ν u)) (hP : Rectangular P) (a : τ → X → A) :
    tv (rectLaw (μ (true,true)) (ν (false,false)) (addLeft P a))
       (rectLaw (μ (true,true)) (ν (true,true)) (addLeft P a)) ≤
      Real.sqrt (160 * Real.log 2 * cost μ ν P) := by
  rw [tv_rectLaw_addLeft hP (hμ _).nonneg]
  exact Real.le_sqrt_of_sq_le (switch_information_sq hμ hν hP)

end TwoSite
end
end Reach285
