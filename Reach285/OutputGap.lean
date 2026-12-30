import Reach285.Adaptive

/-! From a successful decision rule to total variation of finite transcript laws.
    The input spaces may differ, while the transcript, answer rule and uniform
    random space are shared. Inputs with zero mass are allowed. -/
namespace Reach285.OutputGap

variable {X X₀ X₁ R Y : Type*}

/-- Total variation on a finite alphabet. -/
noncomputable def tv [Fintype Y] (f g : Y → ℝ) : ℝ := (∑ y, |f y - g y|) / 2

/-- Weighted sum of empirical transcript probabilities over the uniform coins. -/
noncomputable def law [Fintype X] [Fintype R] [DecidableEq Y]
    (μ : X → ℝ) (play : X → R → Y) (y : Y) : ℝ :=
  ∑ x, μ x * (((Finset.univ.filter fun r => play x r = y).card : ℝ) / Fintype.card R)

section Law
variable [Fintype X] [Fintype R] [DecidableEq Y]

theorem law_nonneg (μ : X → ℝ) (play : X → R → Y) (hn : ∀ x, 0 ≤ μ x) (y : Y) :
    0 ≤ law μ play y := by
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hn x) (by positivity)

theorem law_event (μ : X → ℝ) (play : X → R → Y) (s : Finset Y) :
    ∑ y ∈ s, law μ play y =
      ∑ x, μ x * (((Finset.univ.filter fun r => play x r ∈ s).card : ℝ) / Fintype.card R) := by
  unfold law
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [← Finset.mul_sum, ← Finset.sum_div, ← Nat.cast_sum,
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ s (play x)]

theorem sum_law [Fintype Y] [Nonempty R] (μ : X → ℝ) (play : X → R → Y)
    (hs : ∑ x, μ x = 1) : ∑ y, law μ play y = 1 := by
  have hr : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := R)).ne'
  rw [law_event]
  simpa [div_self hr] using hs

/-- A strict lower bound for every input passes to the mixture. -/
theorem answer_mass_gt [Fintype Y] (μ : X → ℝ) (play : X → R → Y)
    (answer : Y → Bool) (b : Bool) (a : ℝ)
    (hn : ∀ x, 0 ≤ μ x) (hs : ∑ x, μ x = 1)
    (h : ∀ x, a < ((Finset.univ.filter fun r => answer (play x r) = b).card : ℝ) /
      Fintype.card R) :
    a < ∑ y ∈ Finset.univ.filter (fun y => answer y = b), law μ play y := by
  have hp : ∃ x, 0 < μ x := by
    by_contra! hneg
    have hz : ∑ x, μ x ≤ 0 := Finset.sum_nonpos (fun x _ => hneg x)
    linarith
  obtain ⟨x, hx⟩ := hp
  rw [law_event]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  calc
    a = ∑ i, μ i * a := by rw [← Finset.sum_mul, hs, one_mul]
    _ < _ := Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (hn i))
      ⟨x, Finset.mem_univ x, mul_lt_mul_of_pos_left (h x) hx⟩

end Law

/-- The two correct-answer probabilities sum to at most one plus TV. -/
theorem correct_sum_le [Fintype Y] (f g : Y → ℝ) (answer : Y → Bool)
    (hf : ∑ y, f y = 1) (hg : ∑ y, g y = 1) :
    (∑ y ∈ Finset.univ.filter (fun y => answer y = false), f y) +
    (∑ y ∈ Finset.univ.filter (fun y => answer y = true), g y) ≤ 1 + tv f g := by
  have h (y : Y) :
      2 * (if answer y = false then f y else 0) +
      2 * (if answer y = true then g y else 0) ≤ f y + g y + |f y - g y| := by
    cases answer y <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;>
      linarith [le_abs_self (f y - g y), neg_le_abs (f y - g y)]
  have hu := Finset.sum_le_sum (s := Finset.univ) fun y _ => h y
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hf, hg] at hu
  unfold tv
  linarith

theorem tv_gt_sixth [Fintype X₀] [Fintype X₁] [Fintype R] [Nonempty R]
    [Fintype Y] [DecidableEq Y] (μ₀ : X₀ → ℝ) (μ₁ : X₁ → ℝ)
    (play₀ : X₀ → R → Y) (play₁ : X₁ → R → Y) (answer : Y → Bool)
    (hn₀ : ∀ x, 0 ≤ μ₀ x) (hn₁ : ∀ x, 0 ≤ μ₁ x)
    (hs₀ : ∑ x, μ₀ x = 1) (hs₁ : ∑ x, μ₁ x = 1)
    (h₀ : ∀ x, (7:ℝ)/12 < ((Finset.univ.filter fun r => answer (play₀ x r) = false).card : ℝ) /
      Fintype.card R)
    (h₁ : ∀ x, (7:ℝ)/12 < ((Finset.univ.filter fun r => answer (play₁ x r) = true).card : ℝ) /
      Fintype.card R) :
    (1:ℝ)/6 < tv (law μ₀ play₀) (law μ₁ play₁) := by
  have p₀ := answer_mass_gt μ₀ play₀ answer false _ hn₀ hs₀ h₀
  have p₁ := answer_mass_gt μ₁ play₁ answer true _ hn₁ hs₁ h₁
  have h := correct_sum_le _ _ answer (sum_law μ₀ play₀ hs₀) (sum_law μ₁ play₁ hs₁)
  linarith

end Reach285.OutputGap
