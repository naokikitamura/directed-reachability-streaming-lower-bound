import Reach285.Rectangle

/-! v7, p. 7. Local posterior sampling and changes of the two input laws.
The ambient transcript map may be restricted along local maps, so a party's
consistency test does not require knowledge of the opposite restriction.
Everything here is conditional on the fixed public data and central inputs. -/
namespace Reach285
noncomputable section
attribute [local instance] Classical.propDecidable

variable {α β τ A B Z : Type*} {P : α → β → τ}

/-- An explicit certificate retaining the two *local* consistency tests. -/
structure RectSplit (P : α → β → τ) where
  left : τ → α → Prop
  right : τ → β → Prop
  exactFiber : ∀ t x y, P x y = t ↔ left t x ∧ right t y

def Rectangular.splitOn (hP : Rectangular P) (f : A → α) (g : B → β) :
    RectSplit (fun x y => P (f x) (g y)) where
  left t x := leftOK P t (f x)
  right t y := rightOK P t (g y)
  exactFiber t x y := hP.fiber t (f x) (g y)

def Rectangular.split (hP : Rectangular P) : RectSplit P :=
  hP.splitOn id id

section Local
variable [Fintype α] {μ : α → ℝ}

/-- A total local sampling rule. For a null conditioning event we use the
original law, without assigning any positive probability to that transcript. -/
def resample (μ : α → ℝ) (E : α → Prop) (x : α) : ℝ :=
  if massOn μ E = 0 then μ x else (if E x then μ x else 0) / massOn μ E

theorem resample_nonneg (hμ : ∀ x, 0 ≤ μ x) (E : α → Prop) (x : α) :
    0 ≤ resample μ E x := by
  rw [resample]
  split
  · exact hμ x
  · apply div_nonneg _ (massOn_nonneg hμ E)
    split
    · exact hμ x
    · exact le_rfl

theorem sum_resample (hμ : ∑ x, μ x = 1) (E : α → Prop) :
    ∑ x, resample μ E x = 1 := by
  by_cases h : massOn μ E = 0
  · simpa only [resample, if_pos h] using hμ
  · simp only [resample, if_neg h, ← Finset.sum_div]
    exact div_self h

theorem mass_mul_resample (hμ : ∀ x, 0 ≤ μ x) (E : α → Prop) (x : α) :
    massOn μ E * resample μ E x = if E x then μ x else 0 := by
  rw [resample]
  split
  · rename_i he
    have hn (i : α) (_ : i ∈ Finset.univ) : 0 ≤ (if E i then μ i else 0) := by
      split
      · exact hμ i
      · exact le_rfl
    have h : (if E x then μ x else 0) ≤ massOn μ E :=
      Finset.single_le_sum hn (Finset.mem_univ x)
    rw [he, zero_mul]
    exact le_antisymm (hn x (Finset.mem_univ x)) (h.trans_eq he)
  · rename_i he
    exact mul_div_cancel₀ _ he

end Local

namespace RectSplit
variable [Fintype α] [Fintype β] {μ : α → ℝ} {ν : β → ℝ}

theorem factor (d : RectSplit P) (u : α → ℝ) (v : β → ℝ) (t : τ) :
    rectLaw u v P t = massOn u (d.left t) * massOn v (d.right t) :=
  rectLaw_of_iff u v _ _ (d.exactFiber t)

/-- Exact conditional independence, written without division. The equality
also holds at a transcript of probability zero. -/
theorem posterior (d : RectSplit P) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (t : τ) (x : α) (y : β) :
    rectLaw μ ν P t * (resample μ (d.left t) x * resample ν (d.right t) y) =
      if P x y = t then μ x * ν y else 0 := by
  rw [d.factor, mul_mul_mul_comm, mass_mul_resample hμ, mass_mul_resample hν]
  by_cases hx : d.left t x <;> by_cases hy : d.right t y <;>
    simp [d.exactFiber t x y, hx, hy]

/-- The continuation may use the whole resampled private state. -/
theorem continuation (d : RectSplit P) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (k : τ → α → β → Z) (t : τ) (z : Z) :
    rectLaw μ ν P t *
      rectLaw (resample μ (d.left t)) (resample ν (d.right t)) (k t) z =
      rectLaw μ ν (fun x y => (P x y, k (P x y) x y)) (t,z) := by
  conv_lhs => rhs; unfold rectLaw
  conv_rhs => unfold rectLaw
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : k t x y = z
  · rw [if_pos h, d.posterior hμ hν]
    by_cases he : P x y = t <;> simp [he,h]
  · by_cases he : P x y = t <;> simp [he,h]

/-- A dominated accepted transcript law stays dominated through all joint
continuations, including later deterministic transcripts. -/
theorem accepted_le (d : RectSplit P) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    {a : τ → ℝ} (ha : ∀ t, a t ≤ rectLaw μ ν P t) (k : τ → α → β → Z) (t : τ) (z : Z) :
    a t * rectLaw (resample μ (d.left t)) (resample ν (d.right t)) (k t) z ≤
      rectLaw μ ν (fun x y => (P x y, k (P x y) x y)) (t,z) := by
  rw [← d.continuation hμ hν k t z]
  exact mul_le_mul_of_nonneg_right (ha t)
    (rectLaw_nonneg (resample_nonneg hμ _) (resample_nonneg hν _) _ _)

end RectSplit

/-- Local likelihood ratio, zero at a null denominator by convention. -/
def localRatio [Fintype α] (μ μ' : α → ℝ) (E : α → Prop) : ℝ :=
  massOn μ E / massOn μ' E

theorem localRatio_nonneg [Fintype α] {μ μ' : α → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hμ' : ∀ x, 0 ≤ μ' x) (E : α → Prop) :
    0 ≤ localRatio μ μ' E :=
  div_nonneg (massOn_nonneg hμ _) (massOn_nonneg hμ' _)

namespace RectSplit

def swap (d : RectSplit P) : RectSplit (fun y x => P x y) where
  left := d.right
  right := d.left
  exactFiber t y x := (d.exactFiber t x y).trans and_comm

variable [Fintype α] [Fintype β] {μ μ' : α → ℝ} {ν ν' : β → ℝ}

/-- No absolute continuity is assumed. On a null comparison fiber there
may be mass in the target experiment, which explains the inequality. -/
theorem change_left_le (d : RectSplit P) (μ' : α → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (t : τ) :
    rectLaw μ' ν P t * localRatio μ μ' (d.left t) ≤ rectLaw μ ν P t := by
  by_cases h : massOn μ' (d.left t) = 0
  · rw [localRatio, h, div_zero, mul_zero]
    exact rectLaw_nonneg hμ hν P t
  rw [d.factor, d.factor, localRatio, mul_right_comm, mul_div_cancel₀ _ h]

theorem expected_left_ratio_le [Fintype τ] (d : RectSplit P) (μ' : α → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (sμ : ∑ x, μ x = 1) (sν : ∑ y, ν y = 1) :
    ∑ t, rectLaw μ' ν P t * localRatio μ μ' (d.left t) ≤ 1 :=
  (Finset.sum_le_sum fun t _ => d.change_left_le μ' hμ hν t).trans_eq
    (rectLaw_normalized sμ sν P)

theorem expected_right_ratio_le [Fintype τ] (d : RectSplit P) (ν' : β → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (sμ : ∑ x, μ x = 1) (sν : ∑ y, ν y = 1) :
    ∑ t, rectLaw μ ν' P t * localRatio ν ν' (d.right t) ≤ 1 := by
  rw [rectLaw_swap]
  exact d.swap.expected_left_ratio_le ν' hν hμ sν sμ

/-- The ideal common sublaw is exactly the overlap, even on a zero fiber. -/
theorem overlap (d : RectSplit P) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hμ' : ∀ x, 0 ≤ μ' x) (hν' : ∀ y, 0 ≤ ν' y) (t : τ) :
    rectLaw μ' ν' P t * min 1 (localRatio μ μ' (d.left t) * localRatio ν ν' (d.right t)) =
      min (rectLaw μ ν P t) (rectLaw μ' ν' P t) := by
  by_cases h : rectLaw μ' ν' P t = 0
  · rw [h, zero_mul, min_eq_right (rectLaw_nonneg hμ hν P t)]
  rw [mul_min_of_nonneg _ _ (rectLaw_nonneg hμ' hν' P t), mul_one, min_comm]
  rw [d.factor] at h
  rw [d.factor, d.factor, localRatio, localRatio, div_mul_div_comm, mul_div_cancel₀ _ h]

end RectSplit

namespace Correction
open OutputGap

/-- Ratios not in this interval need no fine approximation. -/
def inBand (η u : ℝ) : Prop := η^2 ≤ u ∧ u ≤ 1/η

/-- A pointwise form of the clipping estimate. The last two terms pay for
upper-tail rejection via the two one-sided likelihood ratio estimates. -/
theorem clip_loss {η u v a : ℝ} (hη : 0 < η) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ a)
    (hl : inBand η u → inBand η v → min 1 (u*v) ≤ a + 2*η) :
    min 1 (u*v) ≤ a + 2*η + η*u + η*v := by
  have h₁ := mul_nonneg hη.le hu
  have h₂ := mul_nonneg hη.le hv
  have hm := min_le_left (1:ℝ) (u*v)
  have hn := min_le_right (1:ℝ) (u*v)
  by_cases h : u ≤ 1 / η
  · by_cases k : v ≤ 1 / η
    · have hx := (le_div_iff₀ hη).mp h
      have hy := (le_div_iff₀ hη).mp k
      by_cases hu' : η^2 ≤ u
      · by_cases hv' : η^2 ≤ v
        · linarith [hl ⟨hu', h⟩ ⟨hv', k⟩]
        have h₃ := mul_le_mul_of_nonneg_left (le_of_not_ge hv') hu
        have h₄ := mul_le_mul_of_nonneg_right hx hη.le
        linarith
      have h₃ := mul_le_mul_of_nonneg_right (le_of_not_ge hu') hv
      have h₄ := mul_le_mul_of_nonneg_right hy hη.le
      linarith
    · linarith [(div_lt_iff₀ hη).mp (lt_of_not_ge k)]
  · linarith [(div_lt_iff₀ hη).mp (lt_of_not_ge h)]

variable [Fintype τ] {p q u v a : τ → ℝ}

theorem sum_overlap (hp : ∑ t, p t = 1) (hq : ∑ t, q t = 1) :
    ∑ t, min (p t) (q t) = 1 - tv p q := by
  have he : ∀ t, min (p t) (q t) = (p t + q t - |p t - q t|) / 2 := by
    intro t
    rcases le_total (p t) (q t) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp only [he, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp, hq, tv]
  ring

/-- Numerical part of (3), with a lower approximation error of 2η on the
accepted range. It does not construct the quantized short messages. -/
theorem accepted_mass {η : ℝ} (hη : 0 < η)
    (hp : ∑ t, p t = 1) (hq : ∑ t, q t = 1) (hq₀ : ∀ t, 0 ≤ q t)
    (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, 0 ≤ v t) (ha : ∀ t, 0 ≤ a t)
    (su : ∑ t, q t * u t ≤ 1) (sv : ∑ t, q t * v t ≤ 1)
    (ho : ∀ t, q t * min 1 (u t*v t) = min (p t) (q t))
    (hl : ∀ t, inBand η (u t) → inBand η (v t) → min 1 (u t*v t) ≤ a t + 2*η) :
    1 - tv p q - 4*η ≤ ∑ t, q t * a t := by
  have hb (t : τ) : min (p t) (q t) ≤
      q t*a t + q t*(2*η) + q t*u t*η + q t*v t*η := by
    rw [← ho t]
    apply (mul_le_mul_of_nonneg_left (clip_loss hη (hu t) (hv t) (ha t) (hl t)) (hq₀ t)).trans_eq
    ring
  have hs := Finset.sum_le_sum (s := Finset.univ) fun t _ => hb t
  rw [sum_overlap hp hq, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hq] at hs
  linarith [mul_le_mul_of_nonneg_right su hη.le, mul_le_mul_of_nonneg_right sv hη.le]

end Correction
end
end Reach285
