import Reach285.SelectFamily

/-! Last inequality on v7 p.9. Only the loss of accepted zero-input
mass is charged. The accepted one-input mass need not be large. -/
namespace Reach285
noncomputable section
open OutputGap
namespace SelectError

variable {Ω : Type} [Fintype Ω]

theorem event_gap {p q : Ω → ℝ} (hp : IsLaw p) (hq : IsLaw q) (E : Finset Ω) :
    ∑ x ∈ E, (p x - q x) ≤ tv p q := by
  rw [tv_positive_part hp hq]
  calc
    _ ≤ ∑ x ∈ E, max (p x - q x) 0 := Finset.sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      (fun _ _ _ => le_max_right _ _)

/-- The B hypothesis bounds the gap in the event "accept and E" of the
simulated record, even if the simulation aborts often at state one. -/
theorem accepted_event_gap {p q : Ω × Bool → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (E : Finset Ω) :
    ∑ x ∈ E, (p (x,true) - q (x,true)) ≤ tv p q := by
  let f : Ω ↪ Ω × Bool := ⟨fun x => (x,true),fun _ _ h => congrArg Prod.fst h⟩
  have h := event_gap hp hq (E.map f)
  rw [Finset.sum_map] at h
  exact h

/-- TV of the true observations is controlled by the corrected B
transcript TV and the *zero* loss from the selector comparison.
The complete corrected transcript may be projected to Ω×Bool first. -/
theorem final_gap {P₀ P₁ : Ω → ℝ} {S₀ S₁ : Ω × Bool → ℝ}
    (hP₀ : IsLaw P₀) (hP₁ : IsLaw P₁) (hS₀ : IsLaw S₀) (hS₁ : IsLaw S₁)
    (hdom₀ : ∀ x, S₀ (x,true) ≤ P₀ x) (hdom₁ : ∀ x, S₁ (x,true) ≤ P₁ x)
    {δ eps : ℝ} (hρ : 1 - ∑ x, S₀ (x,true) ≤ δ)
    (heps : tv S₀ S₁ ≤ eps) :
    tv P₀ P₁ ≤ δ + eps := by
  classical
  let E := Finset.univ.filter fun x => P₁ x ≤ P₀ x
  have htv : tv P₀ P₁ = ∑ x ∈ E, (P₀ x - P₁ x) := by
    rw [tv_positive_part hP₀ hP₁]
    simp only [E,Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : P₁ x ≤ P₀ x
    · simp [h]
    · simp [h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
  have hloss : ∑ x ∈ E, (P₀ x - S₀ (x,true)) ≤ δ := by
    calc
      _ ≤ ∑ x, (P₀ x - S₀ (x,true)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
          (fun x _ _ => sub_nonneg.mpr (hdom₀ x))
      _ ≤ δ := by rw [Finset.sum_sub_distrib,hP₀.mass]; exact hρ
  have hacc := (accepted_event_gap hS₀ hS₁ E).trans heps
  rw [htv]
  calc
    _ ≤ ∑ x ∈ E, ((P₀ x - S₀ (x,true)) + (S₀ (x,true) - S₁ (x,true))) := by
      exact Finset.sum_le_sum fun x _ => by linarith [hdom₁ x]
    _ ≤ δ + eps := by rw [Finset.sum_add_distrib]; exact add_le_add hloss hacc

/-- Final numerical constant in Lemma 3 given the two substantive
comparison/embedding hypotheses. -/
theorem lemma3_error {P₀ P₁ : Ω → ℝ} {S₀ S₁ : Ω × Bool → ℝ}
    (hP₀ : IsLaw P₀) (hP₁ : IsLaw P₁) (hS₀ : IsLaw S₀) (hS₁ : IsLaw S₁)
    (hdom₀ : ∀ x, S₀ (x,true) ≤ P₀ x) (hdom₁ : ∀ x, S₁ (x,true) ≤ P₁ x)
    {epsA epsB eta : ℝ} (hρ : 1 - ∑ x, S₀ (x,true) ≤ 2*epsA + 6*eta)
    (heps : tv S₀ S₁ ≤ epsB) :
    tv P₀ P₁ ≤ 2*epsA + epsB + 6*eta := by
  exact (final_gap hP₀ hP₁ hS₀ hS₁ hdom₀ hdom₁ hρ heps).trans_eq (by ring)

end SelectError
end
end Reach285
