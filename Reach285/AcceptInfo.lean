import Reach285.ConditionalJoint

/-! The acceptance-flag inequality (v7 p.9, equation (5)).
    No independence between the acceptance event and the transcript
    is required. The accepted measure is only pointwise dominated. -/
namespace Reach285
noncomputable section
open JointInfo

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

/-- P augmented with a Boolean flag. The accepted slice is Q, the
rejected slice is P-Q. Both are subprobability measures if Q ≤ P. -/
def flagLaw (P Q : U × V × W → ℝ) (u : U × V × W × Bool) : ℝ :=
  if u.2.2.2 then Q (u.1,u.2.1,u.2.2.1) else P (u.1,u.2.1,u.2.2.1) - Q (u.1,u.2.1,u.2.2.1)

omit [Fintype U] [Fintype V] [Fintype W] in
theorem flagLaw_nonneg {P Q : U × V × W → ℝ} (hQ : ∀ u, 0 ≤ Q u) (hQP : ∀ u, Q u ≤ P u)
    (u : U × V × W × Bool) : 0 ≤ flagLaw P Q u := by
  unfold flagLaw
  split
  · exact hQ _
  · exact sub_nonneg.mpr (hQP _)

omit [Fintype U] [Fintype V] [Fintype W] in
theorem flagLaw_dropLast (P Q : U × V × W → ℝ) : dropLast (flagLaw P Q) = P := by
  funext ⟨u,v,w⟩
  simp [dropLast,flagLaw]

theorem flagLaw_mass (P Q : U × V × W → ℝ) :
    ∑ u, flagLaw P Q u = ∑ u, P u := by
  conv_rhs => rw [← flagLaw_dropLast P Q]
  simp only [dropLast,Fintype.sum_prod_type]

theorem flagLaw_isLaw {P Q : U × V × W → ℝ} (hP : IsLaw P)
    (hQ : ∀ u, 0 ≤ Q u) (hQP : ∀ u, Q u ≤ P u) : IsLaw (flagLaw P Q) :=
  ⟨flagLaw_nonneg hQ hQP,(flagLaw_mass P Q).trans hP.mass⟩

theorem flagLaw_condLast (P Q : U × V × W → ℝ) :
    jointCondInfo (condLast (flagLaw P Q)) = jointCondInfo (fun u => P u - Q u) + jointCondInfo Q := by
  rw [condLast_slices,Fintype.sum_bool]
  exact add_comm _ _

/-- Left inequality of (5) in its homogeneous form. -/
theorem accepted_info_le_flag {P Q : U × V × W → ℝ} (hQP : ∀ u, Q u ≤ P u) :
    jointCondInfo Q ≤ jointCondInfo (condLast (flagLaw P Q)) := by
  rw [flagLaw_condLast]
  exact le_add_of_nonneg_left (jointCondInfo_nonneg (fun u => sub_nonneg.mpr (hQP u)))

/-- Right inequality of (5), even for a nonnormalized dominating measure.
The single extra bit is paid out of its total mass. -/
theorem flag_info_le {P Q : U × V × W → ℝ} (hQ : ∀ u, 0 ≤ Q u) (hQP : ∀ u, Q u ≤ P u) :
    jointCondInfo (condLast (flagLaw P Q)) ≤ jointCondInfo P + ∑ u, P u := by
  have h₀ := jointCondInfo_chain_last (flagLaw P Q)
  rw [flagLaw_dropLast] at h₀
  have h₁ := jointCondInfo_chain_third (flagLaw P Q)
  have h₂ := jointCondInfo_nonneg (p := dropThird (flagLaw P Q))
    (fun u => Finset.sum_nonneg fun w _ => flagLaw_nonneg hQ hQP (u.1,u.2.1,w,u.2.2))
  have h₃ := jointCondInfo_le_width (p := condThird (flagLaw P Q))
    (fun u => flagLaw_nonneg hQ hQP (u.1,u.2.1.1,u.2.1.2,u.2.2))
    (w := 1) (by decide : Fintype.card Bool ≤ 2^1)
  have hm : ∑ u, condThird (flagLaw P Q) u = ∑ u, P u := by
    rw [← flagLaw_mass P Q]
    simp only [Fintype.sum_prod_type,condThird]
  rw [hm,Nat.cast_one,mul_one] at h₃
  linarith

/-- Homogeneous version: the information of an accepted measure is at most
the information of the dominating law plus one bit. -/
theorem dominated_info_bound {P Q : U × V × W → ℝ} (hP : IsLaw P)
    (hQ : ∀ u, 0 ≤ Q u) (hQP : ∀ u, Q u ≤ P u) :
    jointCondInfo Q ≤ jointCondInfo P + 1 := by
  have h := (accepted_info_le_flag hQP).trans (flag_info_le hQ hQP)
  rwa [hP.mass] at h

theorem jointCondInfo_normalize {Q : U × V × W → ℝ} (hQ : ∀ u, 0 ≤ Q u) :
    (∑ u, Q u) * jointCondInfo (fun x => Q x / (∑ u, Q u)) = jointCondInfo Q := by
  rcases (Finset.sum_nonneg (fun u _ => hQ u)).eq_or_lt with h | h
  · have he : Q = fun _ => 0 := funext fun u =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hQ u)).mp h.symm u (Finset.mem_univ _)
    rw [← h,zero_mul,he,jointCondInfo_zero]
  · simp only [div_eq_inv_mul]
    rw [jointCondInfo_scale hQ (inv_nonneg.mpr h.le),← mul_assoc,mul_inv_cancel₀ h.ne',one_mul]

/-- Equation (5), including the zero-acceptance case (where the LHS is zero).
In positive mass the normalized measure Q/rho is an ordinary probability
law. No assumption about how the acceptance flag was generated is used. -/
theorem accepted_information_bound {P Q : U × V × W → ℝ} (hP : IsLaw P)
    (hQ : ∀ u, 0 ≤ Q u) (hQP : ∀ u, Q u ≤ P u) :
    (∑ u, Q u) * jointCondInfo (fun x => Q x / (∑ t, Q t)) ≤ jointCondInfo P + 1 := by
  rw [jointCondInfo_normalize hQ]
  exact dominated_info_bound hP hQ hQP

end
end Reach285
