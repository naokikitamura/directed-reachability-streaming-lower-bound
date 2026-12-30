import Reach285.AlternatingEmbed
import Reach285.DeterministicLaw

/-! Bound each simultaneous prefix by the number of bits of the
*original* entire alternating transcript, not by the much larger
product of the padded message alphabets. -/
namespace Reach285
noncomputable section
open AtlasA AtlasA.Stream OutputGap Deterministic

namespace AltEmbed
variable {Θ I J : Type} [Fintype Θ] [Fintype I] [Fintype J] {B W : Nat}
variable (D : InputFamily Θ I J) (π : Alternating B W) (q : Nat)
    (a : I → Bits) (b : J → Bits)

def fullKernel (_ : Θ × Unit) (x : I × J) : Trace B W q → ℝ :=
  atom (π.trace q (a x.1) (b x.2))

theorem fullKernel_law (t : Θ × Unit) (x : I × J) :
    IsLaw (fullKernel π q a b t x) := atom_law _

theorem budget_prefix (i : Nat) :
    D.budget (identityKernel I J) unitLaw ((rounds π q a b).trace i) ≤
      (traceWidth B W q : ℝ) := by
  classical
  have hrun : (fun t : Θ × Unit => (identityKernel I J).run ((rounds π q a b).trace i) t.2) =
      (fun t x => push (encode π i) (fullKernel π q a b t x)) := by
    funext t x
    rcases t with ⟨θ,⟨⟩⟩
    rw [identity_run,rounds_trace,fullKernel,push_atom]
  unfold InputFamily.budget
  rw [hrun]
  have hle : condInfoBits (D.context unitLaw) (fun t => D.raw false t.1)
      (fun t x => push (encode π i) (fullKernel π q a b t x)) ≤
      condInfoBits (D.context unitLaw) (fun t => D.raw false t.1)
        (fullKernel π q a b) := by
    unfold condInfoBits
    apply Finset.sum_le_sum
    intro t _
    exact mul_le_mul_of_nonneg_left
      (infoBits_push_output_le (encode π i) (D.raw_law false t.1) (fullKernel_law π q a b t))
      ((D.context_law unit_law).nonneg t)
  refine hle.trans (trace_condInfo_le _ _ _ (D.context_law unit_law).nonneg
    (D.context_law unit_law).mass (fun t => (D.raw_law false t.1).nonneg)
    (fun t => (D.raw_law false t.1).mass) ?_ ?_)
  · exact fun t x => (fullKernel_law π q a b t x).nonneg
  · exact fun t x => (fullKernel_law π q a b t x).mass

theorem hist_zero_card (B W : Nat) : Fintype.card (Hist B W 0) = 1 := by
  simp [Hist,History]

theorem budget_zero :
    D.budget (identityKernel I J) unitLaw ((rounds π q a b).trace 0) ≤ 0 := by
  unfold InputFamily.budget
  have hg := D.context_law unit_law
  have hr := (identityKernel I J).run_law ((rounds π q a b).trace 0)
  simpa only [Nat.cast_zero] using
    (condInfoBits_le_width (D.context unitLaw) (fun t => D.raw false t.1)
      (fun t => (identityKernel I J).run ((rounds π q a b).trace 0) t.2)
      hg.nonneg hg.mass (fun t => (D.raw_law false t.1).nonneg)
      (fun t => (D.raw_law false t.1).mass)
      (fun t x => (hr t.2 x).nonneg) (fun t x => (hr t.2 x).mass)
      (w := 0) (by rw [hist_zero_card]; norm_num))

/-- The untagged deterministic alternating transcript law from the
same family, before restricting to the positive support. -/
def familyTrace (z : Bool) (y : Trace B W q) : ℝ :=
  ∑ x : Θ × I × J, (D.latent x.1 * D.raw z x.1 x.2) *
    atom (π.trace q (a x.2.1) (b x.2.2)) y

theorem decode_obs {r : Nat} (hr : q+1 ≤ r) (z : Bool) :
    push (fun w : (Θ × Unit) × Hist B W r => decode π q w.2)
      (D.obs (identityKernel I J) unitLaw ((rounds π q a b).trace r) z) =
      familyTrace D π q a b z := by
  classical
  unfold InputFamily.obs
  rw [push_tagged_snd]
  simp_rw [push_mixture,identity_run,push_atom]
  have h : ∀ (t : Θ × Unit) (u : I × J),
      decode π q ((rounds π q a b).trace r t.2 u.1 u.2) =
      π.trace q (a u.1) (b u.2) := by
    rintro ⟨θ,⟨⟩⟩ u
    exact decode_trace π q a b hr u.1 u.2
  simp_rw [h]
  funext y
  unfold mixture familyTrace InputFamily.context unitLaw
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_unique,mul_one,Finset.mul_sum,mul_assoc]
  rw [Fintype.sum_prod_type]

/-- General connection: any Hu bound with room for an alternating
trace transfers to the law of that trace, with the latent mark forgotten. -/
theorem alternating_bound {r : Nat} {M : Nat → ℝ} {eps : ℝ}
    (h : Hu D 0 r M eps) (hr : q+1 ≤ r) (hzero : 0 ≤ M 0)
    (hwidth : ∀ i, 0 < i → i ≤ r → (traceWidth B W q : ℝ) ≤ M i) :
    tv (familyTrace D π q a b false) (familyTrace D π q a b true) ≤ eps := by
  have hbudget : ∀ i ≤ r,
      D.budget (identityKernel I J) unitLaw ((rounds π q a b).trace i) ≤ M i := by
    intro i hi
    cases i with
    | zero => exact (budget_zero D π q a b).trans hzero
    | succ i => exact (budget_prefix D π q a b (i+1)).trans (hwidth _ (by omega) hi)
  have htv := h Unit I J Unit Unit (Packet B W) (Word W)
    unitLaw (identityKernel I J) (rounds π q a b) unit_law (by simp) hbudget
  rw [← decode_obs D π q a b hr false,← decode_obs D π q a b hr true]
  exact (tv_push _ _ _).trans htv

end AltEmbed
end
end Reach285
