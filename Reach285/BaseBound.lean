import Reach285.ForgetSite
import Reach285.MatrixCost
import Reach285.Matching

/-! v7 pp. 3–5. Keep the identities linking the conditioned sample to the
three experiments separate from the quantitative part of Lemma 2. -/
namespace Reach285
noncomputable section
open OutputGap Reweight

theorem log_two_le_seven_tenths : Real.log 2 ≤ 7/10 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ (7:ℝ)/80 by norm_num)
  have hp := pow_le_pow_left₀ (by norm_num) h 8
  rw [← Real.exp_nat_mul, show (8:ℕ) * ((7:ℝ)/80) = 7/10 by norm_num] at hp
  exact le_trans (by norm_num) hp

theorem base_constant {d L S : ℝ} (hd : 2 ≤ d) (hL : 0 ≤ L) (hS : 0 ≤ S) :
    Real.sqrt (6*d+25)/d + 2 * Real.sqrt (320 * Real.log 2 * L/d) +
      Real.sqrt (32 * Real.log 2 * S)/d ≤
      30 * (Real.sqrt (L/d) + Real.sqrt S/d + 1/Real.sqrt d) := by
  have hd' : 0 < d := by linarith
  have h₁ : Real.sqrt (6*d+25) / d ≤ 30 * (1/Real.sqrt d) := by
    have h : Real.sqrt (6*d+25) ≤ 30*Real.sqrt d := by
      rw [Real.sqrt_le_iff]
      exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hd'.le]; linarith⟩
    apply (div_le_div_of_nonneg_right h hd'.le).trans_eq
    field_simp
    nlinarith only [Real.sq_sqrt hd'.le]
  have h₂ : Real.sqrt (320 * Real.log 2 * L/d) ≤ 15 * Real.sqrt (L/d) := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    refine ⟨by positivity, ?_⟩
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [log_two_le_seven_tenths]) (by positivity)
  have h₃ : Real.sqrt (32 * Real.log 2 * S)/d ≤ 30 * (Real.sqrt S/d) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hd'.le
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hS]
    exact ⟨by positivity, mul_le_mul_of_nonneg_right (by linarith only [log_two_le_seven_tenths]) hS⟩
  linarith only [h₁,h₂,h₃]


/-- A joint finite law with the label retained by the analyst. -/
def tagged {I T : Type} (π : I → ℝ) (p : I → T → ℝ) (w : I × T) : ℝ :=
  π w.1 * p w.1 w.2

theorem tagged_tv {I T : Type} [Fintype I] [Fintype T] {π : I → ℝ} (hπ : IsLaw π)
    (p q : I → T → ℝ) :
    tv (tagged π p) (tagged π q) = ∑ i, π i * tv (p i) (q i) :=
  tv_joint π hπ.nonneg p q

/-- A refinement can reveal auxiliary data, sampled identically on both
sides, and the coarser laws are obtained by the same deterministic map. -/
def Refines {R I T : Type} [Fintype R] [Fintype T] [DecidableEq I] [DecidableEq T]
    (ρ : R → ℝ) (K : R → Bool → T → ℝ) (p q : I × T → ℝ) : Prop :=
  ∃ tag : R → I, let proj : R × T → I × T := fun w => (tag w.1, w.2)
                push proj (tagged ρ (fun r => K r false)) = p ∧
                push proj (tagged ρ (fun r => K r true)) = q

theorem Refines.bound {R I T : Type} [Fintype R] [Fintype I] [Fintype T]
    [DecidableEq I] [DecidableEq T] {ρ : R → ℝ} {K : R → Bool → T → ℝ} {p q : I × T → ℝ}
    (h : Refines ρ K p q) (hρ : IsLaw ρ) :
    tv p q ≤ ∑ r, ρ r * tv (K r false) (K r true) := by
  obtain ⟨tag,hp,hq⟩ := h
  rw [← hp, ← hq]
  exact (tv_push _ _ _).trans_eq (tagged_tv hρ _ _)

/-- Laws after fixing the old and new sites, remaining marks, and public
randomness. The private distributions incorporate local coins. The matrix
depends on the answer only on Alice's side. -/
structure Transfer (X Z T : Type) [Fintype X] [Fintype Z] where
  left : Bool → X → ℝ
  right : Bool → Z → ℝ
  both : Z → ℝ
  proc : X → Z → T
  left_law : ∀ z, IsLaw (left z)
  right_law : ∀ b, IsLaw (right b)
  both_law : IsLaw both
  rect : Rectangular proc

namespace Transfer
variable {X Z T I : Type} [Fintype X] [Fintype Z] [Fintype T] [Fintype I]

def atSite (D : Transfer X Z T) (b z : Bool) := rectLaw (D.left z) (D.right b) D.proc

def middle (D : Transfer X Z T) := rectLaw (D.left false) D.both D.proc

theorem joint_bound {π : I → ℝ} (hπ : IsLaw π) (D : I → Transfer X Z T) :
    tv (tagged π (fun i => (D i).atSite false false))
      (tagged π (fun i => (D i).atSite false true)) ≤
      tv (tagged π (fun i => (D i).atSite false false)) (tagged π (fun i => (D i).middle)) +
      tv (tagged π (fun i => (D i).atSite true false)) (tagged π (fun i => (D i).middle)) +
      tv (tagged π (fun i => (D i).atSite true false)) (tagged π (fun i => (D i).atSite true true)) := by
  simp only [tagged_tv hπ, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (move_via_both (νboth := (D i).both) (D i).left_law ((D i).right_law false)
      ((D i).right_law true) (D i).rect) (hπ.nonneg i)

end Transfer

open Matching

variable {d : Nat} {Θ X Z Y A : Type}
  [Fintype Θ] [Fintype X] [Fintype Z] [Fintype Y] [Fintype A]

/-- The two laws compared by the switching argument. -/
def switchChannel (f : Θ → Config d → X → ℝ) (g : Θ → Config d → Z → ℝ)
    (P : Θ → X → Z → Y) (a : Θ → Y → X → A) (r : Trial Θ d) (b : Bool) : Y × A → ℝ :=
  let (t,i,j,m) := r
  rectLaw (leftPair (f t) m i j (true,true)) (rightPair (g t) m i j (b,b)) (addLeft (P t) (a t))

/-- Quantitative part of Lemma 2. The identities of finite laws for the
particular input construction are explicit premises, as are the information
budgets and the two changes of density. No TV estimate is assumed. -/
theorem base_bound_of_refinements {B V I F U W : Type}
    [Fintype B] [Fintype V] [Fintype I] [Fintype F] [Fintype U] [Fintype W]
    [DecidableEq V] [DecidableEq I] [DecidableEq Y] [DecidableEq A]
    (hd : 2 ≤ d) {L S : ℝ} (hL : 0 ≤ L) (hS : 0 ≤ S)
    {u : B → ℝ} (hu : IsLaw u) (h : B → Site (d+1)) (obs : Bool → B × Draw d → V)
    {π : I → ℝ} (hπ : IsLaw π) (D : I → Transfer U W (Y × A))
    (proj : I × (Y × A) → V × Site d)
    (hobs : ∀ z, revealed u h (obs z) = push proj (tagged π (fun i => (D i).atSite false z)))
    {ν : Θ → ℝ} {ρ : Bool → Trial Θ d → ℝ}
    {f : Θ → Config d → X → ℝ} {g : Θ → Config d → Z → ℝ}
    {P : Θ → X → Z → Y} (a : Θ → Y → X → A)
    (hν : IsLaw ν) (hρ : ∀ b, IsLaw (ρ b)) (hdom : ∀ b r, ρ b r ≤ 2 * trialLaw d ν r)
    (hf : ∀ t x, IsLaw (f t x)) (hg : ∀ t x, IsLaw (g t x)) (hP : ∀ t, Rectangular (P t))
    (hprefix : ∑ t, ν t * condInfoBits (prior d) (fun _ => prior d) (experiment (f t) (g t) (P t)) ≤ L)
    (hswitch : ∀ b, Refines (ρ b) (switchChannel f g P a)
      (tagged π (fun i => (D i).atSite b false)) (tagged π (fun i => (D i).middle)))
    {ξ : F → ℝ} {ζ : F × Site d → ℝ} {K : F → MatrixIn d → Y × A → ℝ}
    (hξ : IsLaw ξ) (hζ : IsLaw ζ) (h16 : ∀ r, ζ r ≤ 16 * randomSite d ξ r)
    (hK : ∀ t x, IsLaw (K t x)) (hfull : condInfoBits ξ (fun _ => matrixPrior d) K ≤ S)
    (hread : Refines ζ (entryChannel K)
      (tagged π (fun i => (D i).atSite true false)) (tagged π (fun i => (D i).atSite true true))) :
    tv (push (obs false) (original u)) (push (obs true) (original u)) ≤
      30 * (Real.sqrt (L/d) + Real.sqrt S/d + 1/Real.sqrt d) := by
  have hd' : 0 < d := by omega
  have hs (b : Bool) :
      tv (tagged π (fun i => (D i).atSite b false)) (tagged π (fun i => (D i).middle)) ≤
        Real.sqrt (320 * Real.log 2 * L/d) :=
    ((hswitch b).bound (hρ b)).trans
      (average_switch_gap hd' hν (hρ b) (hdom b) hf hg hP a hprefix)
  have hr := (hread.bound hζ).trans (matrix_average hd' hξ hζ h16 hK hfull)
  apply (compare_revealed hu hd' h (obs false) (obs true)).trans
  rw [hobs, hobs]
  have hm := (tv_push proj _ _).trans (Transfer.joint_bound hπ D)
  apply le_trans _ (base_constant (d := d) (by exact_mod_cast hd) hL hS)
  linarith only [hs false, hs true, hr, hm]

end
end Reach285
