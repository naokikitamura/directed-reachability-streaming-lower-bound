import Reach285.BaseTransfer
import Reach285.BaseBudget

/-! Average the concrete three costs under one common label law. -/
namespace Reach285.Base
noncomputable section
open Reweight Matching OutputGap Proc

variable {d : Nat} {R : Type} [Fintype R]

def labelLaw (ν : R → ℝ) (t : Label R d) : ℝ :=
  ctxLaw ν t.1 * prior (d+1) t.2.2 / (d:ℝ)^2

theorem label_average (ν : R → ℝ) (f : Label R d → ℝ) :
    ∑ t, labelLaw ν t * f t =
      ∑ c : Ctx R d, ∑ k : Site d, (ctxLaw ν c / (d:ℝ)^2) *
        (∑ m, prior (d+1) m * f (c,k,m)) := by
  conv_lhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_lhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold labelLaw
  ring

theorem labelLaw_law (hd : 0 < d) {ν : R → ℝ} (hν : IsLaw ν) :
    IsLaw (labelLaw (d := d) ν) := by
  constructor
  · intro t
    exact div_nonneg (mul_nonneg ((ctxLaw_law hν).nonneg _) ((prior_law _).nonneg _)) (sq_nonneg _)
  · have he := label_average (d := d) ν (fun _ => 1)
    simp only [mul_one, (prior_law _).mass] at he
    rw [he]
    have h := (randomSite_law hd (ctxLaw_law (d := d) hν)).mass
    rw [Fintype.sum_prod_type] at h
    exact h

omit [Fintype R] in
theorem swapLabel_twice (t : Label R d) : swapLabel (swapLabel t) = t := by
  rcases t with ⟨⟨r,h⟩,k,m⟩
  simp only [swapLabel,inactive_reverseIndex,reverseIndex_twice]

def swapLabelEquiv (R : Type) (d : Nat) : Equiv.Perm (Label R d) where
  toFun := swapLabel
  invFun := swapLabel
  left_inv := swapLabel_twice
  right_inv := swapLabel_twice

omit [Fintype R] in
theorem labelLaw_swap (ν : R → ℝ) (t : Label R d) :
    labelLaw ν (swapLabel t) = labelLaw ν t := rfl

theorem label_average_swap (ν : R → ℝ) (f : Label R d → ℝ) :
    ∑ t, labelLaw ν t * f (swapLabel t) = ∑ t, labelLaw ν t * f t := by
  have he := Equiv.sum_comp (swapLabelEquiv R d) (fun t => labelLaw ν t * f t)
  change (∑ t, labelLaw ν (swapLabel t) * f (swapLabel t)) = _ at he
  simpa only [labelLaw_swap] using he

def trialSite (C : Type) (d : Nat) : C × Site d × Config d ≃ Trial C d where
  toFun t := (t.1,t.2.1.1,t.2.1.2,t.2.2)
  invFun t := (t.1,(t.2.1,t.2.2.1),t.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem switchTrial_average (ν : R → ℝ) (F : Trial (MatrixCtx R d) d → ℝ) :
    ∑ t, labelLaw ν t * (∑ b, matrixPrior (d+1) b * F (switchTrial t b)) =
      ∑ u, trialLaw d (matrixCtxLaw ν) u * F u := by
  rw [label_average]
  rw [← Equiv.sum_comp (matrixLast R d) (fun u => trialLaw d (matrixCtxLaw ν) u * F u)]
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [← Equiv.sum_comp (trialSite (Ctx R d) d) (fun u =>
    ∑ b, trialLaw d (matrixCtxLaw ν) (matrixLast R d (u,b)) * F (matrixLast R d (u,b)))]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [switchTrial]
  rw [active_ignore c.2 (fun m => ∑ b, matrixPrior (d+1) b * F ((c,b),k.1,k.2,m))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b _ => ?_
  change (ctxLaw ν c / (d:ℝ)^2) * (prior d m * (matrixPrior (d+1) b * F ((c,b),k.1,k.2,m))) =
    trialLaw d (matrixCtxLaw ν) ((c,b),k.1,k.2,m) * F ((c,b),k.1,k.2,m)
  unfold trialLaw matrixCtxLaw
  ring

def readReindex (R : Type) (d : Nat) :
    Ctx R d × Site d × Config d × Config d ≃ ForceBits.Context (Ctx R d) d × Site d where
  toFun t := ((t.1,t.2.2.1,t.2.2.2),t.2.1)
  invFun u := (u.1.1,u.2,u.1.2.1,u.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype R] in
theorem readTrial_swap (t : Label R d) (x : Config (d+1)) :
    readTrial (swapLabel t) x = ((t.1,shrink t.1.2 t.2.2,shrink t.1.2 x),t.2.1) := by
  rcases t with ⟨⟨r,h⟩,k,m⟩
  simp only [readTrial,swapLabel,inactive_reverseIndex,reverseIndex_twice]

theorem readTrial_average (ν : R → ℝ) (F : ForceBits.Context (Ctx R d) d × Site d → ℝ) :
    ∑ t, labelLaw ν t * (∑ x, prior (d+1) x * F (readTrial t x)) =
      ∑ u, randomSite d (ForceBits.baseline d (ctxLaw ν)) u * F u := by
  rw [← label_average_swap ν (fun t => ∑ x, prior (d+1) x * F (readTrial t x)), label_average]
  rw [← Equiv.sum_comp (readReindex R d) (fun u => randomSite d (ForceBits.baseline d (ctxLaw ν)) u * F u)]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [readTrial_swap]
  rw [active_ignore c.2 (fun m => ∑ x, prior (d+1) x * F ((c,m,shrink c.2 x),k))]
  have he (m : Config d) := active_ignore c.2 (fun x => F ((c,m,x),k))
  simp_rw [he]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => ?_
  change (ctxLaw ν c / (d:ℝ)^2) * (prior d m * (prior d x * F ((c,m,x),k))) =
    randomSite d (ForceBits.baseline d (ctxLaw ν)) ((c,m,x),k) * F ((c,m,x),k)
  unfold randomSite ForceBits.baseline
  ring

namespace Proc
variable {X Z Y A B : Type} [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B]
variable (π : Proc d R X Z Y A B)

omit [Fintype B] in
theorem switchExpectation_average (ν : R → ℝ) :
    ∑ t, labelLaw ν t * π.switchExpectation t =
    ∑ u, trialLaw d (matrixCtxLaw ν) u *
      switchGap π.inputA π.inputB (fun t => π.pre t.1.1)
        (fun t => π.sendA t.1.1) (forceMatrixContext u) :=
  switchTrial_average ν (fun u => switchGap π.inputA π.inputB (fun t => π.pre t.1.1)
    (fun t => π.sendA t.1.1) (forceMatrixContext u))

omit [Fintype B] in
theorem readExpectation_average (ν : R → ℝ) :
    ∑ t, labelLaw ν t * π.readExpectation t =
    ∑ u, randomSite d (ForceBits.baseline d (ctxLaw ν)) u *
      tv (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) false)
        (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) true) := by
  refine Eq.trans ?_ (readTrial_average ν (fun u =>
    tv (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) false)
       (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) true)))
  refine Finset.sum_congr rfl fun t _ => congrArg (labelLaw ν t * ·) ?_
  unfold readExpectation
  refine Finset.sum_congr rfl fun x _ => congrArg (prior (d+1) x * ·) ?_
  simp only [readTrial,inactive_reverseIndex]

omit [Fintype B] in
theorem transfer_average_bound (hd : 0 < d) {ν : R → ℝ} (hν : IsLaw ν) {L S : ℝ}
    (hL : π.budget ν π.pre ≤ L) (hS : π.budget ν π.transcript ≤ S) :
    tv (tagged (labelLaw ν) (fun t => (π.transfer t).atSite false false))
      (tagged (labelLaw ν) (fun t => (π.transfer t).atSite false true)) ≤
      2 * Real.sqrt (320 * Real.log 2 * L/d) + Real.sqrt (32 * Real.log 2 * S)/d := by
  rw [tagged_tv (labelLaw_law hd hν)]
  calc
    _ ≤ ∑ t, labelLaw ν t * (π.switchExpectation t + π.switchExpectation (swapLabel t) +
        π.readExpectation t) := Finset.sum_le_sum fun t _ =>
          mul_le_mul_of_nonneg_left (π.transfer_local_bound t) ((labelLaw_law hd hν).nonneg t)
    _ = 2 * (∑ t, labelLaw ν t * π.switchExpectation t) +
        (∑ t, labelLaw ν t * π.readExpectation t) := by
      simp only [mul_add,Finset.sum_add_distrib,label_average_swap,two_mul]
    _ ≤ _ := by
      rw [π.switchExpectation_average,π.readExpectation_average]
      have hs := π.switch_budget_bound hd hν hL
      have hr := π.read_budget_bound hd hν hS
      linarith

end Proc
end
end Reach285.Base
