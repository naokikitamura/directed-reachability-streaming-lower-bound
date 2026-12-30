import Reach285.BaseProtocol

/-! Costs computed with the actual zero-input raw information budget. -/
namespace Reach285.Base
noncomputable section
open Reweight Matching OutputGap Proc

variable {d : Nat} {R X Z Y A B : Type}
  [Fintype R] [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B]

def forceMatrixContext (u : Trial (MatrixCtx R d) d) : Trial (MatrixCtx R d) d :=
  ((u.1.1, setEntry (inactive u.1.1.2 (u.2.1,u.2.2.1)) false u.1.2),u.2)

def forceMatrixLaw (ν : R → ℝ) (u : Trial (MatrixCtx R d) d) : ℝ :=
  trialLaw d (matrixCtxLaw ν) u *
    (if u.1.2 (inactive u.1.1.2 (u.2.1,u.2.2.1)) = false then 2 else 0)

def matrixLast (R : Type) (d : Nat) :
    Trial (Ctx R d) d × MatrixIn (d+1) ≃ Trial (MatrixCtx R d) d where
  toFun w := ((w.1.1,w.2),w.1.2)
  invFun w := ((w.1.1,w.2),w.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem forceMatrix_expect (ν : R → ℝ) (f : Trial (MatrixCtx R d) d → ℝ) :
    ∑ u, forceMatrixLaw ν u * f u =
      ∑ u, trialLaw d (matrixCtxLaw ν) u * f (forceMatrixContext u) := by
  rw [← Equiv.sum_comp (matrixLast R d) (fun u => forceMatrixLaw ν u * f u),
    ← Equiv.sum_comp (matrixLast R d) (fun u =>
      trialLaw d (matrixCtxLaw ν) u * f (forceMatrixContext u))]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he := congrArg (fun v => trialLaw d (ctxLaw ν) t * v)
    (entry_overwrite (inactive t.1.2 (t.2.1,t.2.2.1)) false (fun b => f ((t.1,b),t.2)))
  simp only [Finset.mul_sum] at he
  refine Eq.trans ?_ (he.symm.trans ?_)
  · refine Finset.sum_congr rfl fun b _ => ?_
    change forceMatrixLaw ν ((t.1,b),t.2) * f ((t.1,b),t.2) = _
    simp only [forceMatrixLaw, trialLaw, matrixCtxLaw]
    by_cases e : b (inactive t.1.2 (t.2.1,t.2.2.1)) = false <;> simp [e]
    all_goals ring
  · refine Finset.sum_congr rfl fun b _ => ?_
    change _ = trialLaw d (matrixCtxLaw ν) ((t.1,b),t.2) * f (forceMatrixContext ((t.1,b),t.2))
    simp only [trialLaw, matrixCtxLaw, forceMatrixContext]
    ring

theorem forceMatrix_law (hd : 0 < d) {ν : R → ℝ} (hν : IsLaw ν) :
    IsLaw (forceMatrixLaw (d := d) ν) := by
  constructor
  · intro u
    exact mul_nonneg ((trialLaw_isLaw hd (matrixCtxLaw_law hν)).nonneg u)
      (by split <;> norm_num)
  · have he := forceMatrix_expect (d := d) ν (fun _ => 1)
    simpa only [mul_one, (trialLaw_isLaw hd (matrixCtxLaw_law hν)).mass] using he

theorem forceMatrix_dom (hd : 0 < d) {ν : R → ℝ} (hν : IsLaw ν) (u : Trial (MatrixCtx R d) d) :
    forceMatrixLaw ν u ≤ 2 * trialLaw d (matrixCtxLaw ν) u := by
  have hp := (trialLaw_isLaw hd (matrixCtxLaw_law hν)).nonneg u
  unfold forceMatrixLaw
  split <;> linarith

namespace Proc
variable (π : Proc d R X Z Y A B)

omit [Fintype B] in
/-- The average switch gap for the zero experiment with the second
matrix entry forced to zero. -/
theorem switch_budget_bound (hd : 0 < d) {ν : R → ℝ} (hν : IsLaw ν) {L : ℝ}
    (hL : π.budget ν π.pre ≤ L) :
    ∑ u, trialLaw d (matrixCtxLaw ν) u *
      switchGap π.inputA π.inputB (fun t => π.pre t.1.1)
        (fun t => π.sendA t.1.1) (forceMatrixContext u) ≤
        Real.sqrt (320 * Real.log 2 * L / d) := by
  rw [← forceMatrix_expect]
  exact average_switch_gap hd (matrixCtxLaw_law hν) (forceMatrix_law hd hν) (forceMatrix_dom hd hν)
    (fun _ _ => π.f_law ..) (fun _ _ => π.g_law ..)
    (fun t => π.rectangle t.1.1) (fun t => π.sendA t.1.1)
    ((π.prefix_budget ν hν).trans hL)

omit [Fintype B] in
/-- Matrix cost in the new active-site experiment. Both extra marks and
both free bits are forced; the read entry itself is then compared. -/
theorem read_budget_bound (hd : 0 < d) {ν : R → ℝ} (hν : IsLaw ν) {S : ℝ}
    (hS : π.budget ν π.transcript ≤ S) :
    ∑ u, randomSite d (ForceBits.baseline d (ctxLaw ν)) u *
      tv (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) false)
        (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) true) ≤
          Real.sqrt (32 * Real.log 2 * S)/d := by
  have he := ForceBits.forced_average (ctxLaw (d := d) ν) (fun u =>
    tv (entryChannel π.matrixRun (u.1,inactive u.1.1.2 u.2) false)
       (entryChannel π.matrixRun (u.1,inactive u.1.1.2 u.2) true))
  change (∑ u, ForceBits.forced d (ctxLaw ν) u * _) = _ at he
  rw [show (∑ u, randomSite d (ForceBits.baseline d (ctxLaw ν)) u *
      tv (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) false)
        (entryChannel π.matrixRun ((ForceBits.overwrite u).1,inactive u.1.1.2 u.2) true)) = _ from he.symm]
  have hm : condInfoBits (ForceBits.baseline d (ctxLaw ν)) (fun _ => matrixPrior (d+1))
      π.matrixRun ≤ S := (π.matrix_budget ν hν).trans hS
  have hh := matrix_probe_average (d := d) (Θ := ForceBits.Context (Ctx R d) d)
    (Y := Y × A) (K := π.matrixRun) (ν := ForceBits.baseline d (ctxLaw ν))
    (ρ := ForceBits.forced d (ctxLaw ν)) (S := S) hd (fun t => t.1.2)
    (ForceBits.baseline_law (ctxLaw_law hν) d)
    (ForceBits.forced_law hd (ctxLaw_law hν))
    (fun r => ForceBits.forced_le hd (ctxLaw_law hν) r) (fun t b => π.matrixRun_law t b) hm
  exact hh

end Proc
end
end Reach285.Base
