import Std

/-! Only the final integer arithmetic in docs/GraphPlan.md §3.
    The geometric hypotheses and their interpretation on paths remain to be proved. -/
namespace Reach285

/-- Final weakening in the proposed integer version of (10). -/
theorem virtual_step_arith {x z E : Int} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h : 48*x - 1 - 2*z ≤ 100*E) : 40*x - 4*z ≤ 100*E := by
  omega

/-- Three virtual steps, thirteen ordinary ones, after the weighted estimates.
    A and B are the respective sums of squared errors, D the squared total error. -/
theorem macro_step_arith {A B D E : Int} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : 40*A + 90*B ≤ 100*E) (hd : D ≤ 2*(3*A+13*B)) :
    D ≤ 32*E ∧ (E = 0 → A = 0 ∧ B = 0) := by
  omega

end Reach285
