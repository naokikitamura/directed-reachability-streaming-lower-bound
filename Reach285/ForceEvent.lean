import Reach285.ForgetSite

/-! Realize the conditioning event on p.5 by overwriting exactly its five
coins. This identity is valid for every statistic, with the index retained. -/
namespace Reach285.Reweight
noncomputable section
open OutputGap

section Coins
variable {ι : Type} [DecidableEq ι] [Fintype ι]

def overwrite (s : Finset ι) (w : ι → Bool) : ι → Bool :=
  fun i => if i ∈ s then true else w i

def flipAt (i : ι) : Equiv.Perm (ι → Bool) where
  toFun w j := if j = i then !(w j) else w j
  invFun w j := if j = i then !(w j) else w j
  left_inv w := by funext j; by_cases h : j = i <;> simp [h]
  right_inv w := by funext j; by_cases h : j = i <;> simp [h]

theorem force_one (i : ι) (f : (ι → Bool) → ℝ) :
    ∑ w, fair _ w * f (overwrite {i} w) =
      ∑ w, fair _ w * (if w i then 2*f w else 0) := by
  let p := fun w : ι → Bool => fair _ w * (if w i then 2*f w else 0)
  have he : ∑ w, (p w + p (flipAt i w)) = 2 * ∑ w, p w := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp, two_mul]
  have ha (w : ι → Bool) : p w + p (flipAt i w) = 2 * (fair _ w * f (overwrite {i} w)) := by
    cases h : w i
    · have hw : overwrite {i} w = flipAt i w := by
        funext j; by_cases hj : j = i <;> simp [overwrite,flipAt,hj,h]
      rw [hw]
      simp [p, flipAt, fair, h]
      ring_nf
    · have hw : overwrite {i} w = w := by
        funext j; by_cases hj : j = i <;> simp [overwrite,hj,h]
      simp [hw,p,flipAt,h]
      ring_nf
  simp only [ha, ← Finset.mul_sum] at he
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he

theorem force_fair (s : Finset ι) (f : (ι → Bool) → ℝ) :
    ∑ w, fair _ w * f (overwrite s w) =
      ∑ w, fair _ w * ((2:ℝ)^s.card * marked s w * f w) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have hw (w : ι → Bool) : overwrite ∅ w = w := by funext j; simp [overwrite]
    simp [hw,marked_is_indicator]
  | @insert i s hi ih =>
    have hw (w : ι → Bool) : overwrite (insert i s) w = overwrite {i} (overwrite s w) := by
      funext j; by_cases hj : j = i <;> simp [overwrite,hj]
    simp only [hw, Finset.card_insert_of_notMem hi, pow_succ]
    rw [ih (fun w => f (overwrite {i} w))]
    have hg (w : ι → Bool) : marked s (overwrite {i} w) = marked s w := by
      simp only [marked_is_indicator]
      have he : (∀ j ∈ s, overwrite {i} w j = true) ↔ ∀ j ∈ s, w j = true := by
        apply forall_congr'
        intro j
        by_cases hj : j = i <;> simp [overwrite,hj,hi]
      simp only [he]
    have h₁ := force_one i (fun w => (2:ℝ)^s.card * marked s w * f w)
    simp only [hg] at h₁
    rw [h₁]
    refine Finset.sum_congr rfl fun w _ => ?_
    cases h : w i <;> simp [marked_is_indicator,h]
    ring_nf

end Coins

variable {d : Nat} {A Y : Type} [Fintype A] [DecidableEq Y]

theorem force_inactive (h : Site (d+1)) (k : Site d) (f : Draw d → ℝ) :
    ∑ w, fair _ w * f (overwrite (needed (inactive h k)) w) =
      ∑ w, fair _ w * (32 * inactiveEvent h k w * f w) := by
  simpa only [needed_card, inactiveEvent, show (2:ℝ)^5 = 32 by norm_num] using
    force_fair (needed (inactive h k)) f

/-- Draw the auxiliary index uniformly, then overwrite, with no rejection. -/
def drawIndex (u : A → ℝ) (r : (A × Draw d) × Site d) : ℝ :=
  original u r.1 / (d:ℝ)^2

theorem revealed_overwrite (u : A → ℝ) (h : A → Site (d+1)) (f : A × Draw d → Y) :
    revealed u h f =
    push (fun r : (A × Draw d) × Site d =>
      (f (r.1.1,overwrite (needed (inactive (h r.1.1) r.2)) r.1.2),r.2)) (drawIndex u) := by
  funext y
  rw [revealed,push,push,Finset.sum_filter,Finset.sum_filter]
  conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Draw d))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he := congrArg (fun t => u a * t / (d:ℝ)^2)
    (force_inactive (h a) k (fun w => if (f (a,w),k) = y then 1 else 0))
  simp only [Finset.mul_sum, Finset.sum_div, mul_ite_zero, mul_one, ite_div,
    zero_div] at he
  simpa only [conditioned, drawIndex, original, mul_assoc] using he.symm

end
end Reach285.Reweight
