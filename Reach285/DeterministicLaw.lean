import Reach285.HardnessProperty
import Reach285.BaseBudget

/-! Point laws and deterministic local kernels. These lemmas do not
assume independence of the two private inputs without conditioning:
the product used by InputFamily is only its conditional raw law. -/
namespace Reach285
noncomputable section
open OutputGap

namespace Deterministic
open scoped Classical

def atom {Y : Type} (y : Y) : Y → ℝ := fun z => if y = z then 1 else 0

theorem atom_law {Y : Type} [Fintype Y] (y : Y) : IsLaw (atom y) := by
  constructor
  · intro z; unfold atom; split <;> norm_num
  · unfold atom
    simp [eq_comm]

theorem push_atom {X Y : Type} [Fintype X] [DecidableEq Y] (f : X → Y) (x : X) :
    push f (atom x) = atom (f x) := by
  classical
  funext y
  unfold push atom
  rw [Finset.sum_filter]
  calc
    _ = ∑ z : X, if x = z then (if f x = y then (1:ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : x = z
      · subst z; simp
      · simp [h]
    _ = _ := by simp [eq_comm]

theorem atom_pair {X Z : Type} (x : X) (z : Z) :
    (fun u : X × Z => atom x u.1 * atom z u.2) = atom (x,z) := by
  funext u
  unfold atom
  rw [Prod.mk.injEq]
  by_cases h : x = u.1 <;> by_cases h' : z = u.2 <;> simp [h,h']

theorem rectLaw_atom {X Z T : Type} [Fintype X] [Fintype Z]
    (p : X → Z → T) (x : X) (z : Z) :
    rectLaw (atom x) (atom z) p = atom (p x z) := by
  classical
  rw [rectLaw_push,atom_pair,push_atom]

def identityKernel (I J : Type) [Fintype I] [Fintype J] : LocalKernels Unit I J I J where
  f _ i := atom i
  g _ j := atom j
  f_law _ i := atom_law i
  g_law _ j := atom_law j

theorem identity_run {I J T : Type} [Fintype I] [Fintype J]
    (p : Unit → I → J → T) (r : Unit) (u : I × J) :
    (identityKernel I J).run p r u = atom (p r u.1 u.2) :=
  rectLaw_atom (p r) u.1 u.2

def unitLaw : Unit → ℝ := fun _ => 1

theorem unit_law : IsLaw unitLaw := by
  constructor
  · intro; norm_num [unitLaw]
  · simp [unitLaw]

theorem push_tagged_snd {U V T : Type} [Fintype U] [Fintype V] [DecidableEq T]
    (f : V → T) (μ : U → ℝ) (K : U → V → ℝ) :
    push (fun w : U × V => f w.2) (tagged μ K) = mixture μ (fun u => push f (K u)) := by
  funext y
  simp only [push,Finset.sum_filter,Fintype.sum_prod_type,tagged,mixture,Finset.mul_sum,mul_ite,mul_zero]

theorem law_unit {U V : Type} [Fintype U] [DecidableEq V]
    (μ : U → ℝ) (f : U → V) (y : V) :
    law μ (fun x (_ : Unit) => f x) y = ∑ x, μ x * atom (f x) y := by
  unfold law atom
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : f x = y <;> simp [h]

end Deterministic
end
end Reach285
