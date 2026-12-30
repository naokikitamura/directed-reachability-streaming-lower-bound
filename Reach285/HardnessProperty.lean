import Reach285.MultiRound

/-! Generic input pairs and the uniform H_u(r;M;eps) property.
Latent variables are used in conditioning and never passed to the local
decoders. The public seed is independent of the input/latent draw.
A family's conditional law of the raw inputs is a product. -/
namespace Reach285
noncomputable section
open OutputGap JointInfo

structure InputFamily (Θ I J : Type) [Fintype Θ] [Fintype I] [Fintype J] where
  latent : Θ → ℝ
  left : Bool → Θ → I → ℝ
  right : Bool → Θ → J → ℝ
  latent_law : IsLaw latent
  left_law : ∀ z t, IsLaw (left z t)
  right_law : ∀ z t, IsLaw (right z t)

structure LocalKernels (R I J X Z : Type) [Fintype X] [Fintype Z] where
  f : R → I → X → ℝ
  g : R → J → Z → ℝ
  f_law : ∀ r i, IsLaw (f r i)
  g_law : ∀ r j, IsLaw (g r j)

variable {Θ I J R X Z T : Type}
  [Fintype Θ] [Fintype I] [Fintype J] [Fintype R] [Fintype X] [Fintype Z] [Fintype T]

theorem product_law {U V : Type} [Fintype U] [Fintype V]
    {p : U → ℝ} {q : V → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    IsLaw (fun u : U × V => p u.1 * q u.2) := by
  constructor
  · exact fun u => mul_nonneg (hp.nonneg u.1) (hq.nonneg u.2)
  · simp only [Fintype.sum_prod_type,← Finset.mul_sum,hq.mass,mul_one,hp.mass]

namespace InputFamily
variable (D : InputFamily Θ I J)

def raw (z : Bool) (θ : Θ) (u : I × J) : ℝ := D.left z θ u.1 * D.right z θ u.2

theorem raw_law (z : Bool) (θ : Θ) : IsLaw (D.raw z θ) :=
  product_law (D.left_law z θ) (D.right_law z θ)

def context (ν : R → ℝ) (t : Θ × R) : ℝ := D.latent t.1 * ν t.2

theorem context_law {ν : R → ℝ} (hν : IsLaw ν) : IsLaw (D.context ν) :=
  product_law D.latent_law hν

end InputFamily

namespace LocalKernels
variable (κ : LocalKernels R I J X Z)

def run (p : R → X → Z → T) (r : R) (u : I × J) : T → ℝ :=
  rectLaw (κ.f r u.1) (κ.g r u.2) (p r)

omit [Fintype I] [Fintype J] [Fintype R] in
theorem run_law (p : R → X → Z → T) (r : R) (u : I × J) : IsLaw (κ.run p r u) :=
  (κ.f_law ..).rect (κ.g_law ..) _

end LocalKernels

namespace InputFamily
variable (D : InputFamily Θ I J) (κ : LocalKernels R I J X Z)

/-- The complete joint law, in the order raw input, latent/public context,
and record. Only the local decoders and protocol use the raw input. -/
def jointInput (ν : R → ℝ) (p : R → X → Z → T) (z : Bool) :
    (I × J) × (Θ × R) × T → ℝ :=
  fun u => D.context ν u.2.1 * (D.raw z u.2.1.1 u.1 * κ.run p u.2.1.2 u.1 u.2.2)

theorem jointInput_law {ν : R → ℝ} (hν : IsLaw ν) (p : R → X → Z → T) (z : Bool) :
    IsLaw (D.jointInput κ ν p z) := by
  constructor
  · intro u
    exact mul_nonneg ((D.context_law hν).nonneg u.2.1)
      (mul_nonneg ((D.raw_law z u.2.1.1).nonneg u.1) ((κ.run_law p u.2.1.2 u.1).nonneg u.2.2))
  · unfold jointInput
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Θ × R) (α₂ := T)]
    simp only [← Finset.mul_sum,(κ.run_law p _ _).mass,mul_one]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,(D.raw_law z _).mass,mul_one,(D.context_law hν).mass]

/-- Budget is always charged on the *raw* zero input, not on the local
private state. -/
def budget (ν : R → ℝ) (p : R → X → Z → T) : ℝ :=
  condInfoBits (D.context ν) (fun t => D.raw false t.1) (fun t => κ.run p t.2)

theorem budget_eq_joint {ν : R → ℝ} (hν : IsLaw ν) (p : R → X → Z → T) :
    D.budget κ ν p = jointCondInfo (D.jointInput κ ν p false) := by
  exact (jointCondInfo_kernel _ _ _ (D.context_law hν).nonneg
    (fun t => D.raw_law false t.1) (fun t u => κ.run_law p t.2 u)).symm

def obs (ν : R → ℝ) (p : R → X → Z → T) (z : Bool) :
    (Θ × R) × T → ℝ :=
  tagged (D.context ν) (fun t => mixture (D.raw z t.1) (κ.run p t.2))

omit [Fintype R] [Fintype T] in
theorem obs_eq (ν : R → ℝ) (p : R → X → Z → T) (z : Bool) :
    D.obs κ ν p z = fun u => ∑ x, D.jointInput κ ν p z (x,u.1,u.2) := by
  funext u
  simp only [obs,tagged,mixture,jointInput,Finset.mul_sum]

theorem obs_law {ν : R → ℝ} (hν : IsLaw ν) (p : R → X → Z → T) (z : Bool) :
    IsLaw (D.obs κ ν p z) := by
  constructor
  · rw [D.obs_eq]
    exact fun u => Finset.sum_nonneg fun x _ => (D.jointInput_law κ hν p z).nonneg (x,u.1,u.2)
  · rw [D.obs_eq,Finset.sum_comm]
    exact ((Fintype.sum_prod_type (f := D.jointInput κ ν p z)).symm).trans
      (D.jointInput_law κ hν p z).mass

theorem obs_tv (ν : R → ℝ) (hν : IsLaw ν) (p : R → X → Z → T) :
    tv (D.obs κ ν p false) (D.obs κ ν p true) =
      ∑ t : Θ × R, D.context ν t *
        tv (mixture (D.raw false t.1) (κ.run p t.2))
           (mixture (D.raw true t.1) (κ.run p t.2)) :=
  tagged_tv (D.context_law hν) _ _

end InputFamily

/-- All finite protocols with a rectangular arbitrary initial dialogue,
r simultaneous rounds and a rectangular short block of width u before
each round, under the raw zero-input budgets of *all* completed prefixes.

The rectangular block class is a deliberate (possibly strict) superclass
of actual short dialogues. No latent information is an input to the
protocol. -/
def Hu (D : InputFamily Θ I J) (u r : Nat) (M : Nat → ℝ) (eps : ℝ) : Prop :=
  ∀ (R X Z P C A B : Type) [Fintype R] [Fintype X] [Fintype Z] [Fintype P]
    [Fintype C] [Fintype A] [Fintype B],
    ∀ (ν : R → ℝ) (κ : LocalKernels R I J X Z) (π : Rounds R X Z P C A B),
      IsLaw ν → Fintype.card C ≤ 2^u →
      (∀ i ≤ r, D.budget κ ν (π.trace i) ≤ M i) →
      tv (D.obs κ ν (π.trace r) false) (D.obs κ ν (π.trace r) true) ≤ eps

end
end Reach285
