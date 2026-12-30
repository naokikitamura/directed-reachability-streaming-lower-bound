import Reach285.BaseInputs

/-! One final simultaneous round after an arbitrary finite rectangular prefix.
The two local kernels can include independent private coins; public randomness
is incorporated in the shared external label, never in the tested marks. -/
namespace Reach285.Base
noncomputable section
open Reweight Matching OutputGap

variable {d : Nat} {R X Z Y A B : Type}
  [Fintype X] [Fintype Z] [Fintype Y] [Fintype A] [Fintype B]

structure Proc (d : Nat) (R X Z Y A B : Type) [Fintype X] [Fintype Z] where
  f : R → Config (d+1) → MatrixIn (d+1) → X → ℝ
  g : R → Config (d+1) → Z → ℝ
  pre : R → X → Z → Y
  sendA : R → Y → X → A
  sendB : R → Y → Z → B
  f_law : ∀ r a m, IsLaw (f r a m)
  g_law : ∀ r b, IsLaw (g r b)
  rectangle : ∀ r, Rectangular (pre r)

abbrev Ctx (R : Type) (d : Nat) := R × Site (d+1)
abbrev MatrixCtx (R : Type) (d : Nat) := Ctx R d × MatrixIn (d+1)

namespace Proc
variable (π : Proc d R X Z Y A B)

def transcript (r : R) := addLeft (π.pre r) (π.sendA r)
def full (r : R) := addRight (π.transcript r) (fun t => π.sendB r t.1)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem transcript_rect (r : R) : Rectangular (π.transcript r) :=
  (π.rectangle r).addLeft (π.sendA r)

def inputA (t : MatrixCtx R d) (a : Config d) : X → ℝ :=
  π.f t.1.1 (extend t.1.2 (true,true) a) (setEntry t.1.2 false t.2)

def inputB (t : MatrixCtx R d) (b : Config d) : Z → ℝ :=
  π.g t.1.1 (extend t.1.2 (true,true) b)

def pairRaw (t : Ctx R d) (m x : Config d) (b : MatrixIn (d+1)) (z : Bool) :
    Config (d+1) × MatrixIn (d+1) × Config (d+1) :=
  (extend t.2 (true,true) (alice m x),setEntry t.2 z b,extend t.2 (true,true) (bob m x))

def rawPrior (d : Nat) (w : MatrixIn (d+1) × Config d) : ℝ :=
  matrixPrior (d+1) w.1 * prior d w.2

theorem rawPrior_law (d : Nat) : IsLaw (rawPrior d) := by
  constructor
  · intro w
    exact mul_nonneg ((matrixPrior_law _).nonneg _) ((prior_law _).nonneg _)
  · rw [Fintype.sum_prod_type]
    simp only [rawPrior, ← Finset.mul_sum, (prior_law d).mass, mul_one, (matrixPrior_law _).mass]

/-- The two raw private inputs (excluding unobserved coins). -/
abbrev Raw (d : Nat) := Config (d+1) × MatrixIn (d+1) × Config (d+1)

def rawLaw (t : Ctx R d) (m : Config d) (z : Bool) : Raw d → ℝ :=
  push (fun w : MatrixIn (d+1) × Config d => pairRaw t m w.2 w.1 z) (rawPrior d)

def rawRun {T : Type} (P : R → X → Z → T) (r : R) (w : Raw d) : T → ℝ :=
  rectLaw (π.f r w.1 w.2.1) (π.g r w.2.2) (P r)

omit [Fintype Y] [Fintype A] [Fintype B] in
theorem rawRun_law {T : Type} [Fintype T] (P : R → X → Z → T) (r : R) (w : Raw d) :
    IsLaw (π.rawRun P r w) := (π.f_law ..).rect (π.g_law ..) _

variable [Fintype R]

def ctxLaw (ν : R → ℝ) (t : Ctx R d) : ℝ := ν t.1 * FiveLayers.location d t.2

theorem ctxLaw_law {ν : R → ℝ} (hν : IsLaw ν) : IsLaw (ctxLaw (d := d) ν) := by
  constructor
  · intro t; exact mul_nonneg (hν.nonneg _) ((FiveLayers.location_law d).nonneg _)
  · rw [Fintype.sum_prod_type]
    simp only [ctxLaw, ← Finset.mul_sum, (FiveLayers.location_law d).mass, mul_one, hν.mass]

def matrixCtxLaw (ν : R → ℝ) (t : MatrixCtx R d) : ℝ :=
  ctxLaw ν t.1 * matrixPrior (d+1) t.2

theorem matrixCtxLaw_law {ν : R → ℝ} (hν : IsLaw ν) : IsLaw (matrixCtxLaw (d := d) ν) := by
  constructor
  · intro t
    exact mul_nonneg ((ctxLaw_law hν).nonneg _) ((matrixPrior_law _).nonneg _)
  · rw [Fintype.sum_prod_type]
    simp only [matrixCtxLaw, ← Finset.mul_sum, (matrixPrior_law _).mass, mul_one,
      (ctxLaw_law hν).mass]

/-- I(U;T | h, inactive marks, R) for the unmodified zero experiment.
The active marks can be included independently without changing this value. -/
def budget {T : Type} [Fintype T] (ν : R → ℝ) (P : R → X → Z → T) : ℝ :=
  ∑ t : Ctx R d, ctxLaw ν t * (∑ m, prior d m *
    infoBits (rawLaw t m false) (π.rawRun P t.1))

def prefixAt (t : MatrixCtx R d) (m x : Config d) : Y → ℝ :=
  experiment (π.inputA t) (π.inputB t) (π.pre t.1.1) m x

omit [Fintype A] [Fintype B] [Fintype R] in
theorem prefixAt_law (t : MatrixCtx R d) (m x : Config d) : IsLaw (π.prefixAt t m x) :=
  (π.f_law ..).rect (π.g_law ..) _

omit [Fintype A] [Fintype B] in
theorem prefix_budget (ν : R → ℝ) (hν : IsLaw ν) :
    ∑ t : MatrixCtx R d, matrixCtxLaw ν t *
      condInfoBits (prior d) (fun _ => prior d) (π.prefixAt t) ≤
        π.budget ν π.pre := by
  exact condition_matrix_raw (ctxLaw_law hν) (fun _ => matrixPrior_law _)
    (fun t m bx => pairRaw t m bx.2 bx.1 false) (fun t _ => π.rawRun π.pre t.1)
    (fun t _ u => π.rawRun_law π.pre t.1 u)

def matrixRun (t : ForceBits.Context (Ctx R d) d) (b : MatrixIn (d+1)) : Y × A → ℝ :=
  π.rawRun π.transcript t.1.1 (pairRaw t.1 t.2.1 t.2.2 b false)

omit [Fintype B] [Fintype R] in
theorem matrixRun_law (t : ForceBits.Context (Ctx R d) d) (b : MatrixIn (d+1)) :
    IsLaw (π.matrixRun t b) := π.rawRun_law _ _ _

omit [Fintype B] in
/-- The last information budget permits revealing the inactive bit vector
before reading an entry. It charges information in the raw inputs, not in
the auxiliary independent random coins. -/
theorem matrix_budget (ν : R → ℝ) (hν : IsLaw ν) :
    condInfoBits (ForceBits.baseline d (ctxLaw ν)) (fun _ => matrixPrior (d+1))
      π.matrixRun ≤ π.budget ν π.transcript := by
  unfold condInfoBits budget
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [ForceBits.baseline, Fintype.sum_prod_type, ← Finset.mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ((ctxLaw_law hν).nonneg t)
  refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ ((prior_law d).nonneg m)
  rw [rawLaw, infoBits_push]
  let K := fun (x : Config d) (b : MatrixIn (d+1)) =>
    π.rawRun π.transcript t.1 (pairRaw t m x b false)
  have hi := condInfoBits_le_joint (prior d) (fun _ => matrixPrior (d+1)) K
    (prior_law d).nonneg (prior_law d).mass (fun _ => (matrixPrior_law _).nonneg)
    (fun _ => (matrixPrior_law _).mass) (fun _ _ => (π.rawRun_law ..).nonneg)
    (fun _ _ => (π.rawRun_law ..).mass)
  -- The product law is the same after reversing the two independent inputs.
  have hs : infoBits (fun r : Config d × MatrixIn (d+1) => prior d r.1 * matrixPrior (d+1) r.2)
      (fun r => K r.1 r.2) =
      infoBits (rawPrior d) (fun w => K w.2 w.1) := by
    have hm : mixture (fun r : Config d × MatrixIn (d+1) => prior d r.1 * matrixPrior (d+1) r.2)
        (fun r => K r.1 r.2) = mixture (rawPrior d) (fun w => K w.2 w.1) := by
      funext y
      exact (Equiv.sum_comp (Equiv.prodComm (MatrixIn (d+1)) (Config d))
        (fun r => prior d r.1 * matrixPrior (d+1) r.2 * K r.1 r.2 y)).symm.trans
          (Finset.sum_congr rfl fun w _ => by simp only [rawPrior, Equiv.prodComm_apply, Prod.swap]; rw [mul_comm (prior d w.2)])
    rw [infoBits, infoBits, hm]
    exact (Equiv.sum_comp (Equiv.prodComm (MatrixIn (d+1)) (Config d))
      (fun r => prior d r.1 * matrixPrior (d+1) r.2 * klBits (K r.1 r.2)
        (mixture (rawPrior d) (fun w => K w.2 w.1)))).symm.trans
          (Finset.sum_congr rfl fun w _ => by simp only [rawPrior, Equiv.prodComm_apply, Prod.swap]; rw [mul_comm (prior d w.2)])
  exact hi.trans_eq hs

end Proc

end
end Reach285.Base
