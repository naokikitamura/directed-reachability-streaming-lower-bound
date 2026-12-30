import Reach285.SelectError

/-! Law-level realization of p.7: retain the old prefix, accept by a
probability depending on the raw central input and old record, resample
the true continuation, and pad on rejection. This does not yet implement
the local decoder or the bounded quantized correction messages. -/
namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling

namespace CorrectionLaw

variable {U V T Z J : Type} [Fintype U] [Fintype V] [Fintype T] [Fintype Z] [Fintype J]

def decision (a : ℝ) (d : Bool) := if d then a else 1-a

theorem decision_law {a : ℝ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) : IsLaw (decision a) := by
  constructor
  · intro d; cases d <;> simp [decision,h₀,sub_nonneg.mpr h₁]
  · simp [decision]

variable [DecidableEq Z]

def continuation (K : V → U → T → Z → ℝ) (pad : V × T → Z)
    (v : V) (u : U) (t : T) (d : Bool) (z : Z) : ℝ :=
  if d then K v u t z else if z = pad (v,t) then 1 else 0

omit [Fintype U] [Fintype V] [Fintype T] in
theorem continuation_law (K : V → U → T → Z → ℝ) (pad : V × T → Z)
    (hK : ∀ v u t, IsLaw (K v u t)) (v : V) (u : U) (t : T) (d : Bool) :
    IsLaw (continuation K pad v u t d) := by
  cases d
  · constructor
    · intro z; simp [continuation]; split <;> norm_num
    · simp [continuation]
  · exact hK v u t

/-- One normalized channel for the complete law in information order
(T,D,Z,J). The residual record J is allowed to depend on acceptance,
the old prefix, and C. No restriction on its generation is hidden. -/
def corrected (q : V → U → T → ℝ) (a : V → U → T → ℝ)
    (K : V → U → T → Z → ℝ) (pad : V × T → Z)
    (L : V → U → T → Bool → J → ℝ) (v : V) (u : U) (r : T × Bool × Z × J) : ℝ :=
  q v u r.1 * (decision (a v u r.1) r.2.1 *
    (continuation K pad v u r.1 r.2.1 r.2.2.1 * L v u r.1 r.2.1 r.2.2.2))

omit [Fintype U] [Fintype V] in
theorem corrected_law (q : V → U → T → ℝ) (a : V → U → T → ℝ)
    (K : V → U → T → Z → ℝ) (pad : V × T → Z) (L : V → U → T → Bool → J → ℝ)
    (hq : ∀ v u, IsLaw (q v u)) (ha₀ : ∀ v u t, 0 ≤ a v u t)
    (ha₁ : ∀ v u t, a v u t ≤ 1) (hK : ∀ v u t, IsLaw (K v u t))
    (hL : ∀ v u t d, IsLaw (L v u t d)) (v : V) (u : U) :
    IsLaw (corrected q a K pad L v u) := by
  constructor
  · intro r
    exact mul_nonneg ((hq v u).nonneg _)
      (mul_nonneg ((decision_law (ha₀ v u _) (ha₁ v u _)).nonneg _)
        (mul_nonneg ((continuation_law K pad hK v u _ _).nonneg _) ((hL v u _ _).nonneg _)))
  · simp only [corrected,Fintype.sum_prod_type,← Finset.mul_sum,(hL _ _ _ _).mass,mul_one,
      (continuation_law K pad hK _ _ _ _).mass,
      (decision_law (ha₀ _ _ _) (ha₁ _ _ _)).mass,(hq _ _).mass]

def trueChannel (p : V → U → T → ℝ) (K : V → U → T → Z → ℝ)
    (v : V) (u : U) (r : T × Z) : ℝ :=
  p v u r.1 * K v u r.1 r.2

omit [Fintype U] [Fintype V] [DecidableEq Z] in
theorem trueChannel_law (p : V → U → T → ℝ) (K : V → U → T → Z → ℝ)
    (hp : ∀ v u, IsLaw (p v u)) (hK : ∀ v u t, IsLaw (K v u t)) (v : V) (u : U) :
    IsLaw (trueChannel p K v u) := by
  constructor
  · intro r; exact mul_nonneg ((hp v u).nonneg r.1) ((hK v u r.1).nonneg r.2)
  · simp only [trueChannel,Fintype.sum_prod_type,← Finset.mul_sum,(hK _ _ _).mass,mul_one,(hp _ _).mass]

omit [Fintype U] [Fintype V] [Fintype T] in
/-- The marginal on (C,F,T) of the corrected law is precisely the
comparison experiment, including at the last uncorrected prefix c. -/
theorem early_marginal (ρ : U → V → ℝ)
    (q : V → U → T → ℝ) (a : V → U → T → ℝ)
    (K : V → U → T → Z → ℝ) (pad : V × T → Z) (L : V → U → T → Bool → J → ℝ)
    (ha₀ : ∀ v u t, 0 ≤ a v u t) (ha₁ : ∀ v u t, a v u t ≤ 1)
    (hK : ∀ v u t, IsLaw (K v u t)) (hL : ∀ v u t d, IsLaw (L v u t d)) :
    JointInfo.dropLast (fun r : U × V × T × Bool × Z × J =>
      ρ r.1 r.2.1 * corrected q a K pad L r.2.1 r.1 r.2.2) =
      fun r : U × V × T => ρ r.1 r.2.1 * q r.2.1 r.1 r.2.2 := by
  funext r
  simp only [JointInfo.dropLast,corrected,Fintype.sum_prod_type,← Finset.mul_sum,(hL _ _ _ _).mass,
    mul_one,(continuation_law K pad hK _ _ _ _).mass,
    (decision_law (ha₀ _ _ _) (ha₁ _ _ _)).mass]

omit [Fintype U] [Fintype V] [Fintype T] [Fintype Z] in
/-- Accepted sublaw equals the old law times the acceptance probability
times the true continuation. In particular no extra conditioning loss
from private resampling occurs in the accepted sublaw. -/
theorem accepted_slice (ρ : U → V → ℝ)
    (q : V → U → T → ℝ) (a : V → U → T → ℝ)
    (K : V → U → T → Z → ℝ) (pad : V × T → Z) (L : V → U → T → Bool → J → ℝ)
    (hL : ∀ v u t d, IsLaw (L v u t d)) (r : U × (V × T) × Z) :
    simSlice (fun t : U × V × T × Bool × Z × J =>
      ρ t.1 t.2.1 * corrected q a K pad L t.2.1 t.1 t.2.2) true r =
      ρ r.1 r.2.1.1 * (q r.2.1.1 r.1 r.2.1.2 * a r.2.1.1 r.1 r.2.1.2 *
        K r.2.1.1 r.1 r.2.1.2 r.2.2) := by
  simp only [simSlice,corrected,decision,continuation,if_true,← Finset.mul_sum,(hL _ _ _ _).mass,mul_one]
  ring

omit [Fintype U] [Fintype V] [Fintype T] [Fintype Z] in
theorem accepted_domination (ρ : U → V → ℝ)
    (p q a : V → U → T → ℝ) (K : V → U → T → Z → ℝ)
    (pad : V × T → Z) (L : V → U → T → Bool → J → ℝ)
    (hρ : ∀ u v, 0 ≤ ρ u v) (hK : ∀ v u t z, 0 ≤ K v u t z)
    (hL : ∀ v u t d, IsLaw (L v u t d))
    (ha : ∀ v u t, q v u t * a v u t ≤ p v u t)
    (r : U × (V × T) × Z) :
    simSlice (fun t : U × V × T × Bool × Z × J =>
      ρ t.1 t.2.1 * corrected q a K pad L t.2.1 t.1 t.2.2) true r ≤
      JointInfo.condThird (fun t : U × V × T × Z =>
        ρ t.1 t.2.1 * trueChannel p K t.2.1 t.1 t.2.2) r := by
  rw [accepted_slice ρ q a K pad L hL]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ha _ _ _) (hK _ _ _ _)) (hρ _ _)

omit [Fintype U] [Fintype V] [Fintype T] [Fintype Z] in
theorem rejected_padding (ρ : U → V → ℝ)
    (q a : V → U → T → ℝ) (K : V → U → T → Z → ℝ)
    (pad : V × T → Z) (L : V → U → T → Bool → J → ℝ)
    (u : U) (v : V × T) (z : Z) (h : z ≠ pad v) :
    simSlice (fun t : U × V × T × Bool × Z × J =>
      ρ t.1 t.2.1 * corrected q a K pad L t.2.1 t.1 t.2.2) false (u,v,z) = 0 := by
  simp [simSlice,corrected,continuation,h]

end CorrectionLaw
end
end Reach285
