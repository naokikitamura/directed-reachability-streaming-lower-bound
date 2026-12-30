import Reach285.AcceptInfo

/-! Information accounting after the correction step of v7 pp.7--9.
The correction record is split into the Boolean acceptance bit and
the remaining fixed-length record. Rejected continuations are padded. -/
namespace Reach285
noncomputable section
open JointInfo

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

namespace JointInfo

/-- Deterministic transcripts carry no additional information within the
context. This holds for every nonnormalized measure. -/
theorem pairInfo_constant {p : U × W → ℝ} (w₀ : W)
    (h : ∀ u w, w ≠ w₀ → p (u,w) = 0) : pairInfo p = 0 := by
  classical
  have hp (u : U) (w : W) : p (u,w) = if w = w₀ then p (u,w₀) else 0 := by
    by_cases he : w = w₀
    · simp [he]
    · simp [he,h u w he]
  have hr : row p = fun u => p (u,w₀) := by
    funext u
    unfold row
    calc
      _ = ∑ w, if w = w₀ then p (u,w₀) else 0 := Finset.sum_congr rfl fun w _ => hp u w
      _ = _ := by simp
  have hc (w : W) : col p w = if w = w₀ then ∑ u, p (u,w₀) else 0 := by
    by_cases he : w = w₀
    · simp [he,col]
    · simp [he,col,fun u => h u w he]
  have hP : entropyBits p = entropyBits (row p) := by
    simp only [entropyBits_eq_sum,Fintype.sum_prod_type,hr]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc
      _ = ∑ w, if w = w₀ then massEntropy (p (u,w₀)) else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hp u w]
        split <;> simp [massEntropy_zero]
      _ = _ := by simp
  have hC : entropyBits (col p) = massEntropy (∑ a, p a) := by
    rw [← row_mass,hr,entropyBits_eq_sum]
    simp_rw [hc]
    simp only [apply_ite,massEntropy_zero]
    simp
  rw [pairInfo,hP,hC]
  ring

omit [Fintype V] in
/-- A law on each fixed context may have a different padding value. -/
theorem jointCondInfo_constant {p : U × V × W → ℝ} [Fintype V] (pad : V → W)
    (h : ∀ u v w, w ≠ pad v → p (u,v,w) = 0) : jointCondInfo p = 0 := by
  unfold jointCondInfo
  exact Finset.sum_eq_zero fun v _ => pairInfo_constant (pad v) (fun u w => h u v w)

variable {D : Type} [Fintype D]

theorem dropLast_mass (p : U × V × W × D → ℝ) : ∑ u, dropLast p u = ∑ u, p u := by
  simp only [dropLast,Fintype.sum_prod_type]

theorem condThird_mass (p : U × V × W × D → ℝ) : ∑ u, condThird p u = ∑ u, p u := by
  simp only [condThird,Fintype.sum_prod_type]

theorem jointCondInfo_condThird_le {p : U × V × W × D → ℝ} (hp : ∀ u, 0 ≤ p u) :
    jointCondInfo (condThird p) ≤ jointCondInfo p := by
  rw [jointCondInfo_chain_last]
  exact le_add_of_nonneg_left (jointCondInfo_nonneg
    (fun u => Finset.sum_nonneg fun d _ => hp (u.1,u.2.1,u.2.2,d)))

end JointInfo

variable {T Z J : Type} [Fintype T] [Fintype Z] [Fintype J]

/-- The simulation records (T, D, Z, J), in the order used for the
accounting argument. J excludes the one-bit acceptance decision D.
Discard J and take a fixed flag value. -/
def simSlice (p : U × V × T × Bool × Z × J → ℝ) (d : Bool)
    (a : U × (V × T) × Z) : ℝ :=
  ∑ j, p (a.1,a.2.1.1,a.2.1.2,d,a.2.2,j)

/-- On accepted executions the simulation sublaw is dominated by the true
law. On rejection the continuation is a deterministic padding value.
The accounting uses one bit for D, at most w bits for J, and one bit
for applying equation (5). -/
theorem correction_information_bound {p : U × V × T × Bool × Z × J → ℝ}
    {trueLaw : U × (V × T) × Z → ℝ} (hp : IsLaw p) (ht : IsLaw trueLaw)
    (hdom : ∀ u, simSlice p true u ≤ trueLaw u)
    (pad : V × T → Z)
    (hpad : ∀ u v z, z ≠ pad v → simSlice p false (u,v,z) = 0)
    {w : Nat} (hw : Fintype.card J ≤ 2^w) :
    jointCondInfo p ≤ jointCondInfo (dropLast p) + jointCondInfo trueLaw + (w : ℝ) + 2 := by
  let q₁ : U × (V × T) × Bool × Z × J → ℝ := condThird p
  let q₂ : U × ((V × T) × Bool) × Z × J → ℝ := condThird q₁
  let q₃ : U × (((V × T) × Bool) × Z) × J → ℝ := condThird q₂
  have hq₁ : ∀ u, 0 ≤ q₁ u := fun u => hp.nonneg _
  have hq₂ : ∀ u, 0 ≤ q₂ u := fun u => hq₁ _
  have hq₃ : ∀ u, 0 ≤ q₃ u := fun u => hq₂ _
  have hm₁ : ∑ u, q₁ u = 1 := (condThird_mass p).trans hp.mass
  have hm₂ : ∑ u, q₂ u = 1 := (condThird_mass q₁).trans hm₁
  have hm₃ : ∑ u, q₃ u = 1 := (condThird_mass q₂).trans hm₂
  have hmD : ∑ u, dropLast q₁ u = 1 := (dropLast_mass q₁).trans hm₁
  have h₁ : jointCondInfo p = jointCondInfo (dropLast p) + jointCondInfo q₁ := jointCondInfo_chain_last p
  have h₂ : jointCondInfo q₁ = jointCondInfo (dropLast q₁) + jointCondInfo q₂ := jointCondInfo_chain_last q₁
  have h₃ : jointCondInfo q₂ = jointCondInfo (dropLast q₂) + jointCondInfo q₃ := jointCondInfo_chain_last q₂
  have hD := jointCondInfo_le_width (p := dropLast q₁)
    (fun u => Finset.sum_nonneg fun z _ => hq₁ (u.1,u.2.1,u.2.2,z))
    (w := 1) (by decide : Fintype.card Bool ≤ 2^1)
  rw [hmD,Nat.cast_one,one_mul] at hD
  have hJ := jointCondInfo_le_width hq₃ hw
  rw [hm₃,one_mul] at hJ
  let sim : U × (V × T) × Z × Bool → ℝ :=
    fun u => simSlice p u.2.2.2 (u.1,u.2.1,u.2.2.1)
  have hs : dropLast q₂ = condLast sim := by
    funext u
    rfl
  have hS : jointCondInfo (dropLast q₂) =
      jointCondInfo (simSlice p true) + jointCondInfo (simSlice p false) := by
    rw [hs,condLast_slices,Fintype.sum_bool]
  have hrej : jointCondInfo (simSlice p false) = 0 := jointCondInfo_constant pad hpad
  have hac : jointCondInfo (simSlice p true) ≤ jointCondInfo trueLaw + 1 :=
    dominated_info_bound (Q := simSlice p true) ht
      (fun u => Finset.sum_nonneg fun j _ => hp.nonneg _) hdom
  linarith only [h₁,h₂,h₃,hD,hJ,hS,hrej,hac]

/-- v7 p.9: if the early simulated prefix costs M_c, the complete true
prefix costs M_j and M_c ≤ M_j, then the completed simulated prefix costs
at most 2 M_j + h + 1, where h = w + 1 counts the entire correction. -/
theorem correction_information_budget {p : U × V × T × Bool × Z × J → ℝ}
    {truePrefix : U × V × T × Z → ℝ} (hp : IsLaw p) (ht : IsLaw truePrefix)
    (hdom : ∀ u, simSlice p true u ≤ condThird truePrefix u)
    (pad : V × T → Z)
    (hpad : ∀ u v z, z ≠ pad v → simSlice p false (u,v,z) = 0)
    {w : Nat} (hw : Fintype.card J ≤ 2^w) {Mc Mj : ℝ}
    (hMc : jointCondInfo (dropLast p) ≤ Mc) (hMj : jointCondInfo truePrefix ≤ Mj)
    (hmono : Mc ≤ Mj) :
    jointCondInfo p ≤ 2 * Mj + ((w : ℝ) + 1) + 1 := by
  have ht' : IsLaw (condThird truePrefix) := ⟨fun u => ht.nonneg _,
    (condThird_mass truePrefix).trans ht.mass⟩
  have h₁ := correction_information_bound hp ht' hdom pad hpad hw
  have h₂ := (jointCondInfo_condThird_le ht.nonneg).trans hMj
  linarith

end
end Reach285
