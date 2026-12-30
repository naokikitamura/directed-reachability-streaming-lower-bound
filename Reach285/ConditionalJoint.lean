import Reach285.JointInfo

/-! Joint conditional information, entropy identities and the chain rule. -/
namespace Reach285
noncomputable section
open JointInfo

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W]

/-- I(U;W | V), extended homogeneously to subprobability measures.
The slice formula also defines it when some or all contexts have zero mass. -/
def jointCondInfo (p : U × V × W → ℝ) : ℝ :=
  ∑ v, pairInfo (fun u : U × W => p (u.1,v,u.2))

theorem jointCondInfo_nonneg {p : U × V × W → ℝ} (hp : ∀ u, 0 ≤ p u) :
    0 ≤ jointCondInfo p :=
  Finset.sum_nonneg fun v _ => pairInfo_nonneg (fun u => hp (u.1,v,u.2))

theorem jointCondInfo_le_width {p : U × V × W → ℝ} (hp : ∀ u, 0 ≤ p u)
    {w : Nat} (hw : Fintype.card W ≤ 2^w) : jointCondInfo p ≤ (∑ u, p u) * w := by
  unfold jointCondInfo
  calc
    _ ≤ ∑ v : V, (∑ u : U × W, p (u.1,v,u.2)) * (w : ℝ) :=
      Finset.sum_le_sum fun v _ => pairInfo_le_width (fun u => hp (u.1,v,u.2)) hw
    _ = _ := by
      simp only [← Finset.sum_mul,Fintype.sum_prod_type]
      rw [Finset.sum_comm]

theorem jointCondInfo_scale {p : U × V × W → ℝ} (hp : ∀ u, 0 ≤ p u) {a : ℝ} (ha : 0 ≤ a) :
    jointCondInfo (fun u => a * p u) = a * jointCondInfo p := by
  simp only [jointCondInfo,pairInfo_scale (fun u => hp (u.1,_,u.2)) ha,Finset.mul_sum]

theorem jointCondInfo_zero : jointCondInfo (fun _ : U × V × W => (0:ℝ)) = 0 := by
  simp only [jointCondInfo,pairInfo_zero,Finset.sum_const_zero]

/-- Agreement with the previous channel-based definition. -/
theorem jointCondInfo_kernel (ν : V → ℝ) (μ : V → U → ℝ) (K : V → U → W → ℝ)
    (hν : ∀ v, 0 ≤ ν v) (hμ : ∀ v, IsLaw (μ v)) (hK : ∀ v u, IsLaw (K v u)) :
    jointCondInfo (fun t : U × V × W => ν t.2.1 * (μ t.2.1 t.1 * K t.2.1 t.1 t.2.2)) =
      condInfoBits ν μ K := by
  unfold jointCondInfo condInfoBits
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pairInfo_scale (fun u => mul_nonneg ((hμ v).nonneg u.1) ((hK v u.1).nonneg u.2))
      (hν v),pairInfo_kernel _ _ (hμ v) (hK v)]

namespace JointInfo

def uv (p : U × V × W → ℝ) (a : U × V) : ℝ := ∑ w, p (a.1,a.2,w)
def vw (p : U × V × W → ℝ) (a : V × W) : ℝ := ∑ u, p (u,a.1,a.2)
def vMarg (p : U × V × W → ℝ) (v : V) : ℝ := ∑ u, ∑ w, p (u,v,w)

theorem jointCondInfo_entropy (p : U × V × W → ℝ) :
    jointCondInfo p = entropyBits (uv p) + entropyBits (vw p) -
      entropyBits p - entropyBits (vMarg p) := by
  simp only [jointCondInfo,pairInfo,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    entropyBits_eq_sum,row,col,uv,vw,vMarg,Fintype.sum_prod_type]
  have h₁ : (∑ v : V, ∑ u : U, massEntropy (∑ w : W, p (u,v,w))) =
      ∑ u : U, ∑ v : V, massEntropy (∑ w : W, p (u,v,w)) := Finset.sum_comm
  have h₂ : (∑ v : V, ∑ u : U, ∑ w : W, massEntropy (p (u,v,w))) =
      ∑ u : U, ∑ v : V, ∑ w : W, massEntropy (p (u,v,w)) := Finset.sum_comm
  rw [h₁,h₂]

variable {D : Type} [Fintype D]

/-- Forget last component. -/
def dropLast (p : U × V × W × D → ℝ) (a : U × V × W) : ℝ :=
  ∑ d, p (a.1,a.2.1,a.2.2,d)

/-- Forget the third component. -/
def dropThird (p : U × V × W × D → ℝ) (a : U × V × D) : ℝ :=
  ∑ w, p (a.1,a.2.1,w,a.2.2)

/-- Treat W as part of the conditioning variable. -/
def condThird (p : U × V × W × D → ℝ) (a : U × (V × W) × D) : ℝ :=
  p (a.1,a.2.1.1,a.2.1.2,a.2.2)

/-- Treat D as part of the conditioning variable. -/
def condLast (p : U × V × W × D → ℝ) (a : U × (V × D) × W) : ℝ :=
  p (a.1,a.2.1.1,a.2.2,a.2.1.2)

/-- Chain rule: I(U;WD|V) = I(U;W|V)+I(U;D|VW). -/
theorem jointCondInfo_chain_last (p : U × V × W × D → ℝ) :
    jointCondInfo p = jointCondInfo (dropLast p) + jointCondInfo (condThird p) := by
  simp only [jointCondInfo_entropy,uv,vw,vMarg,dropLast,condThird,
    entropyBits_eq_sum,Fintype.sum_prod_type]
  ring

/-- Chain rule in the other order: I(U;WD|V)=I(U;D|V)+I(U;W|VD). -/
theorem jointCondInfo_chain_third (p : U × V × W × D → ℝ) :
    jointCondInfo p = jointCondInfo (dropThird p) + jointCondInfo (condLast p) := by
  simp only [jointCondInfo_entropy,uv,vw,vMarg,dropThird,condLast,
    entropyBits_eq_sum,Fintype.sum_prod_type]
  have h₁ (u : U) (v : V) : (∑ w : W, ∑ d : D, p (u,v,w,d)) =
      ∑ d : D, ∑ w : W, p (u,v,w,d) := Finset.sum_comm
  have h₂ (v : V) :
      (∑ w : W, ∑ d : D, massEntropy (∑ u : U, p (u,v,w,d))) =
      ∑ d : D, ∑ w : W, massEntropy (∑ u : U, p (u,v,w,d)) := Finset.sum_comm
  have h₃ (u : U) (v : V) :
      (∑ w : W, ∑ d : D, massEntropy (p (u,v,w,d))) =
      ∑ d : D, ∑ w : W, massEntropy (p (u,v,w,d)) := Finset.sum_comm
  simp_rw [← h₁,← h₂,← h₃]
  ring

/-- Conditioning on the last coordinate: sum the homogeneous information
    over slices, rather than conditioning on events of zero mass. -/
theorem condLast_slices (p : U × V × W × D → ℝ) :
    jointCondInfo (condLast p) = ∑ d, jointCondInfo (fun t : U × V × W => p (t.1,t.2.1,t.2.2,d)) := by
  simp only [jointCondInfo,condLast,Fintype.sum_prod_type]
  rw [Finset.sum_comm]

end JointInfo

end
end Reach285
