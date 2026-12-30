import Reach285.TreeHardness

/-! A concrete root threshold is sufficient for the contradiction.
No unproved asymptotic estimate is used. -/
namespace Reach285.RecGraph
noncomputable section

theorem mesh_eq (k : Nat) : mesh k = 1/(2:ℝ)^(k^2) := by
  rw [mesh,Nat.cast_pow,Nat.cast_ofNat]

theorem three_pow_bound (k : Nat) : (3:ℝ)^(4*k) ≤ (2:ℝ)^(8*k) := by
  calc
    _ ≤ (4:ℝ)^(4*k) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = _ := by
      rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul]
      congr 1
      omega

theorem scaled_error {a b : Nat} {C : ℝ} (h : a+14 ≤ b)
    (hC : 12*C ≤ (2:ℝ)^14) :
    (2:ℝ)^a*(C/(2:ℝ)^b) ≤ 1/12 := by
  have hp := two_pow_pos a
  have hp' := two_pow_pos b
  have hh := two_pow_mono h
  rw [pow_add] at hh
  calc
    _ = ((2:ℝ)^a*C)/(2:ℝ)^b := by ring
    _ ≤ 1/12 := by
      apply (div_le_iff₀ hp').mpr
      have hm := mul_le_mul_of_nonneg_left hC hp.le
      linarith

theorem leaf_scaled (k : Nat) (hk : 1 ≤ k) :
    (2:ℝ)^(8*k)*leafError k ≤ 1/12 := by
  unfold leafError
  exact scaled_error (by omega) (by norm_num)

theorem mesh_scaled (k : Nat) (hk : 12 ≤ k) :
    (2:ℝ)^(8*k)*(2*mesh k) ≤ 1/12 := by
  rw [mesh_eq,show 2*(1/(2:ℝ)^(k^2)) = 2/(2:ℝ)^(k^2) by ring]
  have hh : 12*k ≤ k^2 := by simpa only [pow_two] using Nat.mul_le_mul_right k hk
  exact scaled_error (by omega) (by norm_num)

theorem root_error_small (k : Nat) (hk : 12 ≤ k) :
    errorBudget k (4*k) ≤ 1/6 := by
  have hn : 0 ≤ leafError k+2*mesh k :=
    add_nonneg (leafError_pos k).le (mul_nonneg (by norm_num) (mesh_pos k).le)
  calc
    _ ≤ (3:ℝ)^(4*k)*(leafError k+2*mesh k) := errorBudget_upper _ _
    _ ≤ (2:ℝ)^(8*k)*(leafError k+2*mesh k) :=
      mul_le_mul_of_nonneg_right (three_pow_bound k) hn
    _ = (2:ℝ)^(8*k)*leafError k + (2:ℝ)^(8*k)*(2*mesh k) := by ring
    _ ≤ 1/12+1/12 := add_le_add (leaf_scaled k (by omega)) (mesh_scaled k hk)
    _ = _ := by norm_num

theorem root_Hu_small (k : Nat) (hk : 12 ≤ k) :
    Hu (D H0_pos (rootTree k) candidates_pos) 0 (2^k) (rootInfo k) (1/6) :=
  Hu_error_mono _ (root_Hu k (by omega)) (root_error_small k hk)

end
end Reach285.RecGraph
