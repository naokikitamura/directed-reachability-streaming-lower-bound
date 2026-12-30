import Reach285.CheckerLate

/-! Late budget of the actual corrected checker protocol. -/
namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap SelectFamily CheckerEmbedding CheckerBudget
open Correction ChangeProtocol ChangeSampling ChangeLaw

namespace CheckerLate
set_option synthInstance.maxSize 4096
variable {G H S L I J U V R X Z P C D E : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype R] [Fintype X] [Fintype Z] [Fintype P] [Fintype C] [Fintype D] [Fintype E]
  [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq D] [DecidableEq E]

theorem late_info {c n m : Nat} (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E)
    (x₀ : H) (a₀ : X) (b₀ : Z) {M : ℝ}
    (hM : (family A B hg hh).budget κ ν (π.trace (c+n)) ≤ M) :
    condInfoBits (groupWeight A B ν) (fun v => prodMass (bZero B v.2.2.2.1))
        (centralLaw (2^m) c n A κ π pad x₀) ≤ 2*M + (8*m+64 : Nat) + 2 := by
  let w := groupWeight (G := G) (H := H) A B ν
  let μ := fun v : GroupContext G H S L R => bZero B v.2.2.2.1
  let K := centralLaw (L := L) (2^m) c n A κ π pad x₀
  have hw : IsLaw w := groupWeight_law (G := G) (H := H) A B hν hg
  have hm (v : GroupContext G H S L R) (i : G × H) : IsLaw (μ v i) := B.raw_law false _
  have hK : ∀ v q, IsLaw (K v q) := centralLaw_law (L := L) (2^m) c n A κ π pad x₀
  have he : jointCondInfo (productJoint w μ K) = condInfoBits w (fun v => prodMass (μ v)) K :=
    jointCondInfo_kernel w (fun v => prodMass (μ v)) K hw.nonneg (fun v => prodLaw (hm v)) hK
  have hb := late_joint_bound (c := c) (n := n) (m := m) A B hg hh κ ν hν π pad x₀ a₀ b₀ hM
  change jointCondInfo (productJoint w μ K) ≤ _ at hb
  change condInfoBits w (fun v => prodMass (μ v)) K ≤ _
  exact he.symm.le.trans hb

set_option maxHeartbeats 400000 in
theorem late_budget {c n m : Nat} (hn : 0 < n) (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E) (pad : C × D × E)
    (x₀ : H) (a₀ : X) (b₀ : Z) {M : ℝ}
    (hM : (family A B hg hh).budget κ ν (π.trace (c+n)) ≤ M) :
    B.budget (corrected (2^m) c A B κ π) (seedLaw B (extraLaw A ν))
        ((correctedRounds (2^m) c π pad).trace (c+n)) ≤
      (2*M + (8*m+64 : Nat) + 2) / Fintype.card H := by
  have hr := record_budget (N := 2^m) (c := c) (n := n) hn A B hg κ ν hν π pad x₀
  have hi := late_info (c := c) (n := n) (m := m) A B hg hh κ ν hν π pad x₀ a₀ b₀ hM
  exact le_trans hr (div_le_div_of_nonneg_right hi (by positivity : 0 ≤ (Fintype.card H : ℝ)))

end CheckerLate
end
end Reach285
