import Reach285.CheckerError
import Reach285.CheckerLateBudget

/-! Complete selector/checker composition for the dyadic parameters
used by the recurrence of v7. The correction uses a downward grid in
place of logarithmic rounding, with the same width and smaller loss. -/
namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap
open SelectFamily CheckerEmbedding CheckerBudget CheckerLate CheckerError

namespace SelectFamily
set_option synthInstance.maxSize 4096
variable {G H S L I J U V : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]

def checkerBounds (G H : Type) [Fintype G] [Fintype H] (c m : Nat) (M : Nat → ℝ) (i : Nat) : ℝ :=
  if i ≤ c then M i / Fintype.card (G × H)
  else (2*M i + (8*m+64 : Nat) + 2) / Fintype.card H

set_option maxHeartbeats 1000000 in
/-- Lemma 3 with N=2^m: a single corrected child protocol witnesses
all prefix budgets simultaneously. The hypotheses are exactly the
child hardness properties and no graph-specific hypothesis. -/
theorem lemma3_dyadic (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (u c r m : Nat) (hcr : c < r) (M : Nat → ℝ) (epsA epsB : ℝ)
    (hA : Hu A u c (fun i => M i / Fintype.card G) epsA)
    (hB : Hu B (u+(8*m+64)) r (checkerBounds G H c m M) epsB) :
    Hu (family A B hg hh) u r M (2*epsA + epsB + 4*(1/((2^m : Nat):ℝ))) := by
  intro R X Z P C D E _ _ _ _ _ _ _ ν κ π hν hu hM
  classical
  let r₀ := Classical.choice hν.type_nonempty
  let s₀ := Classical.choice A.latent_law.type_nonempty
  let l₀ := Classical.choice B.latent_law.type_nonempty
  let i₀ := Classical.choice (A.left_law false s₀).type_nonempty
  let j₀ := Classical.choice (A.right_law false s₀).type_nonempty
  let u₀ := Classical.choice (B.left_law false l₀).type_nonempty
  let v₀ := Classical.choice (B.right_law false l₀).type_nonempty
  let a₀ := Classical.choice (κ.f_law r₀ (fun _ => i₀,fun _ => u₀)).type_nonempty
  let b₀ := Classical.choice (κ.g_law r₀ (fun _ => j₀,fun _ => v₀)).type_nonempty
  let x₀ := Classical.choice (Fintype.card_pos_iff.mp hh)
  let t₀ := π.trace 0 r₀ a₀ b₀
  let c₀ := π.short 0 r₀ t₀ a₀ b₀
  let pad := (c₀,π.sendA 0 r₀ t₀ c₀ a₀,π.sendB 0 r₀ t₀ c₀ b₀)
  let K := corrected (2^m) c A B κ π
  let Q := correctedRounds (G := G) (H := H) (S := S) (L := L) (2^m) c π pad
  let ω : CheckSeed G H S L R → ℝ := seedLaw B (extraLaw A ν)
  have hω : IsLaw ω := seedLaw_law B (extraLaw_law (G := G) A hν hg) (by simp [Fintype.card_prod,hg,hh])
  have hQ : ∀ i ≤ r, B.budget K ω (Q.trace i) ≤ checkerBounds G H c m M i := by
    intro i hir
    by_cases hic : i ≤ c
    · rw [checkerBounds,if_pos hic]
      exact (CheckerBudget.early_budget (N := 2^m) hic A B hg hh κ ν hν π pad).trans
        (div_le_div_of_nonneg_right (hM i hir) (by positivity))
    · rw [checkerBounds,if_neg hic]
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (by omega : c ≤ i)
      exact CheckerLate.late_budget (m := m) (by omega : 0 < n) A B hg hh κ ν hν π pad x₀ a₀ b₀ (hM _ hir)
  have heps := hB _ _ _ _ _ _ _ ω K Q hω (ChangeProtocol.width (m := m) hu) hQ
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hcr.le
  exact CheckerError.conclusion (N := 2^m) (by positivity) (by omega : 0 < n) A B hg hh κ ν hν π pad x₀ epsA epsB
    (CheckerError.mean_gap A B hg hh κ ν hν π u c M epsA hA hu (fun i hi => hM i (by omega))) heps

/-- The stated error constant of v7 follows for any eta at least the
dyadic rounding mesh 2^(-m); the width is 8m+64. -/
theorem lemma3_mesh (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (u c r m : Nat) (hcr : c < r) (M : Nat → ℝ) (epsA epsB eta : ℝ)
    (heta : 1/((2^m : Nat):ℝ) ≤ eta)
    (hA : Hu A u c (fun i => M i / Fintype.card G) epsA)
    (hB : Hu B (u+(8*m+64)) r (checkerBounds G H c m M) epsB) :
    Hu (family A B hg hh) u r M (2*epsA + epsB + 6*eta) := by
  intro R X Z P C D E _ _ _ _ _ _ _ ν κ π hν hu hM
  have he := lemma3_dyadic A B hg hh u c r m hcr M epsA epsB hA hB R X Z P C D E ν κ π hν hu hM
  have hpos : 0 ≤ 1/((2^m : Nat):ℝ) := by positivity
  linarith only [he,heta,hpos]

/-- The logarithm is base two, as in v7. Nat.ceil agrees with the
ordinary ceiling on the positive range of eta in the statement. -/
def correctionExponent (eta : ℝ) : Nat := ⌈Real.logb 2 (1/eta)⌉₊

theorem mesh_le (eta : ℝ) (heta : 0 < eta) :
    1/((2^correctionExponent eta : Nat):ℝ) ≤ eta := by
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply (one_div_le (by positivity : 0 < (2:ℝ)^correctionExponent eta) heta).mpr
  rw [← Real.rpow_natCast]
  exact (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity : 0 < 1/eta)).mp
    (Nat.le_ceil _)

/-- v7 Lemma 3, with the stipulated bit width and error for arbitrary
positive eta < 1/4. The construction in fact works without the upper
bound on eta or the lower bound on c. -/
theorem lemma3 (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (u c r : Nat) (hcr : c < r) (M : Nat → ℝ) (epsA epsB eta : ℝ)
    (heta : 0 < eta)
    (hA : Hu A u c (fun i => M i / Fintype.card G) epsA)
    (hB : Hu B (u+(8*correctionExponent eta+64)) r (checkerBounds G H c (correctionExponent eta) M) epsB) :
    Hu (family A B hg hh) u r M (2*epsA + epsB + 6*eta) :=
  lemma3_mesh A B hg hh u c r (correctionExponent eta) hcr M epsA epsB eta (mesh_le eta heta) hA hB

end SelectFamily
end
end Reach285
