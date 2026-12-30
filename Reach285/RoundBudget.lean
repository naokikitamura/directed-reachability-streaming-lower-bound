import Reach285.HardnessProperty

/-! The extra short block costs at most its bit width. Flattening any
number of completed simultaneous rounds into the initial dialogue
preserves rectangularity and gives the last-round base interface. -/
namespace Reach285
noncomputable section
open OutputGap JointInfo

variable {X Z T C : Type} [Fintype X] [Fintype Z] [Fintype C]

theorem rectLaw_fst (μ : X → ℝ) (ν : Z → ℝ) (p : X → Z → T × C) (t : T) :
    (∑ c, rectLaw μ ν p (t,c)) = rectLaw μ ν (fun x z => (p x z).1) t := by
  classical
  unfold rectLaw
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases he : p x z with ⟨t',c'⟩
  by_cases h : t' = t
  · simp [he,h]
  · simp [he,h]

variable {Θ I J R : Type} [Fintype Θ] [Fintype I] [Fintype J] [Fintype R] [Fintype T]

namespace InputFamily
variable (D : InputFamily Θ I J) (κ : LocalKernels R I J X Z)

omit [Fintype R] [Fintype T] in
theorem jointInput_dropLast (ν : R → ℝ) (p : R → X → Z → T × C) (z : Bool) :
    dropLast (D.jointInput κ ν p z) = D.jointInput κ ν (fun r x y => (p r x y).1) z := by
  funext u
  simp only [dropLast,jointInput,← Finset.mul_sum,LocalKernels.run,rectLaw_fst]

theorem budget_pair_le (ν : R → ℝ) (hν : IsLaw ν) (p : R → X → Z → T × C)
    {u : Nat} (hu : Fintype.card C ≤ 2^u) :
    D.budget κ ν p ≤ D.budget κ ν (fun r x z => (p r x z).1) + u := by
  rw [D.budget_eq_joint κ hν,D.budget_eq_joint κ hν,jointCondInfo_chain_last,
    D.jointInput_dropLast]
  let q := D.jointInput κ ν p false
  have hq := D.jointInput_law κ hν p false
  have h := jointCondInfo_le_width (p := condThird q) (fun x => hq.nonneg _) hu
  rw [condThird_mass,hq.mass,one_mul] at h
  exact add_le_add le_rfl h

end InputFamily

namespace Rounds
variable {P A B : Type}

def unpackLast (i : Nat) (t : History P C A B (i+1)) :
    (History P C A B i × C) × A × B :=
  (((t.1,fun j => t.2 j.castSucc),(t.2 (Fin.last i)).1),
      (t.2 (Fin.last i)).2)

def lastEquiv (i : Nat) :
    ((History P C A B i × C) × A × B) ≃ History P C A B (i+1) where
  toFun := packLast i
  invFun := unpackLast i
  left_inv t := by
    rcases t with ⟨⟨⟨p,h⟩,c⟩,a,b⟩
    simp [unpackLast,packLast]
  right_inv t := by
    refine Prod.ext ?_ ?_
    · rfl
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [packLast,unpackLast]
    · simp [packLast,unpackLast]

variable (π : Rounds R X Z P C A B) [Fintype P] [Fintype A] [Fintype B]

theorem before_budget (D : InputFamily Θ I J) (κ : LocalKernels R I J X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (i : Nat) {u : Nat} (hu : Fintype.card C ≤ 2^u) :
    D.budget κ ν (π.before i) ≤ D.budget κ ν (π.trace i) + u :=
  D.budget_pair_le κ ν hν (π.before i) hu

/-- Embed actual finite public dialogues into the rectangular-block class. -/
def ofDialogues (p : R → Dialogue X Z P)
    (short : (i : Nat) → R → History P C A B i → Dialogue X Z C)
    (a : (i : Nat) → R → History P C A B i → C → X → A)
    (b : (i : Nat) → R → History P C A B i → C → Z → B) :
    Rounds R X Z P C A B where
  pre r := (p r).eval
  short i r t := (short i r t).eval
  sendA := a
  sendB := b
  pre_rect r := (p r).rectangular
  short_rect i r t := (short i r t).rectangular

end Rounds

variable {Y : Type} [Fintype Y]

omit [Fintype T] [Fintype Y] in
theorem rectLaw_equiv (e : T ≃ Y) (μ : X → ℝ) (ν : Z → ℝ) (p : X → Z → T) :
    rectLaw μ ν (fun x z => e (p x z)) = fun y => rectLaw μ ν p (e.symm y) := by
  funext y
  simp only [rectLaw]
  congr 1
  funext x
  congr 1
  funext z
  rw [← e.eq_symm_apply]

theorem infoBits_equiv_output (e : T ≃ Y) (μ : I → ℝ) (K : I → T → ℝ) :
    infoBits μ (fun u y => K u (e.symm y)) = infoBits μ K := by
  unfold infoBits
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold klBits
  simp only [mixture]
  rw [Equiv.sum_comp e.symm (fun y => K i y * Real.log (K i y / ∑ x, μ x * K x y))]

theorem tv_equiv_output (e : T ≃ Y) (p q : T → ℝ) :
    tv (fun y => p (e.symm y)) (fun y => q (e.symm y)) = tv p q := by
  unfold tv
  exact congrArg (fun a : ℝ => a / 2) (Equiv.sum_comp e.symm (fun t => |p t - q t|))

namespace InputFamily
variable (D : InputFamily Θ I J) (κ : LocalKernels R I J X Z)

theorem budget_equiv (e : T ≃ Y) (ν : R → ℝ) (p : R → X → Z → T) :
    D.budget κ ν (fun r x z => e (p r x z)) = D.budget κ ν p := by
  unfold budget condInfoBits LocalKernels.run
  simp_rw [rectLaw_equiv,infoBits_equiv_output]

omit [Fintype R] [Fintype T] [Fintype Y] in
theorem obs_equiv (e : T ≃ Y) (ν : R → ℝ) (p : R → X → Z → T) (z : Bool) :
    D.obs κ ν (fun r x z => e (p r x z)) z =
      fun y => D.obs κ ν p z (y.1,e.symm y.2) := by
  unfold obs tagged mixture LocalKernels.run
  simp_rw [rectLaw_equiv]

theorem obs_tv_equiv (e : T ≃ Y) (ν : R → ℝ) (p : R → X → Z → T) :
    tv (D.obs κ ν (fun r x z => e (p r x z)) false)
       (D.obs κ ν (fun r x z => e (p r x z)) true) =
      tv (D.obs κ ν p false) (D.obs κ ν p true) := by
  rw [D.obs_equiv κ,D.obs_equiv κ]
  exact tv_equiv_output (Equiv.prodCongr (Equiv.refl (Θ × R)) e) _ _

end InputFamily

/-- Generic one-final-round property for a raw input family. The
arbitrary rectangular prefix is followed by a simultaneous pair. -/
def Hlast (D : InputFamily Θ I J) (L S eps : ℝ) : Prop :=
  ∀ (R X Z P A B : Type) [Fintype R] [Fintype X] [Fintype Z] [Fintype P]
    [Fintype A] [Fintype B],
    ∀ (ν : R → ℝ) (κ : LocalKernels R I J X Z) (p : R → X → Z → P)
      (a : R → P → X → A) (b : R → P → Z → B),
    IsLaw ν → (∀ r, Rectangular (p r)) →
    let π := fun r x z => (p r x z,a r (p r x z) x,b r (p r x z) z)
    D.budget κ ν p ≤ L → D.budget κ ν π ≤ S →
      tv (D.obs κ ν π false) (D.obs κ ν π true) ≤ eps

/-- Move all completed rounds and the final short dialogue into the
initial dialogue. This is p.17's leaf application, expressed for an
arbitrary raw input family. -/
theorem Hu_of_Hlast {D : InputFamily Θ I J} {u i : Nat} {M : Nat → ℝ} {eps : ℝ}
    (h : Hlast D (M i + u) (M (i+1)) eps) : Hu D u (i+1) M eps := by
  intro R X Z P C A B _ _ _ _ _ _ _ ν κ π hν hu hM
  have he : (fun r x z => Rounds.lastEquiv i (π.last i r x z)) = π.trace (i+1) := by
    funext r x z
    exact (π.prefix_succ i r x z).symm
  have hL := (π.before_budget D κ ν hν i hu).trans
    (add_le_add (hM i (by omega)) le_rfl)
  have hS : D.budget κ ν (π.last i) ≤ M (i+1) := by
    rw [← D.budget_equiv κ (Rounds.lastEquiv i) ν (π.last i),he]
    exact hM _ (by omega)
  have hh := h R X Z (History P C A B i × C) A B ν κ (π.before i)
    (fun r t x => π.sendA i r t.1 t.2 x) (fun r t z => π.sendB i r t.1 t.2 z)
    hν (π.before_rect i) hL hS
  rw [← he,D.obs_tv_equiv κ]
  exact hh

end
end Reach285
