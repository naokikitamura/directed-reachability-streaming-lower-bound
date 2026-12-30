import Reach285.FiveLayers
import Reach285.BaseBound
import Reach285.ForceEvent

/-! Independent coordinates of the base distribution, with the unused
active marks and free bits retained until separately marginalized. -/
namespace Reach285
noncomputable section
open Reweight Matching Independent

def assemble {G : Nat} (m x : Config G) (b : MatrixIn G) : Coord G → Bool
  | .inl (i,false) => (m i).1
  | .inl (i,true) => (x i).1
  | .inr (.inl (j,false)) => (m j).2
  | .inr (.inl (j,true)) => (x j).2
  | .inr (.inr s) => b s

def splitDraw (G : Nat) : Config G × Config G × MatrixIn G ≃ (Coord G → Bool) where
  toFun r := assemble r.1 r.2.1 r.2.2
  invFun w := ((fun i => (w (.inl (i,false)), w (.inr (.inl (i,false))))),
    (fun i => (w (.inl (i,true)), w (.inr (.inl (i,true))))),
    fun s => w (.inr (.inr s)))
  left_inv r := by rfl
  right_inv w := by
    funext v
    rcases v with ⟨i,b⟩ | ⟨j,c⟩ | s
    · cases b <;> rfl
    · cases c <;> rfl
    · rfl

theorem matrixPrior_law (G : Nat) : IsLaw (matrixPrior G) :=
  ⟨prodMass_nonneg _ (fun _ => fairBit_law.nonneg),
    prodMass_sum _ (fun _ => fairBit_law.mass)⟩

theorem fair_assemble_mass {G : Nat} (m x : Config G) (b : MatrixIn G) :
    fair _ (assemble m x b) = prior G m * (prior G x * matrixPrior G b) := by
  simp only [fair, prior, matrixPrior, prodMass, TwoSite.unif, fairBit,
    Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin]
  rw [show (1/4:ℝ) = (1/2)^2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  ring

theorem fair_split {G : Nat} (f : (Coord G → Bool) → ℝ) :
    (∑ w, fair _ w * f w) =
    ∑ m, prior G m * (∑ x, prior G x *
      (∑ b, matrixPrior G b * f (assemble m x b))) := by
  rw [← Equiv.sum_comp (splitDraw G) (fun w => fair _ w * f w)]
  simp only [Fintype.sum_prod_type]
  change (∑ m, ∑ x, ∑ b, fair _ (assemble m x b) * f (assemble m x b)) = _
  simp only [fair_assemble_mass,
    Finset.mul_sum, mul_assoc]

/-- Inactive coordinates are relabelled separately on the two sides. -/
def shrink {d : Nat} (h : Site (d+1)) (m : Config (d+1)) : Config d :=
  fun i => ((m (h.1.succAbove i)).1, (m (h.2.succAbove i)).2)



def extend {d : Nat} (h : Site (d+1)) (u : TwoSite.Pair) (m : Config d) : Config (d+1) :=
  fun i => (Fin.insertNth (α := fun _ => Bool) h.1 u.1 (fun j => (m j).1) i,
            Fin.insertNth (α := fun _ => Bool) h.2 u.2 (fun j => (m j).2) i)

@[simp] theorem probe_extend {d : Nat} (h : Site (d+1)) (u : TwoSite.Pair) (m : Config d) :
    probe h.1 h.2 (extend h u m) = u := by
  simp [probe,extend]

@[simp] theorem shrink_extend {d : Nat} (h : Site (d+1)) (u : TwoSite.Pair) (m : Config d) :
    shrink h (extend h u m) = m := by
  funext j; simp [shrink,extend,Fin.insertNth_apply_succAbove]

theorem extend_shrink {d : Nat} (h : Site (d+1)) (m : Config (d+1)) :
    extend h (probe h.1 h.2 m) (shrink h m) = m := by
  funext i
  apply Prod.ext
  · by_cases he : i = h.1
    · simp [he,extend,probe]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    simp [extend,shrink,Fin.insertNth_apply_succAbove]
  · by_cases he : i = h.2
    · simp [he,extend,probe]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    simp [extend,shrink,Fin.insertNth_apply_succAbove]

def splitActive {d : Nat} (h : Site (d+1)) : TwoSite.Pair × Config d ≃ Config (d+1) where
  toFun r := extend h r.1 r.2
  invFun m := (probe h.1 h.2 m, shrink h m)
  left_inv r := Prod.ext (probe_extend h r.1 r.2) (shrink_extend h r.1 r.2)
  right_inv := extend_shrink h

theorem extend_mass {d : Nat} (h : Site (d+1)) (u : TwoSite.Pair) (m : Config d) :
    prior (d+1) (extend h u m) = TwoSite.unif u * prior d m := by
  simp [prior, prodMass, TwoSite.unif, pow_succ, mul_comm]

theorem active_split {d : Nat} (h : Site (d+1)) (f : Config (d+1) → ℝ) :
    ∑ m, prior (d+1) m * f m =
      ∑ u, TwoSite.unif u * (∑ m, prior d m * f (extend h u m)) := by
  rw [← Equiv.sum_comp (splitActive h) (fun m => prior (d+1) m * f m)]
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  change (∑ u, ∑ m, prior (d+1) (extend h u m) * f (extend h u m)) = _
  simp only [extend_mass, mul_assoc]

theorem active_ignore {d : Nat} (h : Site (d+1)) (f : Config d → ℝ) :
    ∑ m, prior (d+1) m * f (shrink h m) = ∑ m, prior d m * f m := by
  rw [active_split h]
  simp only [shrink_extend, ← Finset.sum_mul, TwoSite.unif_law.mass, one_mul]

theorem extend_put {d : Nat} (h : Site (d+1)) (k : Site d) (u v : TwoSite.Pair) (m : Config d) :
    extend h u (put k.1 k.2 v m) = put (inactive h k).1 (inactive h k).2 v (extend h u m) := by
  funext i
  apply Prod.ext
  · by_cases hi : i = h.1
    · subst i
      simp [extend,put,inactive, Ne.symm (Fin.succAbove_ne _ _)]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    simp [extend,put,inactive,Fin.insertNth_apply_succAbove]
  · by_cases hi : i = h.2
    · subst i
      simp [extend,put,inactive, Ne.symm (Fin.succAbove_ne _ _)]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    simp [extend,put,inactive,Fin.insertNth_apply_succAbove]

end
end Reach285
