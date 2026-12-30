import Reach285.LeafNumerics
import Reach285.RelabelHardness

/-! Compose the proved communication lemmas along the same Plan that
generates the physical graph. The root statement is about Hu; the
official alternating trace still has to be embedded in that class. -/
namespace Reach285.RecGraph
noncomputable section
open Geo OutputGap

theorem group_card0 : Fintype.card (Dir H0) = d H0 := digit_card 128 H0

theorem Ainfo_eq (M : Nat → ℝ) :
    Ainfo M = fun i => (M i / Fintype.card (Dir H0)) / Fintype.card (Fin candidates0) := by
  funext i
  simp only [Ainfo, group_card0, Fintype.card_fin, div_div]

theorem Binfo_eq (k : Nat) (s : Node) (M : Nat → ℝ) :
    Binfo k s M = SelectFamily.checkerBounds (Dir H0) (Fin candidates0)
      (Schedule.cut s.clock) (k^2) M := by
  funext i
  simp only [Binfo,SelectFamily.checkerBounds,Fintype.card_prod,group_card0,Fintype.card_fin,
    Nat.cast_mul,shortWidth,Ainfo]

def mesh (k : Nat) : ℝ := 1/((2^(k^2):Nat):ℝ)

def errorBudget (k : Nat) : Nat → ℝ
  | 0 => leafError k
  | n+1 => 3*errorBudget k n + 4*mesh k

theorem mesh_pos (k : Nat) : 0 < mesh k := by unfold mesh; positivity

theorem leafError_pos (k : Nat) : 0 < leafError k := by unfold leafError; positivity

theorem errorBudget_nonneg (k n : Nat) : 0 ≤ errorBudget k n := by
  induction n with
  | zero => exact (leafError_pos k).le
  | succ n ih =>
    change 0 ≤ 3*errorBudget k n+4*mesh k
    linarith [mesh_pos k]

theorem errorBudget_leaf (k n : Nat) : leafError k ≤ errorBudget k n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change leafError k ≤ 3*errorBudget k n+4*mesh k
    linarith [errorBudget_nonneg k n,mesh_pos k]

theorem Plan.leaf_hu {k : Nat} {s : Node} (hk : 1 ≤ k) (g : GoodNode k s)
    (hs : Schedule.stopped k s.clock) {M : Nat → ℝ} (hm : PrefixOK k s M) :
    Hu (Base.family s.base) s.u s.clock.r M (errorBudget k (4*k-s.q)) := by
  have h := Base.lemma2_Hu_leaf (g.base_ge hk) s.u (s.clock.r-1) M
  have hr : s.clock.r-1+1 = s.clock.r := by have := g.valid.1; omega
  rw [hr] at h
  exact Hu_error_mono _ h ((leaf_error_bound g hk hs hm).trans (errorBudget_leaf _ _))

/-- Hide the dependent raw alphabets behind the tree argument; in the
abstract composition lemma the large concrete digit/candidate types
are never unfolded by typeclass inference. -/
def FamilyHu {G : Type} [Fintype G] {t : Nat} (hg : 0 < Fintype.card G)
    (ht : 0 < t) (T : InputTree) (u r : Nat) (M : Nat → ℝ) (eps : ℝ) : Prop :=
  Hu (inputFamily hg ht T) u r M eps

set_option maxHeartbeats 300000 in
theorem family_fork_Hu {G : Type} [Fintype G] {t : Nat}
    (hg : 0 < Fintype.card G) (ht : 0 < t) (A B : InputTree)
    (u c r m : Nat) (hcr : c < r) (M : Nat → ℝ) (eps : ℝ)
    (ha : FamilyHu hg ht A u c (fun i => M i / Fintype.card G / Fintype.card (Fin t)) eps)
    (hb : FamilyHu hg ht B (u+(8*m+64)) r (SelectFamily.checkerBounds G (Fin t) c m M) eps) :
    FamilyHu hg ht (.fork A B) u r M (2*eps+eps+4*(1/((2^m:Nat):ℝ))) := by
  classical
  let DA := inputFamily hg ht A
  let DB := inputFamily hg ht B
  have hc : 0 < Fintype.card (Fin t) := by simpa only [Fintype.card_fin] using ht
  have ha' := OrFamily.lemma4 DA hc u c (fun i => M i / Fintype.card G) eps ha
  have h := SelectFamily.lemma3_dyadic (G := G) (H := Fin t)
    (OrFamily.family DA hc) DB hg hc u c r m hcr M eps eps ha' hb
  unfold FamilyHu
  rw [inputFamily]
  exact relabel_Hu _ (flatten t) (flatten t) h

theorem fork_Hu (k : Nat) (s : Node) (g : GoodNode k s) (hl : Schedule.live k s.clock)
    (A B : InputTree) (M : Nat → ℝ) (eps : ℝ)
    (ha : FamilyHu (dirCardPos H0_pos) candidates_pos A s.left.u s.left.clock.r (Ainfo M) eps)
    (hb : FamilyHu (dirCardPos H0_pos) candidates_pos B (s.right k).u (s.right k).clock.r (Binfo k s M) eps) :
    FamilyHu (dirCardPos H0_pos) candidates_pos (.fork A B) s.u s.clock.r M
      (3*eps+4*mesh k) := by
  classical
  rw [Ainfo_eq] at ha
  rw [Binfo_eq k s M] at hb
  have hcr := (Schedule.lemma9_shrink hl).2.1
  have h := family_fork_Hu (dirCardPos H0_pos) candidates_pos A B s.u
    (Schedule.cut s.clock) s.clock.r (k^2) hcr M eps ha hb
  have he : 2*eps+eps+4*(1/((2^(k^2):Nat):ℝ)) = 3*eps+4*mesh k := by unfold mesh; ring
  rw [he] at h
  exact h

set_option maxHeartbeats 1500000 in
theorem Plan.hu {k : Nat} {s : Node} (hk : 1 ≤ k) (p : Plan k s)
    {M : Nat → ℝ} (hm : PrefixOK k s M) :
    FamilyHu (dirCardPos H0_pos) candidates_pos p.inputTree s.u s.clock.r M
      (errorBudget k (4*k-s.q)) := by
  induction p generalizing M with
  | @leaf s g hs =>
    exact Plan.leaf_hu hk g hs hm
  | @fork s g hl A B ihA ihB =>
    have ha := ihA (prefix_left g hl hm)
    have hb := ihB (prefix_right hk g hl hm)
    have hq := g.live_depth hl
    have he : 4*k-s.q = (4*k-(s.q+1))+1 := by omega
    rw [he]
    exact fork_Hu k s g hl A.inputTree B.inputTree M
      (errorBudget k (4*k-(s.q+1))) ha hb

theorem root_Hu (k : Nat) (hk : 1 ≤ k) :
    Hu (D H0_pos (rootTree k) candidates_pos) 0 (2^k) (rootInfo k) (errorBudget k (4*k)) := by
  have h := (rootPlan k).hu hk (root_info_ok k)
  delta rootTree
  simpa only [FamilyHu,D,Node.root,Schedule.root,Nat.sub_zero] using h

theorem errorBudget_closed (k n : Nat) :
    errorBudget k n + 2*mesh k = (3:ℝ)^n*(leafError k+2*mesh k) := by
  induction n with
  | zero => simp [errorBudget]
  | succ n ih =>
    change 3*errorBudget k n+4*mesh k+2*mesh k = 3^(n+1)*(leafError k+2*mesh k)
    calc
      _ = 3*(errorBudget k n+2*mesh k) := by ring
      _ = 3*((3:ℝ)^n*(leafError k+2*mesh k)) := congrArg (fun x : ℝ => 3*x) ih
      _ = _ := by rw [pow_succ]; ring

theorem errorBudget_upper (k n : Nat) :
    errorBudget k n ≤ (3:ℝ)^n*(leafError k+2*mesh k) := by
  have he := errorBudget_closed k n
  linarith [mesh_pos k]

end
end Reach285.RecGraph
