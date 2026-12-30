import Reach285.TraceSegments

/-! Exact macro-step energy estimate for the geometry-only paths.
The three child subpaths may begin/end in different candidate copies. -/
namespace Reach285.RecGraph
noncomputable section
open Geo
open scoped BigOperators
variable {H t : Nat}

def E (b : ℤ) (V : Vec 128) (x y : Point) : ℤ := energy b V x.1 y.1 (y.2-x.2)
def err (V : Vec 128) (x y : Point) : Vec 128 := y.1-x.1-V

theorem E_add (a b : ℤ) (V : Vec 128) (x y z : Point) :
    E a V x y + E b V y z = E (a+b) V x z := by
  unfold E
  rw [energy_add]
  congr 1
  ring

theorem Ordinary.energy (V : Vec 128) {x y : Point} (h : Ordinary x y) :
    E 1 V x y = Geo.sq (err V x y) := by
  obtain ⟨W,hP,hT⟩ := h
  unfold E err
  rw [hP,hT,add_sub_cancel_left,add_sub_cancel_left]
  exact ordinary_energy _ _ _

/-- Both witnesses are retained; there is no equality assumption on their
frames, directions or candidates. -/
structure Bridge (H j : Nat) (x a b y : Point) where
  fL : Frame 128
  fR : Frame 128
  vL : Dir H
  vR : Dir H
  YL : Dir H
  YR : Dir H
  hL : x = point fL (j-1)
  hLC : a = point (child fL j vL YL) 0
  hRC : b = point (child fR j vR YR) 16
  hR : y = point fR (j+2)

def bridgeOf {j : Nat} {x a b y : Point} (hL : Entrance H j x a) (hR : Exit H j b y) :
    Bridge H j x a b y := by
  classical
  exact ⟨hL.choose,hR.choose,hL.choose_spec.choose,hR.choose_spec.choose,
    hL.choose_spec.choose_spec.choose,hR.choose_spec.choose_spec.choose,
    hL.choose_spec.choose_spec.choose_spec.1,hL.choose_spec.choose_spec.choose_spec.2,
    hR.choose_spec.choose_spec.choose_spec.1,hR.choose_spec.choose_spec.choose_spec.2⟩

namespace Bridge
variable {j : Nat} {x a b y : Point} (br : Bridge H j x a b y)

def virtualL : Point := point br.fL j
def virtualR : Point := point br.fR (j+1)

def ends : Geo.Ends 128 H :=
  ⟨br.virtualL.1,br.virtualR.1,br.virtualL.2,br.virtualR.2,br.fL.V,br.fR.V,
    br.YL,br.YR,br.vR⟩

theorem child_points : a = (br.ends.childL,br.ends.timeL) ∧ b = (br.ends.childR,br.ends.timeR) := by
  constructor
  · apply br.hLC.trans
    simp [ends,virtualL,point,Ends.childL,Ends.timeL,child_pos_start,child_clock_start]
  · apply br.hRC.trans
    simp [ends,virtualR,point,Ends.childR,Ends.timeR,Ends.YR,child_pos_end,child_clock_end,add_assoc]

theorem ordinaryL (hj : 1 ≤ j) : Ordinary x br.virtualL := by
  have h := ordinary_point br.fL (j-1)
  rw [Nat.sub_add_cancel hj,← br.hL] at h
  exact h

theorem ordinaryR : Ordinary br.virtualR y := by
  have h := ordinary_point br.fR (j+1)
  rw [← br.hR] at h
  exact h

theorem left_err (hj : 1 ≤ j) (V : Vec 128) :
    err V x br.virtualL = br.fL.V-V := by
  calc
    _ = err V (point br.fL (j-1)) br.virtualL := congrArg (fun u => err V u br.virtualL) br.hL
    _ = _ := by
      simp only [virtualL,err,point]
      have h := pos_next br.fL (j-1)
      rw [Nat.sub_add_cancel hj] at h
      rw [h]
      abel

theorem right_err (V : Vec 128) :
    err V br.virtualR y = br.fR.V-V := by
  calc
    _ = err V br.virtualR (point br.fR (j+2)) := congrArg (fun u => err V br.virtualR u) br.hR
    _ = _ := by
      simp only [virtualR,err,point]
      have h := pos_next br.fR (j+1)
      rw [h]
      abel

/-- The charge for a virtual step is paid by its two adjacent ordinary
steps only. This is (10) plus the two ordinary-step identities. -/
theorem weighted (hh : 0 < H) (hj : 1 ≤ j) (V : Vec 128)
    (hchild : ∀ W : Vec 128, Geo.sq (b.1-a.1-scale 16 W) ≤ 32*E 16 W a b) :
    40*Geo.sq (err V br.virtualL br.virtualR)+
      90*(Geo.sq (err V x br.virtualL)+Geo.sq (err V br.virtualR y)) ≤
      100*(E 1 V x br.virtualL+E 1 V br.virtualL br.virtualR+E 1 V br.virtualR y) := by
  have h : Geo.sq (br.ends.childR-br.ends.childL-scale 16 (scale (R H) V)) ≤
      32*br.ends.childE (scale (R H) V) := by
    change Geo.sq ((br.ends.childR,br.ends.timeR).1-(br.ends.childL,br.ends.timeL).1-
      scale 16 (scale (R H) V)) ≤ 32*E 16 (scale (R H) V) (br.ends.childL,br.ends.timeL) (br.ends.childR,br.ends.timeR)
    rw [← br.child_points.1,← br.child_points.2]
    exact hchild _
  have he := br.ends.virtual_step hh (by decide) V h
  change 40*Geo.sq (err V br.virtualL br.virtualR)-
    4*(Geo.sq (br.fL.V-V)+Geo.sq (br.fR.V-V)) ≤ 100*E 1 V br.virtualL br.virtualR at he
  rw [br.left_err hj V,br.right_err V,(br.ordinaryL hj).energy,br.ordinaryR.energy,
    br.left_err hj V,br.right_err V]
  linarith [Geo.sq_nonneg (br.fL.V-V),Geo.sq_nonneg (br.fR.V-V)]

end Bridge

theorem sum_err (V : Vec 128) (pt : Nat → Point) (n : Nat) :
    (∑ i : Fin n, err V (pt i.val) (pt (i.val+1))) = (pt n).1-(pt 0).1-scale n V := by
  induction n with
  | zero =>
    funext i
    simp [scale]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih]
    funext i
    simp [err,scale]
    ring

theorem sum_E (V : Vec 128) (pt : Nat → Point) (n : Nat) :
    (∑ i : Fin n, E 1 V (pt i.val) (pt (i.val+1))) = E n V (pt 0) (pt n) := by
  induction n with
  | zero => simp [E,energy]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih,E_add]
    norm_cast

theorem ordinary_chain (V : Vec 128) (pt : Nat → Point) (n : Nat)
    (h : ∀ i < n, Ordinary (pt i) (pt (i+1))) :
    Geo.sq ((pt n).1-(pt 0).1-scale n V) ≤ (n:ℤ)*E n V (pt 0) (pt n) ∧
      (E n V (pt 0) (pt n) = 0 → ∀ i < n, err V (pt i) (pt (i+1)) = 0) := by
  let e : Fin n → Vec 128 := fun i => err V (pt i.val) (pt (i.val+1))
  have hsum : ∑ i, Geo.sq (e i) = E n V (pt 0) (pt n) := by
    rw [← sum_E V pt n]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ((h i.val i.isLt).energy V).symm
  have hE := sq_sum_le e
  rw [hsum] at hE
  have he : ∑ i, e i = (pt n).1-(pt 0).1-scale n V := sum_err V pt n
  rw [he] at hE
  exact ⟨hE,fun hz i hi => sq_sum_zero e (hsum.trans hz) ⟨i,hi⟩⟩

end
end Reach285.RecGraph
