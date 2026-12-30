import Reach285.LogicalSupport

/-! Ingredients of the converse in Lemma 7. In particular the zero
case of Lemma 6 holds for ANY choice of the entrance/exit witnesses,
so that later one may use the actual raw-input arc generators. -/
namespace Reach285.RecGraph
noncomputable section
open Geo
variable {H t : Nat} {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}

def Trace.pointsWith (tr : Trace hh S (.fork A B))
    (a : Bridge H 2 (tr.Pt 1) (tr.Pt 2) (tr.Pt (length A+2)) (tr.Pt (length A+3)))
    (b : Bridge H 6 (tr.Pt (length A+4)) (tr.Pt (length A+5))
      (tr.Pt (length A+length B+5)) (tr.Pt (length A+length B+6)))
    (c : Bridge H 10 (tr.Pt (length A+length B+7)) (tr.Pt (length A+length B+8))
      (tr.Pt (2*length A+length B+8)) (tr.Pt (2*length A+length B+9))) : Nat → Point
  | 0 => tr.Pt 0
  | 1 => tr.Pt 1
  | 2 => a.virtualL
  | 3 => a.virtualR
  | 4 => tr.Pt (length A+3)
  | 5 => tr.Pt (length A+4)
  | 6 => b.virtualL
  | 7 => b.virtualR
  | 8 => tr.Pt (length A+length B+6)
  | 9 => tr.Pt (length A+length B+7)
  | 10 => c.virtualL
  | 11 => c.virtualR
  | 12 => tr.Pt (2*length A+length B+9)
  | 13 => tr.Pt (2*length A+length B+10)
  | 14 => tr.Pt (2*length A+length B+11)
  | 15 => tr.Pt (2*length A+length B+12)
  | _ => tr.Pt (length (.fork A B))

theorem lemma6_any_bridges (tr : Trace hh S (.fork A B))
    (a : Bridge H 2 (tr.Pt 1) (tr.Pt 2) (tr.Pt (length A+2)) (tr.Pt (length A+3)))
    (b : Bridge H 6 (tr.Pt (length A+4)) (tr.Pt (length A+5))
      (tr.Pt (length A+length B+5)) (tr.Pt (length A+length B+6)))
    (c : Bridge H 10 (tr.Pt (length A+length B+7)) (tr.Pt (length A+length B+8))
      (tr.Pt (2*length A+length B+8)) (tr.Pt (2*length A+length B+9)))
    (V : Vec 128) :
    Geo.sq ((tr.Pt (length (.fork A B))).1-(tr.Pt 0).1-scale 16 V) ≤
      32*E 16 V (tr.Pt 0) (tr.Pt (length (.fork A B))) ∧
    (E 16 V (tr.Pt 0) (tr.Pt (length (.fork A B))) = 0 →
      ∀ i < 16, err V (tr.pointsWith a b c i) (tr.pointsWith a b c (i+1)) = 0) := by
  have h0 := tr.ordinary 0 (by simp [OrdinaryLayer])
  have h4 := tr.ordinary (length A+3) (by simp [OrdinaryLayer])
  have h8 := tr.ordinary (length A+length B+6) (by simp [OrdinaryLayer])
  have h12 := tr.ordinary (2*length A+length B+9) (by simp [OrdinaryLayer])
  have h13 := tr.ordinary (2*length A+length B+10) (by simp [OrdinaryLayer])
  have h14 := tr.ordinary (2*length A+length B+11) (by simp [OrdinaryLayer])
  have h15 := tr.ordinary (2*length A+length B+12) (by simp [OrdinaryLayer])
  have hl := a.weighted hh (by decide) V (fun W => by
    have h := (lemma6 tr.left W).1
    simpa [Trace.Pt,Trace.left,projL,Nat.add_comm 2] using h)
  have hb := b.weighted hh (by decide) V (fun W => by
    have h := (lemma6 tr.middle W).1
    simpa [Trace.Pt,Trace.middle,projB,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h)
  have hr := c.weighted hh (by decide) V (fun W => by
    have h := (lemma6 tr.right W).1
    have he : length A+length B+8+length A = 2*length A+length B+8 := by omega
    simpa [Trace.Pt,Trace.right,projR,he] using h)
  have hL : BridgeCharge V (tr.pointsWith a b c) 2 := hl
  have hB : BridgeCharge V (tr.pointsWith a b c) 6 := hb
  have hR : BridgeCharge V (tr.pointsWith a b c) 10 := hr
  have h15' : Ordinary (tr.pointsWith a b c 15) (tr.pointsWith a b c 16) := by
    change Ordinary (tr.Pt (2*length A+length B+12)) (tr.Pt (length (.fork A B)))
    have he : length (.fork A B) = 2*length A+length B+12+1 := by simp [length]; omega
    rwa [he]
  exact macro_chain V (tr.pointsWith a b c) h0 h4 h8 h12 h13 h14 h15' hL hB hR

theorem zero_positions (V : Vec 128) (pt : Nat → Point) (n : Nat)
    (h : ∀ i < n, err V (pt i) (pt (i+1)) = 0) :
    ∀ i ≤ n, (pt i).1 = (pt 0).1+scale i V := by
  intro i hi
  induction i with
  | zero => funext i; simp [scale]
  | succ i ih =>
    have he := h i (by omega)
    unfold err at he
    have e : (pt (i+1)).1 = (pt i).1+V := by
      have he' := sub_eq_zero.mp he
      simpa [add_comm] using (eq_add_of_sub_eq he')
    rw [e,ih (by omega)]
    funext j
    simp [scale]
    ring

theorem Bridge.zero_velocity {j : Nat} {x a b y : Point} (br : Bridge H j x a b y)
    (hj : 1 ≤ j) (V : Vec 128)
    (hL : err V x br.virtualL = 0) (hR : err V br.virtualR y = 0) :
    br.fL.V = V ∧ br.fR.V = V := by
  rw [br.left_err hj V] at hL
  rw [br.right_err V] at hR
  exact ⟨sub_eq_zero.mp hL,sub_eq_zero.mp hR⟩

/-- The normal positions and velocities force the initial positions of
both parent witnesses. The ancestor-copy uniqueness theorem can now
fix their clocks and raw input addresses as well. -/
theorem Bridge.zero_parent_initial {j : Nat} {x a b y : Point} (br : Bridge H j x a b y)
    (hj : 1 ≤ j) (f : Frame 128)
    (hL : err f.V x br.virtualL = 0) (hR : err f.V br.virtualR y = 0)
    (hPL : br.virtualL.1 = pos f j) (hPR : br.virtualR.1 = pos f (j+1)) :
    br.fL.P = f.P ∧ br.fL.V = f.V ∧ br.fR.P = f.P ∧ br.fR.V = f.V := by
  have h := br.zero_velocity hj f.V hL hR
  exact ⟨pos_cancel h.1 hPL,h.1,pos_cancel h.2 hPR,h.2⟩

/-- When the parent-copy recovery and the direction-group recovery are
done, (9) and the child's (8) imply zero energy and equal candidate
digits. This is the remaining numerical argument of Lemma 7. -/
theorem Bridge.matching_zero {j : Nat} {x a b y : Point} (br : Bridge H j x a b y)
    (hh : 0 < H) (hf : br.fL = br.fR) (hv : br.vL = br.vR)
    (hFibre : ip (vec br.vR) (vec br.YR) = ip (vec br.vR) (vec br.YL))
    (hchild : ∀ W : Vec 128, Geo.sq (b.1-a.1-scale 16 W) ≤ 32*E 16 W a b) :
    E 16 (scale (R H) br.fL.V+vec br.vL) a b = 0 ∧ br.YL = br.YR := by
  have hp : br.ends.err br.fL.V = 0 := by
    change pos br.fR (j+1)-pos br.fL j-br.fL.V = 0
    rw [← hf,pos_next]; abel
  have hpa : br.ends.parentE br.fL.V = 0 := by
    change E 1 br.fL.V (point br.fL j) (point br.fR (j+1)) = 0
    rw [← hf,(ordinary_point br.fL j).energy]
    have he : err br.fL.V (point br.fL j) (point br.fL (j+1)) = 0 := by
      simp only [err,point,pos_next]; abel
    simp [he,Geo.sq]
  have hch : Geo.sq (br.ends.childR-br.ends.childL-scale 16 (scale (R H) br.fL.V+vec br.ends.vR)) ≤
      32*br.ends.childE (scale (R H) br.fL.V+vec br.ends.vR) := by
    change Geo.sq ((br.ends.childR,br.ends.timeR).1-(br.ends.childL,br.ends.timeL).1-
      scale 16 (scale (R H) br.fL.V+vec br.ends.vR)) ≤
      32*E 16 (scale (R H) br.fL.V+vec br.ends.vR) (br.ends.childL,br.ends.timeL) (br.ends.childR,br.ends.timeR)
    rw [← br.child_points.1,← br.child_points.2]
    exact hchild _
  have he := br.ends.same_candidate hh br.fL.V hp rfl (congrArg Frame.V hf.symm) hpa hFibre hch
  refine ⟨?_,he.2.symm⟩
  have h := he.1
  change E 16 (scale (R H) br.fL.V+vec br.vR) (br.ends.childL,br.ends.timeL) (br.ends.childR,br.ends.timeR) = 0 at h
  rw [← br.child_points.1,← br.child_points.2,← hv] at h
  exact h

end
end Reach285.RecGraph
