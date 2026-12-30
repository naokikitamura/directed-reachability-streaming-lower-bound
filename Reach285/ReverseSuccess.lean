import Reach285.MixedPaths

/-! The difficult direction of Lemma 7, in a mixed-copy context.
Every connection witness is chosen from the actual raw arc union. -/
namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA
variable {H t : Nat} {hh : 0 < H} {S : Fibres 128 H t}

set_option maxHeartbeats 4000000

theorem lemma7_mixed (s : Shape) (C : Set (Copy H t s))
    (hC : Coherent C) (hGood : GoodCopies C) (c : Copy H t s) (hc : c ∈ C)
    (tr : MixedTrace hh S C) (hstart : tr.geom.run 0 = startKey s c.f)
    (hz : E 16 c.f.V (tr.geom.Pt 0) (tr.geom.Pt (length s)) = 0) :
    Success s c.a c.b := by
  induction s with
  | leaf n => exact lemma7_leaf_reverse hC c hc tr hstart hz
  | fork A B ia ib =>
    obtain ⟨cL,hcL,gL,kL,hL1,hL2⟩ := tr.enterL
    obtain ⟨cL',hcL',gL',kL',hL3,hL4⟩ := tr.exitL
    obtain ⟨cB,hcB,gB,kB,hB1,hB2⟩ := tr.enterB
    obtain ⟨cB',hcB',gB',kB',hB3,hB4⟩ := tr.exitB
    obtain ⟨cR,hcR,gR,kR,hR1,hR2⟩ := tr.enterR
    obtain ⟨cR',hcR',gR',kR',hR3,hR4⟩ := tr.exitR
    let brL : Bridge H 2 (tr.geom.Pt 1) (tr.geom.Pt 2)
        (tr.geom.Pt (length A+2)) (tr.geom.Pt (length A+3)) :=
      ⟨cL.f,cL'.f,zeroDigit hh,zeroDigit hh,S.pick (zeroDigit hh) kL,S.pick (zeroDigit hh) kL',
        congrArg Prod.snd hL1,
        by simpa [Trace.Pt,liftL,startKey,atPlace,time_start,Copy.childA,descendA,point] using congrArg Prod.snd hL2,
        by simpa [Trace.Pt,liftL,finishKey,atPlace,time_finish,Copy.childA,descendA,point] using congrArg Prod.snd hL3,
        congrArg Prod.snd hL4⟩
    let brB : Bridge H 6 (tr.geom.Pt (length A+4)) (tr.geom.Pt (length A+5))
        (tr.geom.Pt (length A+length B+5)) (tr.geom.Pt (length A+length B+6)) :=
      ⟨cB.f,cB'.f,gB,gB',S.pick gB kB,S.pick gB' kB',
        congrArg Prod.snd hB1,
        by simpa [Trace.Pt,liftB,startKey,atPlace,time_start,Copy.childB,descendB,point] using congrArg Prod.snd hB2,
        by simpa [Trace.Pt,liftB,finishKey,atPlace,time_finish,Copy.childB,descendB,point] using congrArg Prod.snd hB3,
        congrArg Prod.snd hB4⟩
    let brR : Bridge H 10 (tr.geom.Pt (length A+length B+7)) (tr.geom.Pt (length A+length B+8))
        (tr.geom.Pt (2*length A+length B+8)) (tr.geom.Pt (2*length A+length B+9)) :=
      ⟨cR.f,cR'.f,zeroDigit hh,zeroDigit hh,S.pick (zeroDigit hh) kR,S.pick (zeroDigit hh) kR',
        congrArg Prod.snd hR1,
        by simpa [Trace.Pt,liftR,startKey,atPlace,time_start,Copy.childA,descendA,point] using congrArg Prod.snd hR2,
        by simpa [Trace.Pt,liftR,finishKey,atPlace,time_finish,Copy.childA,descendA,point] using congrArg Prod.snd hR3,
        congrArg Prod.snd hR4⟩
    have hzero := (lemma6_any_bridges tr.geom brL brB brR c.f.V).2 hz
    have hpos := zero_positions c.f.V (tr.geom.pointsWith brL brB brR) 16 hzero
    have hp0 : (tr.geom.Pt 0).1 = c.f.P := by
      simp [Trace.Pt,hstart,startKey,atPlace,time_start,pos]
      funext i; simp [scale]
    have hp (i : Nat) (hi : i ≤ 16) : (tr.geom.pointsWith brL brB brR i).1 = pos c.f i := by
      rw [hpos i hi]; change (tr.geom.Pt 0).1 + scale i c.f.V = pos c.f i
      rw [hp0,pos]
    have hdL := brL.zero_parent_initial (by decide) c.f (hzero 1 (by decide))
      (hzero 3 (by decide)) (hp 2 (by decide)) (hp 3 (by decide))
    have hdB := brB.zero_parent_initial (by decide) c.f (hzero 5 (by decide))
      (hzero 7 (by decide)) (hp 6 (by decide)) (hp 7 (by decide))
    have hdR := brR.zero_parent_initial (by decide) c.f (hzero 9 (by decide))
      (hzero 11 (by decide)) (hp 10 (by decide)) (hp 11 (by decide))
    have hcl := hC cL c hcL hc hdL.1 hdL.2.1
    have hcl' := hC cL' c hcL' hc hdL.2.2.1 hdL.2.2.2
    have hcb := hC cB c hcB hc hdB.1 hdB.2.1
    have hcb' := hC cB' c hcB' hc hdB.2.2.1 hdB.2.2.2
    have hcr := hC cR c hcR hc hdR.1 hdR.2.1
    have hcr' := hC cR' c hcR' hc hdR.2.2.1 hdR.2.2.2
    -- Fix the left/right selection groups along the actual subpaths.
    have hgL : tr.geom.run 2 = liftL gL (projL (tr.geom.run 2)) := by rw [hL2]; rfl
    have hgR : tr.geom.run (length A+length B+8) =
        liftR gR (projR (tr.geom.run (length A+length B+8))) := by rw [hR2]; rfl
    have hgl := tr.left_group gL hgL (length A) le_rfl
    rw [Nat.add_comm 2, hL3] at hgl
    have hgl' := liftL_group hgl
    have hgr := tr.right_group gR hgR (length A) le_rfl
    have hri : length A+length B+8+length A = 2*length A+length B+8 := by omega
    rw [hri,hR3] at hgr
    have hgr' := liftR_group hgr
    have hkeepL := (tr.rawSteps (length A+3) (by simp [length]; omega)).classify.keepL gL' gB
      (by rw [hL4]; rfl) (by rw [hB1]; rfl)
    have hkeepR := (tr.rawSteps (length A+length B+6) (by simp [length]; omega)).classify.keepR gB' gR
      (by rw [hB4]; rfl) (by rw [hR1]; rfl)
    -- Both A directions match (zero). Recover and inspect A before B.
    have heL := brL.matching_zero hh (congrArg Copy.f (hcl.trans hcl'.symm)) rfl
      (S.constant _ kL' kL) (fun W => by
        have h := (lemma6 tr.geom.left W).1
        simpa [Trace.Pt,Trace.left,projL,Nat.add_comm 2] using h)
    have heR := brR.matching_zero hh (congrArg Copy.f (hcr.trans hcr'.symm)) rfl
      (S.constant _ kR' kR) (fun W => by
        have h := (lemma6 tr.geom.right W).1
        simpa [Trace.Pt,Trace.right,projR,hri] using h)
    let ltr := tr.leftOf gL hgL
    let rtr := tr.rightOf gR hgR
    have hLstart : ltr.geom.run 0 = startKey A (cL.childA hh S 2 gL kL).f := by
      change projL (tr.geom.run 2) = _
      rw [hL2]; rfl
    have hRstart : rtr.geom.run 0 = startKey A (cR.childA hh S 10 gR kR).f := by
      change projR (tr.geom.run (length A+length B+8)) = _
      rw [hR2]; rfl
    have hLzero : E 16 (cL.childA hh S 2 gL kL).f.V (ltr.geom.Pt 0)
        (ltr.geom.Pt (length A)) = 0 := by
      simpa [ltr,MixedTrace.leftOf,Trace.Pt,Trace.left,projL,Nat.add_comm 2,Copy.childA,
        descendA,child,brL] using heL.1
    have hRzero : E 16 (cR.childA hh S 10 gR kR).f.V (rtr.geom.Pt 0)
        (rtr.geom.Pt (length A)) = 0 := by
      simpa [rtr,MixedTrace.rightOf,Trace.Pt,Trace.right,projR,hri,Copy.childA,
        descendA,child,brR] using heR.1
    have hLsuccess := ia (copiesA hh S 2 gL C) (coherentA hh S 2 gL hC)
      (goodCopiesA hh S 2 gL hGood) (cL.childA hh S 2 gL kL) ⟨cL,hcL,kL,rfl⟩
      ltr hLstart hLzero
    have hRsuccess := ia (copiesA hh S 10 gR C) (coherentA hh S 10 gR hC)
      (goodCopiesA hh S 10 gR hGood) (cR.childA hh S 10 gR kR) ⟨cR,hcR,kR,rfl⟩
      rtr hRstart hRzero
    have hLsucc : Success A (c.a.1 (gL,kL)) (c.b.1 (gL,kL)) := by
      change Success A (cL.a.1 (gL,kL)) (cL.b.1 (gL,kL)) at hLsuccess
      rwa [hcl] at hLsuccess
    have hRsucc : Success A (c.a.1 (gR,kR)) (c.b.1 (gR,kR)) := by
      change Success A (cR.a.1 (gR,kR)) (cR.b.1 (gR,kR)) at hRsuccess
      rwa [hcr] at hRsuccess
    obtain ⟨g0,hg0⟩ := (hGood c hc).2.2
    have hgg := ((hg0 gL).mp ⟨kL,hLsucc⟩).trans (((hg0 gR).mp ⟨kR,hRsucc⟩).symm)
    have hdir : gB = gB' := hkeepL.symm.trans (hgl'.trans (hgg.trans hkeepR.symm))
    have hfibre : ip (vec gB') (vec (S.pick gB' kB')) = ip (vec gB') (vec (S.pick gB kB)) := by
      rw [hdir]
      exact S.constant _ _ _
    have heB := brB.matching_zero hh (congrArg Copy.f (hcb.trans hcb'.symm)) hdir
      hfibre (fun W => by
        have h := (lemma6 tr.geom.middle W).1
        simpa [Trace.Pt,Trace.middle,projB,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h)
    let btr := tr.middleOf
    have hBstart : btr.geom.run 0 = startKey B (cB.childB S gB kB).f := by
      change projB (tr.geom.run (length A+5)) = _
      rw [hB2]; rfl
    have hBzero : E 16 (cB.childB S gB kB).f.V (btr.geom.Pt 0)
        (btr.geom.Pt (length B)) = 0 := by
      simpa [btr,MixedTrace.middleOf,Trace.Pt,Trace.middle,projB,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,
        Copy.childB,descendB,child,brB] using heB.1
    have hBsuccess := ib (copiesB S C) (coherentB hh S hC) (goodCopiesB S hGood)
      (cB.childB S gB kB) ⟨cB,hcB,gB,kB,rfl⟩ btr hBstart hBzero
    have hBsucc : Success B (c.a.2 (gB,kB)) (c.b.2 (gB,kB)) := by
      change Success B (cB.a.2 (gB,kB)) (cB.b.2 (gB,kB)) at hBsuccess
      rwa [hcb] at hBsuccess
    have hgb : gB = gL := hkeepL.symm.trans hgl'
    rw [hgb] at hBsucc
    exact ⟨gL,kL,kB,hLsucc,hBsucc⟩

end
end Reach285.RecGraph
