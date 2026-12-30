import Reach285.TraceEnergy

/-! The thirteen ordinary and three virtual steps are accumulated exactly.
This is the final inequality of Lemma 6 and its zero-energy implication. -/
namespace Reach285.RecGraph
noncomputable section
open Geo
open scoped BigOperators

def virtualIdx : Fin 3 → Fin 16 := ![2,6,10]
def ordinaryIdx : Fin 13 → Fin 16 := ![0,1,3,4,5,7,8,9,11,12,13,14,15]

theorem sum_split {M : Type} [AddCommMonoid M] (f : Fin 16 → M) :
    ∑ i, f i = (∑ i, f (virtualIdx i))+(∑ i, f (ordinaryIdx i)) := by
  simp [virtualIdx,ordinaryIdx,Fin.sum_univ_succ]
  abel

def StepError (V : Vec 128) (pt : Nat → Point) (i : Fin 16) : Vec 128 :=
  err V (pt i.val) (pt (i.val+1))

def StepEnergy (V : Vec 128) (pt : Nat → Point) (i : Fin 16) : ℤ :=
  E 1 V (pt i.val) (pt (i.val+1))

def BridgeCharge (V : Vec 128) (pt : Nat → Point) (j : Nat) : Prop :=
  40*Geo.sq (err V (pt j) (pt (j+1)))+
    90*(Geo.sq (err V (pt (j-1)) (pt j))+Geo.sq (err V (pt (j+1)) (pt (j+2)))) ≤
    100*(E 1 V (pt (j-1)) (pt j)+E 1 V (pt j) (pt (j+1))+E 1 V (pt (j+1)) (pt (j+2)))

theorem macro_chain (V : Vec 128) (pt : Nat → Point)
    (h0 : Ordinary (pt 0) (pt 1)) (h4 : Ordinary (pt 4) (pt 5))
    (h8 : Ordinary (pt 8) (pt 9)) (h12 : Ordinary (pt 12) (pt 13))
    (h13 : Ordinary (pt 13) (pt 14)) (h14 : Ordinary (pt 14) (pt 15))
    (h15 : Ordinary (pt 15) (pt 16))
    (hL : BridgeCharge V pt 2) (hB : BridgeCharge V pt 6) (hR : BridgeCharge V pt 10) :
    Geo.sq ((pt 16).1-(pt 0).1-scale 16 V) ≤ 32*E 16 V (pt 0) (pt 16) ∧
      (E 16 V (pt 0) (pt 16) = 0 → ∀ i < 16, err V (pt i) (pt (i+1)) = 0) := by
  let e := StepError V pt
  let en := StepEnergy V pt
  let A : Fin 3 → Vec 128 := fun i => e (virtualIdx i)
  let B : Fin 13 → Vec 128 := fun i => e (ordinaryIdx i)
  have hE : (∑ i, en i) = E 16 V (pt 0) (pt 16) := sum_E V pt 16
  have hsum : (∑ i, e i) = (pt 16).1-(pt 0).1-scale 16 V := sum_err V pt 16
  have hweight : 40*(∑ i, Geo.sq (A i))+90*(∑ i, Geo.sq (B i)) ≤
      100*(∑ i, en i) := by
    dsimp only [A,B,e,en,StepError,StepEnergy]
    simp only [virtualIdx,ordinaryIdx,Fin.sum_univ_succ,Fin.sum_univ_zero,
      Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_fin_one,
      Fin.val_zero,Fin.val_succ,Fin.val_ofNat]
    norm_num
    have h0' := h0.energy V
    have h4' := h4.energy V
    have h8' := h8.energy V
    have h12' := h12.energy V
    have h13' := h13.energy V
    have h14' := h14.energy V
    have h15' := h15.energy V
    unfold BridgeCharge at hL hB hR
    norm_num at hL hB hR
    linarith only [hL,hB,hR,h0',h4',h8',h12',h13',h14',h15',
      Geo.sq_nonneg (err V (pt 0) (pt 1)), Geo.sq_nonneg (err V (pt 4) (pt 5)),
      Geo.sq_nonneg (err V (pt 8) (pt 9)), Geo.sq_nonneg (err V (pt 12) (pt 13)),
      Geo.sq_nonneg (err V (pt 13) (pt 14)), Geo.sq_nonneg (err V (pt 14) (pt 15)),
      Geo.sq_nonneg (err V (pt 15) (pt 16))]
  rw [hE] at hweight
  have h := macro_bound A B _ hweight
  have hs : (∑ i, A i)+(∑ i, B i) = (pt 16).1-(pt 0).1-scale 16 V := (sum_split e).symm.trans hsum
  rw [hs] at h
  refine ⟨h.1,fun hz i hi => ?_⟩
  have hzA := (h.2 hz).1
  have hzB := (h.2 hz).2
  have hzero : (∑ i, Geo.sq (e i)) = 0 := by
    rw [sum_split]
    change (∑ i, Geo.sq (A i))+(∑ i, Geo.sq (B i)) = 0
    simp [hzA,hzB,Geo.sq]
  exact sq_sum_zero e hzero ⟨i,hi⟩

variable {H t : Nat} {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}

def Trace.bridgeL (tr : Trace hh S (.fork A B)) :=
  bridgeOf tr.entranceL tr.exitL
def Trace.bridgeB (tr : Trace hh S (.fork A B)) :=
  bridgeOf tr.entranceB tr.exitB
def Trace.bridgeR (tr : Trace hh S (.fork A B)) :=
  bridgeOf tr.entranceR tr.exitR

def Trace.macroPoints (tr : Trace hh S (.fork A B)) : Nat → Point
  | 0 => tr.Pt 0
  | 1 => tr.Pt 1
  | 2 => tr.bridgeL.virtualL
  | 3 => tr.bridgeL.virtualR
  | 4 => tr.Pt (length A+3)
  | 5 => tr.Pt (length A+4)
  | 6 => tr.bridgeB.virtualL
  | 7 => tr.bridgeB.virtualR
  | 8 => tr.Pt (length A+length B+6)
  | 9 => tr.Pt (length A+length B+7)
  | 10 => tr.bridgeR.virtualL
  | 11 => tr.bridgeR.virtualR
  | 12 => tr.Pt (2*length A+length B+9)
  | 13 => tr.Pt (2*length A+length B+10)
  | 14 => tr.Pt (2*length A+length B+11)
  | 15 => tr.Pt (2*length A+length B+12)
  | _ => tr.Pt (length (.fork A B))

def Trace.virtualPoints : {s : Shape} → Trace hh S s → Nat → Point
  | .leaf _,tr => tr.Pt
  | .fork _ _,tr => tr.macroPoints

theorem Trace.virtual_start {s : Shape} (tr : Trace hh S s) : tr.virtualPoints 0 = tr.Pt 0 := by
  cases s <;> rfl

theorem Trace.virtual_finish {s : Shape} (tr : Trace hh S s) :
    tr.virtualPoints 16 = tr.Pt (length s) := by cases s <;> rfl

/-- Lemma 6, with the actual recovered virtual points. The geometry-only
Step supergraph includes every physical quotient arc. No common-copy
hypothesis at the two ends of any subinterval is required. -/
theorem lemma6 {s : Shape} (tr : Trace hh S s) (V : Vec 128) :
    Geo.sq ((tr.Pt (length s)).1-(tr.Pt 0).1-scale 16 V) ≤ 32*E 16 V (tr.Pt 0) (tr.Pt (length s)) ∧
      (E 16 V (tr.Pt 0) (tr.Pt (length s)) = 0 →
        ∀ i < 16, err V (tr.virtualPoints i) (tr.virtualPoints (i+1)) = 0) := by
  induction s generalizing V with
  | leaf n =>
    have h := ordinary_chain V tr.Pt 16 (fun i hi => ordinary_leaf (tr.steps i hi))
    have hn := Geo.sq_nonneg ((tr.Pt 16).1-(tr.Pt 0).1-scale 16 V)
    norm_num at h
    refine ⟨?_,h.2⟩
    change Geo.sq ((tr.Pt 16).1-(tr.Pt 0).1-scale 16 V) ≤ 32*E 16 V (tr.Pt 0) (tr.Pt 16)
    linarith [h.1]
  | fork A B ia ib =>
    have h0 := tr.ordinary 0 (by simp [OrdinaryLayer])
    have h4 := tr.ordinary (length A+3) (by simp [OrdinaryLayer])
    have h8 := tr.ordinary (length A+length B+6) (by simp [OrdinaryLayer])
    have h12 := tr.ordinary (2*length A+length B+9) (by simp [OrdinaryLayer])
    have h13 := tr.ordinary (2*length A+length B+10) (by simp [OrdinaryLayer])
    have h14 := tr.ordinary (2*length A+length B+11) (by simp [OrdinaryLayer])
    have h15 := tr.ordinary (2*length A+length B+12) (by simp [OrdinaryLayer])
    have hl := tr.bridgeL.weighted hh (by decide) V (fun W => by
      have h := (ia tr.left W).1
      simpa [Trace.Pt,Trace.left,projL,Nat.add_comm 2] using h)
    have hb := tr.bridgeB.weighted hh (by decide) V (fun W => by
      have h := (ib tr.middle W).1
      simpa [Trace.Pt,Trace.middle,projB,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h)
    have hr := tr.bridgeR.weighted hh (by decide) V (fun W => by
      have h := (ia tr.right W).1
      have he : length A+length B+8+length A = 2*length A+length B+8 := by omega
      simpa [Trace.Pt,Trace.right,projR,he] using h)
    have hL : BridgeCharge V tr.macroPoints 2 := hl
    have hB : BridgeCharge V tr.macroPoints 6 := hb
    have hR : BridgeCharge V tr.macroPoints 10 := hr
    have h15' : Ordinary (tr.macroPoints 15) (tr.macroPoints 16) := by
      change Ordinary (tr.Pt (2*length A+length B+12)) (tr.Pt (length (.fork A B)))
      have he : length (.fork A B) = 2*length A+length B+12+1 := by simp [length]; omega
      rwa [he]
    exact macro_chain V tr.macroPoints h0 h4 h8 h12 h13 h14 h15' hL hB hR

end
end Reach285.RecGraph
