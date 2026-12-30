import Reach285.GraphTrace

/-! Classify the actual physical steps of a trace and recover the three
child subtraces, including separate witnesses for the two connections.
Only geometry is used in this module. -/
namespace Reach285.RecGraph
noncomputable section
open Geo
variable {H t : Nat}

abbrev Point := Vec 128 × ℤ

def point (f : Frame 128) (j : Nat) : Point := (pos f j,Geo.clock f j)
def Ordinary (x y : Point) : Prop := ∃ V : Vec 128, y.1 = x.1+V ∧ y.2 = x.2+Geo.sq V
def Entrance (H j : Nat) (x y : Point) : Prop :=
  ∃ (f : Frame 128) (v Y : Dir H), x = point f (j-1) ∧ y = point (child f j v Y) 0
def Exit (H j : Nat) (x y : Point) : Prop :=
  ∃ (f : Frame 128) (v Y : Dir H), x = point (child f j v Y) 16 ∧ y = point f (j+2)

theorem ordinary_point (f : Frame 128) (j : Nat) : Ordinary (point f j) (point f (j+1)) :=
  ⟨f.V,pos_next f j,clock_next f j⟩

theorem ordinary_leaf {hh : 0 < H} {S : Fibres 128 H t} {n : Nat}
    {x y : Key H (.leaf n)} (h : Step hh S (.leaf n) x y) : Ordinary x.2 y.2 := by
  cases h with
  | leaf x y f he =>
    change Ordinary (point f (BasePadded.stage x)) (point f (BasePadded.stage y))
    rw [he]
    exact ordinary_point _ _

def OrdinaryLayer (A B : Shape) (i : Nat) : Prop :=
  i = 0 ∨ i = length A+3 ∨ i = length A+length B+6 ∨
    i = 2*length A+length B+9 ∨ i = 2*length A+length B+10 ∨
    i = 2*length A+length B+11 ∨ i = 2*length A+length B+12

def Classification (H : Nat) (A B : Shape) (i : Nat) (x y : Point) : Prop :=
  (OrdinaryLayer A B i ∧ Ordinary x y) ∨
  (i = 1 ∧ Entrance H 2 x y) ∨ (i = length A+2 ∧ Exit H 2 x y) ∨
  (i = length A+4 ∧ Entrance H 6 x y) ∨ (i = length A+length B+5 ∧ Exit H 6 x y) ∨
  (i = length A+length B+7 ∧ Entrance H 10 x y) ∨
  (i = 2*length A+length B+8 ∧ Exit H 10 x y) ∨
  (2 ≤ i ∧ i < length A+2) ∨
  (length A+5 ≤ i ∧ i < length A+5+length B) ∨
  (length A+length B+8 ≤ i ∧ i < 2*length A+length B+8)

theorem Step.classify {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}
    {x y : Key H (.fork A B)} (h : Step hh S (.fork A B) x y) :
    Classification H A B (layer (.fork A B) x.1) x.2 y.2 := by
  cases h with
  | parent f h =>
    apply Or.inl
    constructor
    · cases h <;> simp [OrdinaryLayer,parentPoint,atPlace,layer,Parent.layer]
    · change Ordinary (point f _) (point f _)
      simp only [time]
      rw [h.time_step]
      exact ordinary_point _ _
  | enterL A B g k f =>
    exact Or.inr (Or.inl ⟨rfl, f,zeroDigit hh,S.pick (zeroDigit hh) k,rfl,
      by simp [liftL,startKey,atPlace,time_start,point,descendA]⟩)
  | exitL A B g k f =>
    exact Or.inr (Or.inr (Or.inl ⟨by simp [liftL,finishKey,atPlace,layer,layer_finish]; omega,
      f,zeroDigit hh,S.pick (zeroDigit hh) k,by simp [liftL,finishKey,atPlace,time_finish,point,descendA],rfl⟩))
  | enterB A B g k f =>
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,f,g,S.pick g k,rfl,
      by simp [liftB,startKey,atPlace,time_start,point,descendB]⟩)))
  | exitB A B g k f =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [liftB,finishKey,atPlace,layer,layer_finish]; omega,
      f,g,S.pick g k,by simp [liftB,finishKey,atPlace,time_finish,point,descendB],rfl⟩))))
  | enterR A B g k f =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
      f,zeroDigit hh,S.pick (zeroDigit hh) k,rfl,by simp [liftR,startKey,atPlace,time_start,point,descendA]⟩)))))
  | exitR A B g k f =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by simp [liftR,finishKey,atPlace,layer,layer_finish]; omega,
      f,zeroDigit hh,S.pick (zeroDigit hh) k,by simp [liftR,finishKey,atPlace,time_finish,point,descendA],rfl⟩))))))
  | insideL g h =>
    have he := h.layer_step
    rename_i x y
    have hy := layer_le A y.1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by simp [liftL,layer],by simp [liftL,layer]; omega⟩)))))))
  | insideB h =>
    have he := h.layer_step
    rename_i x y
    have hy := layer_le B y.1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by simp [liftB,layer],by simp [liftB,layer]; omega⟩))))))))
  | insideR g h =>
    have he := h.layer_step
    rename_i x y
    have hy := layer_le A y.1
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by simp [liftR,layer],by simp [liftR,layer]; omega⟩))))))))

variable {hh : 0 < H} {S : Fibres 128 H t} {s A B : Shape}

def Trace.Pt (tr : Trace hh S s) (i : Nat) : Point := (tr.run i).2

theorem Trace.classify (tr : Trace hh S (.fork A B)) (i : Nat) (hi : i < length (.fork A B)) :
    Classification H A B i (tr.Pt i) (tr.Pt (i+1)) := by
  have h := (tr.steps i hi).classify
  rwa [tr.layers i hi.le] at h

theorem Trace.ordinary (tr : Trace hh S (.fork A B)) (i : Nat) (hi : OrdinaryLayer A B i) :
    Ordinary (tr.Pt i) (tr.Pt (i+1)) := by
  have hlt : i < length (.fork A B) := by
    simp only [OrdinaryLayer] at hi
    simp only [length]
    omega
  have h := tr.classify i hlt
  rcases h with h|h|h|h|h|h|h|h|h|h
  · exact h.2
  all_goals unfold OrdinaryLayer at hi; omega

theorem Trace.entranceL (tr : Trace hh S (.fork A B)) : Entrance H 2 (tr.Pt 1) (tr.Pt 2) := by
  have h := tr.classify 1 (by simp [length]; omega)
  rcases h with h|h|h|h|h|h|h|h|h|h
  · have := h.1
    unfold OrdinaryLayer at this
    omega
  · exact h.2
  all_goals omega

theorem Trace.exitL (tr : Trace hh S (.fork A B)) :
    Exit H 2 (tr.Pt (length A+2)) (tr.Pt (length A+3)) := by
  have h := tr.classify (length A+2) (by simp [length]; omega)
  rcases h with h|h|h|h|h|h|h|h|h|h
  · have := h.1
    unfold OrdinaryLayer at this
    omega
  · omega
  · exact h.2
  all_goals omega

theorem Trace.entranceB (tr : Trace hh S (.fork A B)) :
    Entrance H 6 (tr.Pt (length A+4)) (tr.Pt (length A+5)) := by
  have h := tr.classify (length A+4) (by simp [length]; omega)
  rcases h with h|h|h|h|h|h|h|h|h|h
  · have := h.1
    unfold OrdinaryLayer at this
    omega
  · omega
  · omega
  · exact h.2
  all_goals omega

theorem Trace.exitB (tr : Trace hh S (.fork A B)) :
    Exit H 6 (tr.Pt (length A+length B+5)) (tr.Pt (length A+length B+6)) := by
  have h := tr.classify (length A+length B+5) (by simp [length]; omega)
  rcases h with h|h|h|h|h|h|h|h|h|h
  · have := h.1
    unfold OrdinaryLayer at this
    omega
  · omega
  · omega
  · omega
  · exact h.2
  all_goals omega

theorem Trace.entranceR (tr : Trace hh S (.fork A B)) :
    Entrance H 10 (tr.Pt (length A+length B+7)) (tr.Pt (length A+length B+8)) := by
  have h := tr.classify (length A+length B+7) (by simp [length]; omega)
  rcases h with h|h|h|h|h|h|h|h|h|h
  · have := h.1
    unfold OrdinaryLayer at this
    omega
  · omega
  · omega
  · omega
  · omega
  · exact h.2
  all_goals omega

theorem Trace.exitR (tr : Trace hh S (.fork A B)) :
    Exit H 10 (tr.Pt (2*length A+length B+8)) (tr.Pt (2*length A+length B+9)) := by
  have h := tr.classify (2*length A+length B+8) (by simp [length]; omega)
  rcases h with h|h|h|h|h|h|h|h|h|h
  · have := h.1
    unfold OrdinaryLayer at this
    omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h.2
  all_goals omega

end
end Reach285.RecGraph
