import Reach285.GraphLocal
import Reach285.GeometricEnergy

/-! Geometry-only supergraph of the actual edge union. At an inner
interval different edges may have completely different initial frames.
Hence induction on its paths does not assume a single logical copy. -/
namespace Reach285.RecGraph
noncomputable section
open Geo
variable {H t : Nat}

abbrev Key (H : Nat) (s : Shape) := Place (Dir H) s × Vec 128 × ℤ

def atPlace (s : Shape) (x : Place (Dir H) s) (f : Frame 128) : Key H s :=
  (x,pos f (time s x),Geo.clock f (time s x))

def parentPoint {A B : Shape} (x : Parent (Dir H)) (f : Frame 128) : Key H (.fork A B) :=
  atPlace (.fork A B) (.inl x) f

def liftL {A B : Shape} (g : Dir H) (x : Key H A) : Key H (.fork A B) :=
  (.inr (.inl (g,x.1)),x.2)

def liftB {A B : Shape} (x : Key H B) : Key H (.fork A B) :=
  (.inr (.inr (.inl x.1)),x.2)

def liftR {A B : Shape} (g : Dir H) (x : Key H A) : Key H (.fork A B) :=
  (.inr (.inr (.inr (g,x.1))),x.2)

def startKey (s : Shape) (f : Frame 128) : Key H s := atPlace s (firstPlace s) f
def finishKey (s : Shape) (f : Frame 128) : Key H s := atPlace s (lastPlace s) f

theorem key_start (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128) :
    key hh S s f (start s) = (startKey s f : Key H s) := by
  simp [key,actual_start,atTime,startKey,atPlace,place_start,time_start]

theorem key_finish (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128) :
    key hh S s f (finish s) = (finishKey s f : Key H s) := by
  simp [key,actual_finish,atTime,finishKey,atPlace,place_finish,time_finish]

inductive Step (hh : 0 < H) (S : Fibres 128 H t) : (s : Shape) → Key H s → Key H s → Prop
  | leaf {n : Nat} (x y : BasePadded.Node n) (f : Frame 128)
      (h : BasePadded.stage y = BasePadded.stage x+1) :
      Step hh S (.leaf n) (atPlace (.leaf n) x f) (atPlace (.leaf n) y f)
  | parent {A B : Shape} {x y : Parent (Dir H)} (f : Frame 128) (h : ParentArc x y) :
      Step hh S (.fork A B) (parentPoint x f) (parentPoint y f)
  | enterL (A B : Shape) (g : Dir H) (k : Fin t) (f : Frame 128) :
      Step hh S (.fork A B) (parentPoint (.l1 g) f)
        (liftL g (startKey A (descendA hh S f 2 k)))
  | exitL (A B : Shape) (g : Dir H) (k : Fin t) (f : Frame 128) :
      Step hh S (.fork A B) (liftL g (finishKey A (descendA hh S f 2 k)))
        (parentPoint (.l4 g) f)
  | enterB (A B : Shape) (g : Dir H) (k : Fin t) (f : Frame 128) :
      Step hh S (.fork A B) (parentPoint (.l5 g) f)
        (liftB (startKey B (descendB S f g k)))
  | exitB (A B : Shape) (g : Dir H) (k : Fin t) (f : Frame 128) :
      Step hh S (.fork A B) (liftB (finishKey B (descendB S f g k)))
        (parentPoint (.r8 g) f)
  | enterR (A B : Shape) (g : Dir H) (k : Fin t) (f : Frame 128) :
      Step hh S (.fork A B) (parentPoint (.r9 g) f)
        (liftR g (startKey A (descendA hh S f 10 k)))
  | exitR (A B : Shape) (g : Dir H) (k : Fin t) (f : Frame 128) :
      Step hh S (.fork A B) (liftR g (finishKey A (descendA hh S f 10 k)))
        (parentPoint (.r12 g) f)
  | insideL {A B : Shape} (g : Dir H) {x y : Key H A} (h : Step hh S A x y) :
      Step hh S (.fork A B) (liftL g x) (liftL g y)
  | insideB {A B : Shape} {x y : Key H B} (h : Step hh S B x y) :
      Step hh S (.fork A B) (liftB x) (liftB y)
  | insideR {A B : Shape} (g : Dir H) {x y : Key H A} (h : Step hh S A x y) :
      Step hh S (.fork A B) (liftR g x) (liftR g y)

theorem Public.step (hh : 0 < H) (S : Fibres 128 H t) {s : Shape}
    {x y : Logical (Dir H) t s} (h : Public (Dir H) t s x y) (f : Frame 128) :
    Step hh S s (key hh S s f x) (key hh S s f y) := by
  induction h generalizing f with
  | leaf h => exact Step.leaf _ _ _ (base_public_step h)
  | parent h => exact Step.parent f h
  | enterL A B g k =>
    have he := Step.enterL (hh := hh) (S := S) A B g k f
    rw [← key_start hh S] at he
    exact he
  | exitL A B g k =>
    have he := Step.exitL (hh := hh) (S := S) A B g k f
    rw [← key_finish hh S] at he
    exact he
  | enterB A B g k =>
    have he := Step.enterB (hh := hh) (S := S) A B g k f
    rw [← key_start hh S] at he
    exact he
  | exitB A B g k =>
    have he := Step.exitB (hh := hh) (S := S) A B g k f
    rw [← key_finish hh S] at he
    exact he
  | enterR A B g k =>
    have he := Step.enterR (hh := hh) (S := S) A B g k f
    rw [← key_start hh S] at he
    exact he
  | exitR A B g k =>
    have he := Step.exitR (hh := hh) (S := S) A B g k f
    rw [← key_finish hh S] at he
    exact he
  | insideL g k h ih => exact Step.insideL g (ih _)
  | insideB g k h ih => exact Step.insideB (ih _)
  | insideR g k h ih => exact Step.insideR g (ih _)

theorem Private.step (hh : 0 < H) (S : Fibres 128 H t) {b : Bool} {s : Shape}
    {a : Raw (Dir H) t b s} {x y : Logical (Dir H) t s}
    (h : Private (Dir H) t b s a x y) (f : Frame 128) :
    Step hh S s (key hh S s f x) (key hh S s f y) := by
  induction h generalizing f with
  | leaf a h => exact Step.leaf _ _ _ (base_input_step h)
  | insideL a g k h ih => exact Step.insideL g (ih _)
  | insideB a g k h ih => exact Step.insideB (ih _)
  | insideR a g k h ih => exact Step.insideR g (ih _)

theorem arc_step (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (x y : Physical hh S s f) (h : arc hh S s f a b x y) : Step hh S s x.val y.val := by
  rcases h with (⟨u,v,h,rfl,rfl⟩|⟨u,v,h,rfl,rfl⟩)|⟨u,v,h,rfl,rfl⟩
  · exact h.step hh S f
  · exact h.step hh S f
  · exact h.step hh S f

theorem Step.layer_step {hh : 0 < H} {S : Fibres 128 H t} {s : Shape} {x y : Key H s}
    (h : Step hh S s x y) : layer s y.1 = layer s x.1+1 := by
  induction h with
  | leaf x y f he => exact he
  | parent f he => exact he.layer_step _ _
  | enterL | exitL | enterB | exitB | enterR | exitR =>
    simp only [parentPoint,startKey,finishKey,liftL,liftB,liftR,atPlace,layer,Parent.layer,
      layer_start,layer_finish] <;> omega
  | insideL g he ih | insideB he ih | insideR g he ih =>
    simp only [liftL,liftB,liftR,layer]; omega

/-- A full trace at consecutive physical layers, without requiring
its first and last keys to have the same logical history. -/
structure Trace (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) where
  run : Nat → Key H s
  layers : ∀ i ≤ length s, layer s (run i).1 = i
  steps : ∀ i < length s, Step hh S s (run i) (run (i+1))

def projL {A B : Shape} (x : Key H (.fork A B)) : Key H A :=
  (match x.1 with | .inr (.inl (_,p)) => p | _ => firstPlace A,x.2)

def projB {A B : Shape} (x : Key H (.fork A B)) : Key H B :=
  (match x.1 with | .inr (.inr (.inl p)) => p | _ => firstPlace B,x.2)

def projR {A B : Shape} (x : Key H (.fork A B)) : Key H A :=
  (match x.1 with | .inr (.inr (.inr (_,p))) => p | _ => firstPlace A,x.2)

theorem projL_layer {A B : Shape} (x : Key H (.fork A B))
    (h1 : 2 ≤ layer (.fork A B) x.1) (h2 : layer (.fork A B) x.1 ≤ length A+2) :
    layer A (projL x).1+2 = layer (.fork A B) x.1 := by
  rcases x with ⟨x,P,T⟩
  rcases x with x|⟨g,x⟩|x|⟨g,x⟩
  · cases x <;> simp [layer,Parent.layer] at h1 h2 <;> omega
  · simp [layer,projL]; omega
  · simp [layer] at h2; omega
  · simp [layer] at h2; omega

theorem projB_layer {A B : Shape} (x : Key H (.fork A B))
    (h1 : length A+5 ≤ layer (.fork A B) x.1)
    (h2 : layer (.fork A B) x.1 ≤ length A+5+length B) :
    layer B (projB x).1+(length A+5) = layer (.fork A B) x.1 := by
  rcases x with ⟨x,P,T⟩
  rcases x with x|⟨g,x⟩|x|⟨g,x⟩
  · cases x <;> simp [layer,Parent.layer] at h1 h2 <;> omega
  · have := layer_le A x
    simp [layer] at h1; omega
  · simp [layer,projB]; omega
  · simp [layer] at h2; omega

theorem projR_layer {A B : Shape} (x : Key H (.fork A B))
    (h1 : length A+length B+8 ≤ layer (.fork A B) x.1)
    (h2 : layer (.fork A B) x.1 ≤ length A+length B+8+length A) :
    layer A (projR x).1+(length A+length B+8) = layer (.fork A B) x.1 := by
  rcases x with ⟨x,P,T⟩
  rcases x with x|⟨g,x⟩|x|⟨g,x⟩
  · cases x <;> simp [layer,Parent.layer] at h1 h2 <;> omega
  · have := layer_le A x
    simp [layer] at h1; omega
  · have := layer_le B x
    simp [layer] at h1; omega
  · simp [layer,projR]; omega

theorem Step.projectL {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}
    {x y : Key H (.fork A B)} (h : Step hh S (.fork A B) x y)
    (h1 : 2 ≤ layer (.fork A B) x.1) (h2 : layer (.fork A B) x.1 < length A+2) :
    Step hh S A (projL x) (projL y) := by
  cases h with
  | insideL g h => exact h
  | parent f he => cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at h1 h2 <;> omega
  | _ =>
    simp only [parentPoint,startKey,finishKey,liftL,liftB,liftR,atPlace,layer,Parent.layer,
      layer_start,layer_finish] at h1 h2
    omega

theorem Step.projectB {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}
    {x y : Key H (.fork A B)} (h : Step hh S (.fork A B) x y)
    (h1 : length A+5 ≤ layer (.fork A B) x.1)
    (h2 : layer (.fork A B) x.1 < length A+5+length B) :
    Step hh S B (projB x) (projB y) := by
  cases h with
  | insideB h => exact h
  | insideL g h =>
    rename_i x y
    have := layer_le A x.1
    simp [liftL,layer] at h1
    omega
  | parent f he => cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at h1 h2 <;> omega
  | _ =>
    simp only [parentPoint,startKey,finishKey,liftL,liftB,liftR,atPlace,layer,Parent.layer,
      layer_start,layer_finish] at h1 h2
    omega

theorem Step.projectR {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}
    {x y : Key H (.fork A B)} (h : Step hh S (.fork A B) x y)
    (h1 : length A+length B+8 ≤ layer (.fork A B) x.1)
    (h2 : layer (.fork A B) x.1 < length A+length B+8+length A) :
    Step hh S A (projR x) (projR y) := by
  cases h with
  | insideR g h => exact h
  | insideL g h =>
    rename_i x y
    have := layer_le A x.1
    simp [liftL,layer] at h1
    omega
  | insideB h =>
    rename_i x y
    have := layer_le B x.1
    simp [liftB,layer] at h1
    omega
  | parent f he => cases he <;> simp [parentPoint,atPlace,layer,Parent.layer] at h1 h2 <;> omega
  | _ =>
    simp only [parentPoint,startKey,finishKey,liftL,liftB,liftR,atPlace,layer,Parent.layer,
      layer_start,layer_finish] at h1 h2
    omega

variable {hh : 0 < H} {S : Fibres 128 H t} {A B : Shape}

def Trace.left (tr : Trace hh S (.fork A B)) : Trace hh S A where
  run i := projL (tr.run (2+i))
  layers i hi := by
    have h := tr.layers (2+i) (by simp [length]; omega)
    have he := projL_layer (tr.run (2+i)) (by omega) (by omega)
    omega
  steps i hi := by
    have h := tr.layers (2+i) (by simp [length]; omega)
    exact (tr.steps (2+i) (by simp [length]; omega)).projectL (by omega) (by omega)

def Trace.middle (tr : Trace hh S (.fork A B)) : Trace hh S B where
  run i := projB (tr.run (length A+5+i))
  layers i hi := by
    have h := tr.layers (length A+5+i) (by simp [length]; omega)
    have he := projB_layer (tr.run (length A+5+i)) (by omega) (by omega)
    omega
  steps i hi := by
    have h := tr.layers (length A+5+i) (by simp [length]; omega)
    exact (tr.steps (length A+5+i) (by simp [length]; omega)).projectB (by omega) (by omega)

def Trace.right (tr : Trace hh S (.fork A B)) : Trace hh S A where
  run i := projR (tr.run (length A+length B+8+i))
  layers i hi := by
    have h := tr.layers (length A+length B+8+i) (by simp [length]; omega)
    have he := projR_layer (tr.run (length A+length B+8+i)) (by omega) (by omega)
    omega
  steps i hi := by
    have h := tr.layers (length A+length B+8+i) (by simp [length]; omega)
    exact (tr.steps (length A+length B+8+i) (by simp [length]; omega)).projectR (by omega) (by omega)

end
end Reach285.RecGraph
