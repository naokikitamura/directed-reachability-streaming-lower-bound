import Reach285.HardnessProperty
import Reach285.TraceInfo

/-! Embed a deterministic alternating binary transcript into the common
simultaneous-round model. Each round is either the first Alice message,
one original word (sent by just one party), or a constant padding round.
All prefixes are *functions of the original complete transcript*, which
is essential for the information budget. -/
namespace Reach285
noncomputable section
open AtlasA AtlasA.Stream

namespace AltEmbed
variable {B W q : Nat} {X Z : Type}

abbrev Word (W : Nat) := Fin W → Bool
abbrev Packet (B W : Nat) := Fin (B+1) × Word W
abbrev Hist (B W i : Nat) := History Unit Unit (Packet B W) (Word W) i

def emptyA (π : Alternating B W) : Packet B W := (0,π.initial)

def code (π : Alternating B W) (t : Trace B W q) : Nat → Unit × Packet B W × Word W
  | 0 => ((),(t.1,π.initial),π.initial)
  | j+1 =>
    if hj : j < q then
      if bobTurn j then ((),emptyA π,t.2 ⟨j,hj⟩)
      else ((),(0,t.2 ⟨j,hj⟩),π.initial)
    else ((),emptyA π,π.initial)

def encode (π : Alternating B W) (i : Nat) (t : Trace B W q) : Hist B W i :=
  ((),fun j => code π t j.val)

def readCut {i : Nat} (h : Hist B W i) : Fin (B+1) :=
  if hi : 0 < i then (h.2 ⟨0,hi⟩).2.1.1 else 0

def readWord (π : Alternating B W) {i : Nat} (h : Hist B W i) (j : Nat) : Word W :=
  if hj : j+1 < i then
    if bobTurn j then (h.2 ⟨j+1,hj⟩).2.2 else (h.2 ⟨j+1,hj⟩).2.1.2
  else π.initial

def prevWord (π : Alternating B W) : (j : Nat) → Hist B W (j+1) → Word W
  | 0,_ => π.initial
  | j+1,h => readWord π h j

theorem readCut_encode (π : Alternating B W) (t : Trace B W q) {i : Nat} (hi : 0 < i) :
    readCut (encode π i t) = t.1 := by
  simp [readCut,hi,encode,code]

theorem readWord_encode (π : Alternating B W) (t : Trace B W q) {i j : Nat}
    (hi : j+1 < i) (hj : j < q) :
    readWord π (encode π i t) j = t.2 ⟨j,hj⟩ := by
  simp [readWord,hi,encode,code,hj]
  split <;> simp_all

theorem prevWord_encode (π : Alternating B W) (a b : Bits) {j : Nat} (hj : j < q) :
    prevWord π j (encode π (j+1) (π.trace q a b)) = π.word a b j := by
  cases j with
  | zero => rfl
  | succ j =>
    change readWord π (encode π (j+1+1) (π.trace q a b)) j = π.word a b (j+1)
    rw [readWord_encode _ _ (by omega) (by omega)]
    rfl

def sendA (π : Alternating B W) (q : Nat) (a : X → Bits) :
    (i : Nat) → Hist B W i → X → Packet B W
  | 0,_,x => (π.first (a x),π.initial)
  | j+1,h,x =>
    if j < q then
      if bobTurn j then emptyA π
      else (0,π.send j (a x) (readCut h) (prevWord π j h))
    else emptyA π

def sendB (π : Alternating B W) (q : Nat) (b : Z → Bits) :
    (i : Nat) → Hist B W i → Z → Word W
  | 0,_,_ => π.initial
  | j+1,h,y =>
    if j < q then
      if bobTurn j then π.send j (b y) (readCut h) (prevWord π j h)
      else π.initial
    else π.initial

def rounds (π : Alternating B W) (q : Nat) (a : X → Bits) (b : Z → Bits) :
    Rounds Unit X Z Unit Unit (Packet B W) (Word W) where
  pre := fun _ _ _ => ()
  short := fun _ _ _ _ _ => ()
  sendA i _ h _ x := sendA π q a i h x
  sendB i _ h _ y := sendB π q b i h y
  pre_rect _ := Rectangular.const ()
  short_rect _ _ _ := Rectangular.const ()

theorem send_code (π : Alternating B W) (q : Nat) (a : X → Bits) (b : Z → Bits)
    (i : Nat) (x : X) (y : Z) :
    let t := π.trace q (a x) (b y)
    let h := encode π i t
    ((),sendA π q a i h x,sendB π q b i h y) = code π t i := by
  cases i with
  | zero => rfl
  | succ j =>
    dsimp only
    by_cases hj : j < q
    · simp only [sendA,sendB,code,if_pos hj,dif_pos hj]
      rw [readCut_encode _ _ (by omega),prevWord_encode _ _ _ hj]
      change _ = if bobTurn j then ((),emptyA π,π.word (a x) (b y) (j+1))
        else ((),(0,π.word (a x) (b y) (j+1)),π.initial)
      rw [Alternating.word]
      cases hb : bobTurn j <;> simp [Alternating.trace]
    · simp [sendA,sendB,code,hj]

theorem rounds_trace (π : Alternating B W) (q : Nat) (a : X → Bits) (b : Z → Bits)
    (i : Nat) (x : X) (y : Z) :
    (rounds π q a b).trace i () x y = encode π i (π.trace q (a x) (b y)) := by
  induction i with
  | zero => exact Prod.ext rfl (funext fun j => Fin.elim0 j)
  | succ i ih =>
    rw [Rounds.trace,ih]
    apply Prod.ext
    · rfl
    · funext j
      refine Fin.lastCases ?_ (fun l => ?_) j
      · simp only [Fin.snoc_last,encode,Fin.val_last]
        exact send_code π q a b i x y
      · simp [Fin.snoc_castSucc,encode]

def decode (π : Alternating B W) (q : Nat) {i : Nat} (h : Hist B W i) : Trace B W q :=
  (readCut h,fun j => readWord π h j.val)

theorem decode_encode (π : Alternating B W) (t : Trace B W q) {i : Nat} (hi : q+1 ≤ i) :
    decode π q (encode π i t) = t := by
  apply Prod.ext
  · exact readCut_encode _ _ (by omega)
  · funext j
    exact readWord_encode π t (by have := j.isLt; omega) j.isLt

theorem decode_trace (π : Alternating B W) (q : Nat) (a : X → Bits) (b : Z → Bits)
    {i : Nat} (hi : q+1 ≤ i) (x : X) (y : Z) :
    decode π q ((rounds π q a b).trace i () x y) = π.trace q (a x) (b y) := by
  rw [rounds_trace,decode_encode _ _ hi]

end AltEmbed
end
end Reach285
