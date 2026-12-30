import Reach285.Success

/-! The deterministic protocol class needed at the root. The first alphabet
has B+1 letters. Then q alternating messages have W bits each. -/
namespace Reach285
open AtlasA AtlasA.Stream
noncomputable section
variable {B W q : Nat}

abbrev Trace (B W q : Nat) := Fin (B+1) × (Fin q → Fin W → Bool)

/-- Total local maps on arbitrary inputs and incoming messages. The initial
word is public, and does not depend on either input. -/
structure Alternating (B W : Nat) where
  first : Bits → Fin (B+1)
  initial : Fin W → Bool
  send : Nat → Bits → Fin (B+1) → (Fin W → Bool) → Fin W → Bool

def Alternating.word (π : Alternating B W) (a b : Bits) : Nat → Fin W → Bool
  | 0 => π.initial
  | i+1 => π.send i (if bobTurn i then b else a) (π.first a) (π.word a b i)

def Alternating.trace (π : Alternating B W) (q : Nat) (a b : Bits) : Trace B W q :=
  (π.first a, fun i => π.word a b (i.val+1))

def traceWidth (B W q : Nat) := ((B+1).log2 + 1) + W*q

theorem trace_fits (B W q : Nat) : Fits (Trace B W q) (traceWidth B W q) := by
  have hw : Fits (Fin W → Bool) W := by simp [Fits]
  exact (Fits.fin _).pair (hw.array _)

theorem Alternating.word_congr {π : Alternating B W} {a b a' b' : Bits}
    (h : π.trace q a b = π.trace q a' b') {i : Nat} (hi : i ≤ q) :
    π.word a b i = π.word a' b' i := by
  cases i with
  | zero => rfl
  | succ i => exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩

/-- Rectangular fibers of the full transcript, also for arbitrary prefixes. -/
theorem Alternating.rectangle {π : Alternating B W} {a b a' b' : Bits}
    (h : π.trace q a b = π.trace q a' b') :
    π.trace q a b' = π.trace q a b := by
  have hc : π.first a = π.first a' := congrArg Prod.fst h
  have hx (i : Nat) (hi : i ≤ q) : π.word a b' i = π.word a b i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hle : i ≤ q := by omega
      by_cases ht : bobTurn i = true
      · rw [Alternating.word_congr h hi, Alternating.word, Alternating.word, if_pos ht, if_pos ht,
          hc, ih hle, Alternating.word_congr h hle]
      · rw [Alternating.word, Alternating.word, if_neg ht, if_neg ht, ih hle]
  exact Prod.ext rfl (funext fun i => hx (i.val+1) i.isLt)

/-- Fix all public coins before running the local maps. -/
def fixedProtocol (M : Machine) (S P B : Nat) (p : Bits) {T : Nat} (w : Table P T) :
    Alternating B (stateWidth M S P p.length B) where
  first := cutMsg B
  initial := sendState S P p.length B (start M)
  send i own cut prev := nextWord M S P B p own cut i (rowsOf w i) prev

theorem fixedProtocol_word (M : Machine) (S P B : Nat) (p a b : Bits) {T : Nat}
    (w : Table P T) (i : Nat) :
    (fixedProtocol M S P B p w).word a b i = message M S P B p a b (rowsOf w) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Alternating.word, ih, message]; rfl

theorem fixedProtocol_trace (M : Machine) (S P B : Nat) (p a b : Bits) {T : Nat}
    (w : Table P T) :
    (fixedProtocol M S P B p w).trace (2*P) a b = runTable M S P B p a b w :=
  Prod.ext rfl (funext fun i => fixedProtocol_word M S P B p a b w (i.val+1))

end
end Reach285
