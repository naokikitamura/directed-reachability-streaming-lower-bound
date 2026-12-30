import Reach285.Wire
import Reach285.Block

/-!
A fixed schedule of 1 + 2P one-sender rounds. In the simultaneous model the
other sender has a singleton alphabet. Alice first sends a capped cut. The
public start word is not a message. Every other message depends only on the
public data, the sender's own input, the cut, and the previous word.
-/
namespace Reach285
open AtlasA AtlasA.Stream
noncomputable section
variable {M : Machine} {S P B : Nat}

def cutMsg (B : Nat) (a : Bits) : Fin (B+1) := ⟨min a.length B, by omega⟩

def bobTurn (i : Nat) : Bool := decide (i % 2 = 1)

theorem turn_phase (cut : Nat) (s : St M) :
    bobTurn (phase cut s) = onBob cut s := by
  rw [bobTurn, phase_mod_two]
  cases onBob cut s <;> decide

def nextWord (M : Machine) (S P B : Nat) (p own : Bits) (cut : Fin (B+1))
    (i : Nat) (row : Bits) (prev : Word M S P p.length B) : Word M S P p.length B :=
  sendState S P p.length B
    (runBlock p own cut.val (bobTurn i) row (receiveState M S P p.length B prev))

def message (M : Machine) (S P B : Nat) (p a b : Bits) (rows : Nat → Bits) :
    Nat → Word M S P p.length B
  | 0 => sendState S P p.length B (start M)
  | i+1 => nextWord M S P B p (if bobTurn i then b else a) (cutMsg B a) i (rows i)
      (message M S P B p a b rows i)

/-- Equality of local data and the incoming messages suffices, even off support. -/
theorem message_local (M : Machine) (S P B : Nat) (p a b a' b' : Bits)
    (rows : Nat → Bits) (i : Nat) (hc : cutMsg B a = cutMsg B a')
    (ho : (if bobTurn i then b else a) = (if bobTurn i then b' else a'))
    (hm : message M S P B p a b rows i = message M S P B p a' b' rows i) :
    message M S P B p a b rows (i+1) = message M S P B p a' b' rows (i+1) := by
  rw [message, message, hc, ho, hm]

abbrev Record (M : Machine) (S P B : Nat) (p : Bits) :=
  Fin (B+1) × (Fin (2*P) → Word M S P p.length B)

def play (M : Machine) (S P B : Nat) (p a b : Bits) (rows : Nat → Bits) :
    Record M S P B p :=
  (cutMsg B a, fun i => message M S P B p a b rows (i.val+1))

/-- Read the answer from the last message. Unfinished or malformed outputs default to false. -/
def answer (M : Machine) (S P B : Nat) (p : Bits) (r : Record M S P B p) : Bool :=
  if h : 0 < 2*P then
    let s := receiveState M S P p.length B (r.2 ⟨2*P-1, by omega⟩)
    s.done && decide (s.out.reverse = [true])
  else false

def recordWidth (M : Machine) (S P B : Nat) (p : Bits) :=
  ((B+1).log2 + 1) + stateWidth M S P p.length B * (2*P)

theorem record_fits (M : Machine) (S P B : Nat) (p : Bits) :
    Fits (Record M S P B p) (recordWidth M S P B p) := by
  have hw : Fits (Word M S P p.length B) (stateWidth M S P p.length B) := by
    simp [Fits, Word]
  exact (Fits.fin _).pair (hw.array _)

theorem recordWidth_bound (M : Machine) (S P : Nat) {n : Nat} (s t : Fin n) :
    recordWidth M S P (streamCap n) (natListCode [n,s.val,t.val]) ≤
      3 * logSize n + 3 + 2 * P * (machineCost M * (S+1) + 4 * logSize n + (P+1).log2 + 7) := by
  unfold recordWidth
  rw [Nat.mul_comm _ (2*P)]
  exact Nat.add_le_add (stream_width_le (n := n) (by unfold streamCap; omega))
    (Nat.mul_le_mul_left _ (stateWidth_bound M S P s t))

theorem message_step {p a b : Bits} {rows : Nat → Bits} (hab : (a ++ b).length ≤ B)
    {i : Nat} {s : St M} (hs : Bounded S P p.length B s)
    (hm : message M S P B p a b rows i = sendState S P p.length B s) :
    message M S P B p a b rows (i+1) = sendState S P p.length B
      (runBlock p (if bobTurn i then b else a) a.length (bobTurn i) (rows i) s) := by
  have ha : a.length ≤ B := by rw [List.length_append] at hab; omega
  rw [message, nextWord, hm, receive_send hs]
  simp only [cutMsg, Nat.min_eq_left ha]

theorem answer_of_message {p a b : Bits} {rows : Nat → Bits} {s : St M}
    (hp : 1 ≤ P) (hs : Bounded S P p.length B s)
    (hm : message M S P B p a b rows (2*P) = sendState S P p.length B s)
    (hd : s.done = true) {z : Bool} (ho : s.out.reverse = [z]) :
    answer M S P B p (play M S P B p a b rows) = z := by
  rw [answer, dif_pos (by omega)]
  simp only [play, show 2*P-1+1 = 2*P by omega, hm, receive_send hs, hd, ho]
  cases z <;> rfl

end
end Reach285
