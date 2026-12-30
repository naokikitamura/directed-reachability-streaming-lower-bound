import Reach285.Packet
import Reach285.InputSize

/-! Total state messages and the common size budget for all splits on n vertices. -/
namespace Reach285
open AtlasA AtlasA.Stream
noncomputable section
open Classical

variable {M : Machine} {S P a b : Nat}

abbrev Word (M : Machine) (S P a b : Nat) := Fin (stateWidth M S P a b) → Bool

def packetBits (M : Machine) (S P a b : Nat) : Packet M S P a b ↪ Word M S P a b :=
  Classical.choice (packet_fits M S P a b).bits

def sendState (S P a b : Nat) (s : St M) : Word M S P a b :=
  if h : Bounded S P a b s then packetBits _ _ _ _ _ (packState s h) else fun _ => false

theorem sendState_inj {s u : St M} (hs : Bounded S P a b s) (hu : Bounded S P a b u)
    (h : sendState S P a b s = sendState S P a b u) : s = u := by
  rw [sendState, dif_pos hs, sendState, dif_pos hu] at h
  exact packState_inj ((packetBits M S P a b).injective h)

/-- No partial function is invoked on malformed or off-support messages. -/
def receiveState (M : Machine) (S P a b : Nat) (w : Word M S P a b) : St M :=
  if h : ∃ s : St M, Bounded S P a b s ∧ sendState S P a b s = w
    then h.choose else start M

theorem receive_send {s : St M} (h : Bounded S P a b s) :
    receiveState M S P a b (sendState S P a b s) = s := by
  have he : ∃ u : St M, Bounded S P a b u ∧ sendState S P a b u = sendState S P a b s :=
    ⟨s, h, rfl⟩
  rw [receiveState, dif_pos he]
  exact sendState_inj he.choose_spec.1 h he.choose_spec.2

theorem receive_atTime {p x : Bits} (hr : resource M p x S P true)
    (ha : p.length ≤ a) (hb : x.length ≤ b) (c : Nat → Bool) (t : Nat) :
    receiveState M S P a b (sendState S P a b (atTime M p x c t)) = atTime M p x c t :=
  receive_send (atTime_bounded hr ha hb c t)

/-- A bound shared across all input graphs and orders, independent of the answer. -/
def streamCap (n : Nat) := n * n * (4 * logSize n + 2)

def machineCost (M : Machine) : Nat :=
  (M.states+1).log2 + 1 + 2 * (((M.alphabet+1).log2 + 1) + 3) * M.tapes + 2

theorem stateWidth_bound (M : Machine) (S P : Nat) {n : Nat} (s t : Fin n) :
    stateWidth M S P (natListCode [n,s.val,t.val]).length (streamCap n) ≤
      machineCost M * (S+1) + 4 * logSize n + (P+1).log2 + 7 := by
  have hp := args_width s t
  have hx : (streamCap n + 2).log2 + 1 ≤ 3 * logSize n + 3 :=
    stream_width_le (n := n) le_rfl
  unfold stateWidth machineCost
  have h : ((M.states+1).log2 + 1) + (2*S+1)*M.tapes + (2*S+1)*M.tapes +
      (2*S+1)*M.tapes + ((M.alphabet+1).log2 + 1)*(2*S+1)*M.tapes + 2*S + 1 ≤
      ((M.states+1).log2 + 1 + 2 * (((M.alphabet+1).log2 + 1) + 3) * M.tapes + 2) * (S+1) := by
    ring_nf
    omega
  omega

end
end Reach285
