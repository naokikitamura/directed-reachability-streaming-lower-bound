import Reach285.LocalStep

/-!
Run one bounded local simulation. The party sees its own block, the public
cut, the incoming state, and a finite row of bits. Neither the global time
nor the number of bits consumed is included in the returned state.
-/
namespace Reach285
open AtlasA AtlasA.Stream

variable {M : Machine}

abbrev blockActive (cut : Nat) (side : Bool) (s : St M) : Prop :=
  s.done = false ∧ onBob cut s = side

def localStep (p own : Bits) (cut : Nat) (side coin : Bool) (s : St M) : St M :=
  if side then bobStep p own cut coin s else step p own coin s

theorem localStep_eq (p a b : Bits) (side coin : Bool) (s : St M)
    (h : onBob a.length s = side) :
    localStep p (if side then b else a) a.length side coin s = step p (a ++ b) coin s := by
  cases side
  · have hn : ¬ a.length < s.cursor := of_decide_eq_false h
    exact (step_first p a b coin s (Nat.le_of_not_lt hn)).symm
  · exact (step_second p a b coin s (of_decide_eq_true h)).symm

/-- Run until termination, a change of owner, or exhaustion of the row.
At the exact end of a row it is the returned state that determines whether
there has been a timeout (the state is still active). -/
def runBlock (p own : Bits) (cut : Nat) (side : Bool) : Bits → St M → St M
  | [], s => s
  | coin :: rest, s =>
    if blockActive cut side s then
      runBlock p own cut side rest (localStep p own cut side coin s)
    else s

/-- Padding later rounds after a halt leaves the state unchanged. -/
theorem runBlock_done (p own : Bits) (cut : Nat) (side : Bool) (coins : Bits)
    (s : St M) (hd : s.done = true) : runBlock p own cut side coins s = s := by
  cases coins with
  | nil => rfl
  | cons coin rest => simp [runBlock, blockActive, hd]

/-- Agreement with the global random tape is needed only while the party
has not yet yielded or halted. There is no constraint on unused row bits. -/
def BlockCoins (M : Machine) (p a b : Bits) (c : Nat → Bool) (t : Nat)
    (side : Bool) (coins : Bits) : Prop :=
  ∀ i (hi : i < coins.length),
    (∀ j ≤ i, blockActive a.length side (atTime M p (a ++ b) c (t+j))) →
    coins[i] = c (t+i)

theorem runBlock_atTime (p a b : Bits) (c : Nat → Bool) (t : Nat)
    (side : Bool) (coins : Bits) (hc : BlockCoins M p a b c t side coins) :
    let r := runBlock p (if side then b else a) a.length side coins (atTime M p (a ++ b) c t)
    ∃ d ≤ coins.length, r = atTime M p (a ++ b) c (t+d) ∧
      (¬ blockActive a.length side r ∨ d = coins.length) ∧
      ∀ i < d, blockActive a.length side (atTime M p (a ++ b) c (t+i)) := by
  induction coins generalizing t with
  | nil => exact ⟨0, Nat.le_refl _, rfl, Or.inr rfl, by intro i hi; omega⟩
  | cons coin rest ih =>
    dsimp only [runBlock]
    split
    · rename_i h
      have hc₀ : coin = c t := hc 0 (Nat.succ_pos _) (by
        intro j hj
        rw [show j = 0 by omega, Nat.add_zero]
        exact h)
      have hc' : BlockCoins M p a b c (t+1) side rest := by
        intro i hi ha
        have he := hc (i+1) (Nat.succ_lt_succ hi) (by
          intro j hj
          cases j with
          | zero => exact h
          | succ j =>
            rw [show t + (j + 1) = t + 1 + j by omega]
            exact ha j (by omega))
        rw [show t + (i + 1) = t + 1 + i by omega] at he
        exact he
      rw [localStep_eq p a b side coin _ h.2, hc₀, ← atTime]
      obtain ⟨d, hd, he, hend, ha⟩ := ih (t+1) hc'
      refine ⟨d+1, Nat.succ_le_succ hd, ?_, hend.imp_right (fun e => congrArg Nat.succ e), ?_⟩
      · rw [show t + (d + 1) = t + 1 + d by omega]
        exact he
      · intro i hi
        cases i with
        | zero => exact h
        | succ i =>
          rw [show t + (i + 1) = t + 1 + i by omega]
          exact ha i (by omega)
    · rename_i h
      exact ⟨0, Nat.zero_le _, rfl, Or.inl h, by intro i hi; omega⟩


/-- If a prefix stays with one party, only its last step can change phase. -/
theorem phase_after_block (p a b : Bits) (c : Nat → Bool) (t d : Nat)
    (side : Bool) (hs : onBob a.length (atTime M p (a ++ b) c t) = side)
    (ha : ∀ i < d, blockActive a.length side (atTime M p (a ++ b) c (t+i))) :
    phase a.length (atTime M p (a ++ b) c (t+d)) =
      phase a.length (atTime M p (a ++ b) c t) +
        if onBob a.length (atTime M p (a ++ b) c (t+d)) = side then 0 else 1 := by
  induction d with
  | zero => simp [hs]
  | succ d ih =>
    have hside := (ha d (Nat.lt_succ_self d)).2
    have hp := (switches_eq_phase M p a b c (t+d)).2
    have he := ih (fun i hi => ha i (by omega))
    rw [if_pos hside, Nat.add_zero] at he
    rw [Nat.add_succ, atTime, phase_step p a b _ _ hp, he, hside]

/-- If the global run halts within the row budget, the local run cannot
time out. The witness d is a proof variable and is not sent to the peer.
The hypothesis includes a halt on the last possible step. -/
theorem runBlock_progress (p a b : Bits) (c : Nat → Bool) (t k : Nat)
    (side : Bool) (coins : Bits) (hc : BlockCoins M p a b c t side coins)
    (hs : onBob a.length (atTime M p (a ++ b) c t) = side)
    (hk : k ≤ coins.length) (hd : (atTime M p (a ++ b) c (t+k)).done = true) :
    let r := runBlock p (if side then b else a) a.length side coins (atTime M p (a ++ b) c t)
    ∃ d ≤ k, r = atTime M p (a ++ b) c (t+d) ∧
      (r.done = true ∨ (onBob a.length r ≠ side ∧
        phase a.length r = phase a.length (atTime M p (a ++ b) c t) + 1)) := by
  intro r
  obtain ⟨d, _, he, hend, ha⟩ := runBlock_atTime p a b c t side coins hc
  change r = atTime M p (a ++ b) c (t+d) at he
  have hdk : d ≤ k := by
    by_contra h
    have hn := (ha k (by omega)).1
    rw [hd] at hn
    contradiction
  refine ⟨d, hdk, he, ?_⟩
  by_cases hr : r.done = true
  · exact Or.inl hr
  have hside : onBob a.length r ≠ side := by
    intro h
    have hd' := hend.resolve_left (fun hna => hna ⟨Bool.eq_false_iff.mpr hr, h⟩)
    have hdk' : d = k := by omega
    apply hr
    rw [he, hdk']
    exact hd
  refine Or.inr ⟨hside, ?_⟩
  rw [he] at hside ⊢
  rw [phase_after_block p a b c t d side hs ha, if_neg hside]

end Reach285
