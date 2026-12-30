import Reach285.Protocol
import Reach285.Clock

/-!
The analysis may inspect the whole input to couple the official computation to
a public table. The protocol uses only individual rows, independent of inputs.
-/
namespace Reach285
open AtlasA AtlasA.Stream
noncomputable section
variable {M : Machine} {p a b : Bits} {S P T B : Nat}

abbrev Table (P T : Nat) := TableIx P T → Bool

def rowsOf (w : Table P T) (j : Nat) : Bits :=
  List.ofFn fun i : Fin T => lookup w j i.val

theorem active_before {x : Bits} {c : Nat → Bool} {u : Nat}
    (hd : (atTime M p x c T).done = true) (ha : (atTime M p x c u).done = false) :
    u < T := by
  by_contra h
  rw [show u = T + (u-T) by omega, done_stable hd, hd] at ha
  contradiction

theorem row_matches (hr : resource M p (a ++ b) S P true) (w : Table P T)
    (hd : (atTime M p (a ++ b) (readCoins M p a b w) T).done = true)
    {t j : Nat}
    (hj : phase a.length (atTime M p (a ++ b) (readCoins M p a b w) t) = j)
    (hc : clock M p a b (readCoins M p a b w) t = 0) :
    BlockCoins M p a b (readCoins M p a b w) t (bobTurn j) (rowsOf w j) := by
  intro i hi ha
  have hu := active_before hd (ha i le_rfl).1
  have hs := (ha 0 (Nat.zero_le i)).2
  have hp := phase_after_block p a b (readCoins M p a b w) t i (bobTurn j) hs
    (fun r h => ha r (Nat.le_of_lt h))
  rw [if_pos (ha i le_rfl).2, Nat.add_zero, hj] at hp
  have he := clock_on_block p a b (readCoins M p a b w) t i (bobTurn j) ha
  rw [hc, Nat.zero_add] at he
  have hx := readCoins_eq hr w hu
  dsimp only at hx
  rw [hx, hp, he]
  simp only [rowsOf, List.getElem_ofFn]

/-- At each message boundary, either the computation has halted, or a new
phase starts exactly at its first unused coin. The time t is not transmitted. -/
theorem message_tracks (hr : resource M p (a ++ b) S P true) (hab : (a ++ b).length ≤ B)
    (w : Table P T) (hd : (atTime M p (a ++ b) (readCoins M p a b w) T).done = true)
    (j : Nat) :
    let c := readCoins M p a b w
    ∃ t ≤ T, message M S P B p a b (rowsOf w) j =
        sendState S P p.length B (atTime M p (a ++ b) c t) ∧
      ((atTime M p (a ++ b) c t).done = true ∨
        (phase a.length (atTime M p (a ++ b) c t) = j ∧ clock M p a b c t = 0)) := by
  intro c
  induction j with
  | zero => exact ⟨0, Nat.zero_le _, rfl, Or.inr ⟨phase_start _ _, rfl⟩⟩
  | succ j ih =>
    obtain ⟨t, ht, hm, hphase⟩ := ih
    have hs := message_step hab (atTime_bounded hr le_rfl hab c t) hm
    rcases hphase with hdone | ⟨hj, hc⟩
    · rw [runBlock_done _ _ _ _ _ _ hdone] at hs
      exact ⟨t, ht, hs, Or.inl hdone⟩
    have hside : onBob a.length (atTime M p (a ++ b) c t) = bobTurn j := by
      rw [← hj, turn_phase]
    have hmrow := row_matches hr w hd hj hc
    obtain ⟨d, _, he, hend, ha⟩ := runBlock_atTime p a b c t (bobTurn j) (rowsOf w j) hmrow
    rw [he] at hs hend
    have htime : t+d ≤ T := by
      cases d with
      | zero => exact ht
      | succ d =>
        have := active_before hd (ha d (by omega)).1
        omega
    refine ⟨t+d, htime, hs, ?_⟩
    by_cases hdone : (atTime M p (a ++ b) c (t+d)).done = true
    · exact Or.inl hdone
    have hlt := active_before hd (Bool.eq_false_iff.mpr hdone)
    have hne : onBob a.length (atTime M p (a ++ b) c (t+d)) ≠ bobTurn j := by
      intro h
      have hu := hend.resolve_left (fun h' => h' ⟨Bool.eq_false_iff.mpr hdone, h⟩)
      simp only [rowsOf, List.length_ofFn] at hu
      omega
    refine Or.inr ⟨?_, clock_reset p a b c t d (bobTurn j) hside ha hne⟩
    rw [phase_after_block p a b c t d (bobTurn j) hside ha, if_neg hne, hj]

/-- The entire final official state is recovered on every tape halting by T. -/
theorem last_message (hr : resource M p (a ++ b) S P true) (hab : (a ++ b).length ≤ B)
    (w : Table P T) (hd : (atTime M p (a ++ b) (readCoins M p a b w) T).done = true) :
    message M S P B p a b (rowsOf w) (2*P) =
      sendState S P p.length B (atTime M p (a ++ b) (readCoins M p a b w) T) := by
  obtain ⟨t, ht, he, hv⟩ := message_tracks hr hab w hd (2*P)
  have hlt := phase_lt a.length (switches_eq_phase M p a b (readCoins M p a b w) t).2
    (hr _ t).2
  have hdone := hv.resolve_right (fun h => (Nat.ne_of_lt hlt) h.1)
  have hs := done_stable hdone (T-t)
  rw [Nat.add_sub_of_le ht] at hs
  rw [hs]
  exact he

end
end Reach285
