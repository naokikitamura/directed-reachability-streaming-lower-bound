import Reach285.StreamFacts

/-! Prefixes and a common finite success threshold for the official coin experiment.
    No bound on the time to halt is assumed. -/

namespace Reach285
open AtlasA AtlasA.Stream
attribute [local instance] Classical.propDecidable

theorem mem_allBits {c : Bits} {t : Nat} : c ∈ allBits t ↔ c.length = t := by
  induction t generalizing c with
  | zero => simp [allBits]
  | succ t ih =>
    cases c with
    | nil => simp [allBits]
    | cons b l => cases b <;> simp [allBits, ih]

theorem nodup_allBits (t : Nat) : (allBits t).Nodup := by
  induction t with
  | zero => simp [allBits]
  | succ t ih =>
    rw [allBits, List.nodup_append]
    refine ⟨ih.map (by intro x y h; exact (List.cons.inj h).2),
      ih.map (by intro x y h; exact (List.cons.inj h).2), ?_⟩
    intro a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    simp

/-- Group by the *last* bit, although the official enumeration prepends bits. -/
theorem countP_allBits_snoc (t : Nat) (f : Bits → Bool) :
    (allBits (t+1)).countP f =
      (allBits t).countP (fun c => f (c ++ [false])) +
      (allBits t).countP (fun c => f (c ++ [true])) := by
  induction t generalizing f with
  | zero => simp [allBits, List.countP_cons, add_comm]
  | succ t ih =>
    rw [allBits, List.countP_append, List.countP_map, List.countP_map, ih, ih]
    -- Both factors split into four counts, interchanging the first and last bits.
    simp only [allBits, List.countP_append, List.countP_map, Function.comp_def,
      List.cons_append]
    exact add_add_add_comm _ _ _ _

theorem atTime_prefix (M : Machine) (p x : Bits) {c d : Nat → Bool} {t : Nat}
    (h : ∀ i < t, c i = d i) : atTime M p x c t = atTime M p x d t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [atTime, atTime, h t (by omega), ih (fun i hi => h i (by omega))]

theorem atTime_append_done {M : Machine} {p x c : Bits} {t : Nat}
    (hc : c.length = t) (hd : (atTime M p x (fun i => c.getD i false) t).done = true)
    (suffix : Bits) (u : Nat) :
    atTime M p x (fun i => (c ++ suffix).getD i false) (t+u) =
      atTime M p x (fun i => c.getD i false) t := by
  have he : atTime M p x (fun i => (c ++ suffix).getD i false) t =
      atTime M p x (fun i => c.getD i false) t := by
    apply atTime_prefix
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  rw [done_stable (c := fun i => (c ++ suffix).getD i false) (t := t)
    (M := M) (p := p) (x := x) (by rw [he]; exact hd) u, he]

/-- Boolean test used in the numerator of `successAt`. -/
noncomputable def goodCoins (M : Machine) (p x : Bits) (ok : Bits → Prop) (t : Nat)
    (c : Bits) : Bool :=
  decide (let r := atTime M p x (fun i => c.getD i false) t
          r.done = true ∧ ok r.out.reverse)

theorem count_goodCoins_succ (M : Machine) (p x : Bits) (ok : Bits → Prop) (t : Nat) :
    (allBits t).countP (goodCoins M p x ok t) * 2 ≤
      (allBits (t+1)).countP (goodCoins M p x ok (t+1)) := by
  rw [Nat.mul_two, countP_allBits_snoc]
  have h (b : Bool) : (allBits t).countP (goodCoins M p x ok t) ≤
      (allBits t).countP (fun c => goodCoins M p x ok (t+1) (c ++ [b])) := by
    apply List.countP_mono_left
    intro c hc hgood
    simp only [goodCoins, decide_eq_true_eq] at hgood ⊢
    rw [atTime_append_done (mem_allBits.mp hc) hgood.1 [b] 1]
    exact hgood
  exact Nat.add_le_add (h false) (h true)

theorem successAt_le_one (M : Machine) (p x : Bits) (ok : Bits → Prop) (t : Nat) :
    successAt M p x ok t ≤ 1 := by
  unfold successAt
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast (List.countP_le_length.trans (allBits_length t).le :
    (allBits t).countP (goodCoins M p x ok t) ≤ 2^t)

theorem successAt_mono (M : Machine) (p x : Bits) (ok : Bits → Prop) :
    Monotone (successAt M p x ok) := by
  apply monotone_nat_of_le_succ
  intro t
  let a := (allBits t).countP (goodCoins M p x ok t)
  let b := (allBits (t+1)).countP (goodCoins M p x ok (t+1))
  have h : (a : ℝ) * 2 ≤ (b : ℝ) := by exact_mod_cast count_goodCoins_succ M p x ok t
  change (a : ℝ) / 2^t ≤ (b : ℝ) / 2^(t+1)
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity), mul_comm (2^t : ℝ),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- One cutoff works for every point in a finite support, with its own input and
    correctness predicate. The cutoff may depend on the support and the machine. -/
theorem exists_common_successAt {ι : Type*} (s : Finset ι) (M : Machine)
    (p x : ι → Bits) (ok : ι → Bits → Prop)
    (hp : ∀ i ∈ s, (2:ℝ)/3 ≤ prob M (p i) (x i) (ok i)) :
    ∃ T, ∀ i ∈ s, (7:ℝ)/12 < successAt M (p i) (x i) (ok i) T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨u, hu⟩ := exists_successAt (hp a (Finset.mem_insert_self _ _))
    obtain ⟨v, hv⟩ := ih (fun i hi => hp i (Finset.mem_insert_of_mem hi))
    refine ⟨max u v, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hu.trans_le (successAt_mono _ _ _ _ (le_max_left _ _))
    · exact (hv i hi).trans_le (successAt_mono _ _ _ _ (le_max_right _ _))

end Reach285
