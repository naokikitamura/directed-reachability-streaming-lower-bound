import Reach285.Coins

/-! Uniform finite random tables for adaptive, nonrepeating queries. The index type
    can for example be a phase number paired with a local time within that phase.
    The query rule must be a function of the already observed bits. -/
namespace Reach285.Adaptive
open AtlasA AtlasA.Stream

variable {I : Type*}

/-- Observed bits, in order, from a table of independent fair coins. -/
def read (pick : Bits → I) (w : I → Bool) : Nat → Bits
  | 0 => []
  | t + 1 => let c := read pick w t; c ++ [w (pick c)]

theorem read_length (pick : Bits → I) (w : I → Bool) (t : Nat) :
    (read pick w t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [read, ih]

/-- Freshness only needs to be checked on actual trajectories. -/
def Fresh (pick : Bits → I) (T : Nat) : Prop :=
  ∀ w : I → Bool, ∀ t < T, ∀ j < t, pick (read pick w j) ≠ pick (read pick w t)

variable [DecidableEq I]

def toggle (k : I) (w : I → Bool) : I → Bool :=
  fun i => if i = k then !(w i) else w i

theorem toggle_twice (k : I) (w : I → Bool) : toggle k (toggle k w) = w := by
  funext i
  by_cases h : i = k <;> simp [toggle, h]

theorem read_toggle {pick : Bits → I} {k : I} {w : I → Bool} {t : Nat}
    (h : ∀ i < t, pick (read pick w i) ≠ k) :
    read pick (toggle k w) t = read pick w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [read, read]
    simp only [ih (fun i hi => h i (by omega)), toggle, if_neg (h t (by omega))]

variable [Fintype I]

def fiber (pick : Bits → I) (t : Nat) (c : Bits) : Finset (I → Bool) :=
  Finset.univ.filter fun w => read pick w t = c

theorem mem_fiber {pick : Bits → I} {t : Nat} {c : Bits} {w : I → Bool} :
    w ∈ fiber pick t c ↔ read pick w t = c := by
  simp [fiber]

theorem mem_fiber_snoc {pick : Bits → I} {t : Nat} {c : Bits} {b : Bool} {w : I → Bool} :
    w ∈ fiber pick (t+1) (c ++ [b]) ↔ w ∈ fiber pick t c ∧ w (pick c) = b := by
  rw [mem_fiber, read, mem_fiber]
  simp only [List.append_singleton_inj]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h⟩

theorem toggle_mem {pick : Bits → I} {T t : Nat} (hf : Fresh pick T) (ht : t < T)
    {c : Bits} {b : Bool} {w : I → Bool} (h : w ∈ fiber pick (t+1) (c ++ [b])) :
    toggle (pick c) w ∈ fiber pick (t+1) (c ++ [!b]) := by
  obtain ⟨hw, hb⟩ := mem_fiber_snoc.mp h
  rw [mem_fiber] at hw
  subst c
  rw [mem_fiber_snoc, mem_fiber]
  exact ⟨read_toggle (hf w t ht), by simp [toggle, hb]⟩

theorem fiber_equipotent {pick : Bits → I} {T t : Nat} (hf : Fresh pick T) (ht : t < T)
    (c : Bits) :
    (fiber pick (t+1) (c ++ [false])).card = (fiber pick (t+1) (c ++ [true])).card := by
  refine Finset.card_bij' (fun w _ => toggle (pick c) w) (fun w _ => toggle (pick c) w)
    (fun _ h => toggle_mem hf ht h) (fun _ h => toggle_mem hf ht h)
    (fun w _ => toggle_twice _ w) (fun w _ => toggle_twice _ w)

theorem fiber_double {pick : Bits → I} {T t : Nat} (hf : Fresh pick T) (ht : t < T)
    (c : Bits) (b : Bool) :
    (fiber pick (t+1) (c ++ [b])).card * 2 = (fiber pick t c).card := by
  have h₀ : (fiber pick t c).filter (fun w => w (pick c) = false) =
      fiber pick (t+1) (c ++ [false]) := by
    ext
    rw [mem_fiber_snoc, Finset.mem_filter]
  have h₁ : (fiber pick t c).filter (fun w => ¬ w (pick c) = false) =
      fiber pick (t+1) (c ++ [true]) := by
    ext
    rw [mem_fiber_snoc, Finset.mem_filter]
    simp
  have h := Finset.card_filter_add_card_filter_not (s := fiber pick t c)
    (fun w => w (pick c) = false)
  rw [h₀, h₁] at h
  have he := fiber_equipotent hf ht c
  cases b <;> omega

/-- Each prescribed sequence of t observations is realized by exactly 2^(N−t)
    tables, irrespective of how the next index is selected. -/
theorem fiber_card {pick : Bits → I} {T t : Nat} (hf : Fresh pick T) (ht : t ≤ T)
    (hn : t ≤ Fintype.card I) {c : Bits} (hc : c.length = t) :
    (fiber pick t c).card = 2^(Fintype.card I - t) := by
  subst t
  rw [← List.reverse_reverse c] at *
  generalize c.reverse = d at *
  induction d with
  | nil => simp [fiber, read]
  | cons b d ih =>
    rw [List.reverse_cons] at *
    simp only [List.length_append, List.length_singleton] at ht hn ⊢
    have h := fiber_double hf ht d.reverse b
    rw [ih (by omega) (by omega)] at h
    rw [show Fintype.card I - d.reverse.length =
      (Fintype.card I - (d.reverse.length + 1)) + 1 by omega, pow_succ] at h
    omega

/-- The numerator for any event of the observation history scales by the same
    factor as the size of the finite sample space. -/
theorem count_event {pick : Bits → I} {T t : Nat} (hf : Fresh pick T) (ht : t ≤ T)
    (hn : t ≤ Fintype.card I) (f : Bits → Bool) :
    (Finset.univ.filter fun w => f (read pick w t) = true).card =
      (allBits t).countP f * 2^(Fintype.card I - t) := by
  let s := ((allBits t).filter f).toFinset
  have hs : s.card = (allBits t).countP f := by
    rw [List.countP_eq_length_filter]
    exact List.toFinset_card_of_nodup ((nodup_allBits t).filter f)
  have hm (c : Bits) : c ∈ s ↔ c.length = t ∧ f c = true := by
    simp [s, mem_allBits]
  have he : (Finset.univ.filter fun w => f (read pick w t) = true) =
      (Finset.univ.filter fun w => read pick w t ∈ s) := by
    ext
    simp [hm, read_length]
  rw [he, ← Finset.sum_card_fiberwise_eq_card_filter Finset.univ s (fun w => read pick w t),
    ← hs]
  exact Finset.sum_const_nat fun c hc => fiber_card hf ht hn ((hm c).mp hc).1

/-- Exact distributional bridge to the official finite-time experiment. -/
theorem successAt_eq {pick : Bits → I} {T t : Nat} (hf : Fresh pick T) (ht : t ≤ T)
    (hn : t ≤ Fintype.card I) (M : Machine) (p x : Bits) (ok : Bits → Prop) :
    ((Finset.univ.filter fun w => goodCoins M p x ok t (read pick w t) = true).card : ℝ)
      / 2^(Fintype.card I) = successAt M p x ok t := by
  rw [count_event hf ht hn]
  let a := (allBits t).countP (goodCoins M p x ok t)
  change ((a * 2^(Fintype.card I - t) : Nat) : ℝ) / 2^(Fintype.card I) =
    (a : ℝ) / 2^t
  push_cast
  have he : (2:ℝ)^(Fintype.card I) = 2^t * 2^(Fintype.card I - t) := by
    rw [← pow_add, Nat.add_sub_of_le hn]
  rw [he, mul_div_mul_right _ _ (by positivity)]

end Reach285.Adaptive
