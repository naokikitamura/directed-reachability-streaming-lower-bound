import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! v7 p.16. The last simultaneous round is deliberately excluded
from the weight. The schedule includes its count (needed for (12)). -/
namespace Reach285.Schedule
noncomputable section
open scoped BigOperators

structure State where
  r : Nat
  D : Nat → Nat

def Valid (s : State) : Prop := 0 < s.r ∧ Antitone s.D

def stopped (k : Nat) (s : State) : Prop := s.r = 1 ∨ k ≤ s.D (s.r-1)

def live (k : Nat) (s : State) : Prop := 1 < s.r ∧ s.D (s.r-1) < k

theorem stopped_or_live {k : Nat} {s : State} (hs : Valid s) :
    stopped k s ∨ live k s := by
  unfold stopped live
  by_cases hr : s.r = 1
  · exact Or.inl (Or.inl hr)
  · by_cases hd : k ≤ s.D (s.r-1)
    · exact Or.inl (Or.inr hd)
    · exact Or.inr ⟨by have := hs.1; omega, by omega⟩

theorem not_stopped_live {k : Nat} {s : State} (hs : Valid s) (h : ¬ stopped k s) :
    live k s := (stopped_or_live hs).resolve_left h

def w (D : Nat → Nat) (i : Nat) : ℚ := (1/2)^D i

def weightSum (D : Nat → Nat) (m : Nat) : ℚ :=
  ∑ j ∈ Finset.range m, w D (j+1)

def Z (s : State) : ℚ := weightSum s.D (s.r-1)

theorem w_pos (D : Nat → Nat) (i : Nat) : 0 < w D i :=
  pow_pos (by norm_num) _

theorem prefix_zero (D : Nat → Nat) : weightSum D 0 = 0 := by simp [weightSum]

theorem prefix_succ (D : Nat → Nat) (m : Nat) :
    weightSum D (m+1) = weightSum D m + w D (m+1) := by
  simp only [weightSum, Finset.sum_range_succ]

theorem prefix_nonneg (D : Nat → Nat) (m : Nat) : 0 ≤ weightSum D m :=
  Finset.sum_nonneg fun j _ => (w_pos D (j+1)).le

theorem prefix_pos (D : Nat → Nat) {m : Nat} (hm : 0 < m) : 0 < weightSum D m := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [prefix_succ]
  linarith [prefix_nonneg D m,w_pos D (m+1)]

theorem prefix_mono (D : Nat → Nat) : Monotone (weightSum D) := by
  intro i j hij
  induction j,hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [prefix_succ]
    linarith [w_pos D (j+1)]

theorem w_antitone_pow {a b : Nat} (h : a ≤ b) :
    (1/2:ℚ)^b ≤ (1/2:ℚ)^a := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [pow_succ]
    have hn : 0 ≤ (1/2:ℚ)^b := pow_nonneg (by norm_num) _
    linarith

theorem Z_pos {s : State} (h : 1 < s.r) : 0 < Z s :=
  prefix_pos s.D (by omega)

theorem exists_cut (s : State) : ∃ c, 2*Z s ≤ 3*weightSum s.D c := by
  refine ⟨s.r-1, ?_⟩
  have h := prefix_nonneg s.D (s.r-1)
  unfold Z
  linarith

noncomputable def cut (s : State) : Nat := Nat.find (exists_cut s)

theorem cut_le (s : State) : cut s ≤ s.r-1 := by
  apply Nat.find_min'
  unfold Z
  linarith [prefix_nonneg s.D (s.r-1)]

theorem cut_ge {s : State} (h : 1 < s.r) : 0 < cut s := by
  have hc := Nat.find_spec (exists_cut s)
  change 2*Z s ≤ 3*weightSum s.D (cut s) at hc
  by_contra! hz
  have he : cut s = 0 := by omega
  rw [he,prefix_zero] at hc
  linarith [Z_pos h]

theorem cut_spec (s : State) : 2*Z s ≤ 3*weightSum s.D (cut s) :=
  Nat.find_spec (exists_cut s)

theorem cut_min {s : State} {j : Nat} (h : j < cut s) :
    3*weightSum s.D j < 2*Z s :=
  lt_of_not_ge (Nat.find_min (exists_cut s) h)

def left (s : State) : State := ⟨cut s,s.D⟩

def advance (D : Nat → Nat) (c i : Nat) : Nat :=
  if i ≤ c then D i + 1 else D i

def right (s : State) : State := ⟨s.r,advance s.D (cut s)⟩

theorem advance_antitone {D : Nat → Nat} (h : Antitone D) (c : Nat) :
    Antitone (advance D c) := by
  intro i j hij
  have hd := h hij
  unfold advance
  split <;> split <;> omega

theorem left_valid {k : Nat} {s : State} (hs : Valid s) (hl : live k s) :
    Valid (left s) := ⟨cut_ge hl.1,hs.2⟩

theorem right_valid {s : State} (hs : Valid s) : Valid (right s) :=
  ⟨hs.1,advance_antitone hs.2 _⟩

theorem w_advance_le (D : Nat → Nat) (c i : Nat) (h : i ≤ c) :
    w (advance D c) i = w D i / 2 := by
  simp [w,advance,h,pow_succ,div_eq_mul_inv]

theorem w_advance_gt (D : Nat → Nat) (c i : Nat) (h : c < i) :
    w (advance D c) i = w D i := by simp [w,advance,not_le.mpr h]

theorem prefix_advance (D : Nat → Nat) (c m : Nat) :
    weightSum (advance D c) m = weightSum D m - weightSum D (min c m)/2 := by
  induction m with
  | zero => simp [prefix_zero]
  | succ m ih =>
    rw [prefix_succ,prefix_succ,ih]
    by_cases hc : m+1 ≤ c
    · rw [Nat.min_eq_right (by omega : m ≤ c),Nat.min_eq_right hc,
        prefix_succ,w_advance_le _ _ _ hc]
      ring
    · have hm : c ≤ m := by omega
      rw [Nat.min_eq_left hm,Nat.min_eq_left (by omega : c ≤ m+1),
        w_advance_gt _ _ _ (by omega : c < m+1)]
      ring

theorem left_shrink {s : State} (h : 1 < s.r) : Z (left s) < (2/3)*Z s := by
  have hlt : cut s-1 < cut s := by have := cut_ge h; omega
  have hc := cut_min hlt
  change weightSum s.D (cut s-1) < (2/3)*Z s
  linarith

theorem right_shrink (s : State) : Z (right s) ≤ (2/3)*Z s := by
  change weightSum (advance s.D (cut s)) (s.r-1) ≤ (2/3)*Z s
  rw [prefix_advance,Nat.min_eq_left (cut_le s)]
  have hc := cut_spec s
  change weightSum s.D (s.r-1) - weightSum s.D (cut s)/2 ≤ (2/3)*Z s
  unfold Z at *
  linarith

/-- Both branches of Lemma 9, with positivity of the legal cut. -/
theorem lemma9_shrink {k : Nat} {s : State} (h : live k s) :
    1 ≤ cut s ∧ cut s < s.r ∧
      Z (left s) < (2/3)*Z s ∧ Z (right s) ≤ (2/3)*Z s := by
  have hp := cut_ge h.1
  have he := cut_le s
  exact ⟨by omega,by have := h.1; omega,left_shrink h.1,right_shrink s⟩

def root (k : Nat) : State := ⟨2^k,fun _ => 0⟩

theorem root_valid (k : Nat) : Valid (root k) :=
  ⟨Nat.pow_pos (by decide),fun _ _ _ => le_rfl⟩

theorem root_Z (k : Nat) : Z (root k) < (2:ℚ)^k := by
  have hpos : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  have he : Z (root k) = (((2:Nat)^k-1 : Nat):ℚ) := by
    simp [Z,root,weightSum,w]
  rw [he, Nat.cast_sub (by omega : 1 ≤ (2:Nat)^k)]
  push_cast
  linarith

theorem live_Z_lower {k : Nat} {s : State} (h : live k s) :
    (1/2:ℚ)^k ≤ Z s := by
  have hr : s.r-1-1+1 = s.r-1 := by have := h.1; omega
  have he := prefix_succ s.D (s.r-1-1)
  rw [hr] at he
  unfold Z
  rw [he]
  have hw := w_antitone_pow (show s.D (s.r-1) ≤ k from h.2.le)
  have hn := prefix_nonneg s.D (s.r-1-1)
  unfold w
  linarith

def limit (k q : Nat) : ℚ := (2:ℚ)^k * (2/3)^q

theorem limit_succ (k q : Nat) : limit k (q+1) = (2/3)*limit k q := by
  simp [limit,pow_succ,mul_assoc,mul_left_comm,mul_comm]

theorem root_limit (k : Nat) : Z (root k) < limit k 0 := by
  simpa [limit] using root_Z k

theorem branch_limits {k q : Nat} {s : State} (hl : live k s)
    (hz : Z s < limit k q) :
    Z (left s) < limit k (q+1) ∧ Z (right s) < limit k (q+1) := by
  rw [limit_succ]
  constructor
  · linarith [left_shrink hl.1]
  · linarith [right_shrink s]

theorem limit_final (k : Nat) : limit k (4*k) ≤ (1/2:ℚ)^k := by
  unfold limit
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem lemma9_stop {k : Nat} {s : State} (hv : Valid s)
    (hz : Z s < limit k (4*k)) : stopped k s := by
  by_contra! h
  have hl := not_stopped_live hv h
  exact (not_lt_of_ge (live_Z_lower hl)) (hz.trans_le (limit_final k))

end
end Reach285.Schedule
