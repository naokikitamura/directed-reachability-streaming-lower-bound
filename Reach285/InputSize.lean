import Reach285.StreamFacts

/-! Bounds for the actual variable-length encodings in TCS6556.
The cursor has two endmarkers. None of the estimates depend on labels, order,
the split point, or a fixed number of bits per edge. -/
namespace Reach285
open AtlasA AtlasA.Stream

/-- On the power-of-two subsequence used in v7; the exponent must be positive. -/
theorem logSize_two_pow {m : Nat} (hm : 0 < m) : logSize (2^m) = m + 1 := by
  have h : 1 < (2 : Nat)^m := Nat.pow_lt_pow_right (by decide : 1 < (2:Nat)) hm
  unfold logSize
  apply congrArg Nat.succ
  apply (Nat.log2_eq_iff (Nat.succ_ne_zero _)).mpr
  rw [pow_succ]
  omega

theorem codeNat_length (v : Nat) : (codeNat v).length = 2 * (v.log2 + 1) + 1 := by
  simp [codeNat, pack, bin]
  omega

theorem codeNat_length_le {v n : Nat} (hv : v ≤ n) :
    (codeNat v).length ≤ 2 * logSize n + 1 := by
  rw [codeNat_length]
  have h : v.log2 < logSize n := by
    by_cases hv0 : v = 0
    · simp [hv0, logSize]
    · exact (Nat.log2_lt hv0).mpr (lt_of_le_of_lt (Nat.le_succ_of_le hv) Nat.lt_log2_self)
  omega

theorem args_length {n : Nat} (s t : Fin n) :
    (natListCode [n,s.val,t.val]).length =
      (codeNat n).length + (codeNat s.val).length + (codeNat t.val).length := by
  simp [natListCode, tuple, codeNat, Nat.add_assoc]

theorem args_length_le {n : Nat} (s t : Fin n) :
    (natListCode [n,s.val,t.val]).length ≤ 6 * logSize n + 3 := by
  rw [args_length]
  have h₁ := codeNat_length_le (Nat.le_refl n)
  have h₂ := codeNat_length_le (Nat.le_of_lt s.isLt)
  have h₃ := codeNat_length_le (Nat.le_of_lt t.isLt)
  omega

private theorem block_length_le {α β : Type} (xs : List α) (f : α → List β)
    (k : Nat) (hf : ∀ i, (f i).length ≤ k) :
    (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := hf x
    omega

theorem arcList_length_le {n : Nat} (g : Graph n) :
    (arcList g).length ≤ n * n := by
  unfold arcList
  refine (block_length_le _ _ n ?_).trans ?_
  · intro i
    exact (List.length_filterMap_le _ _).trans (le_of_eq List.length_finRange)
  · rw [List.length_finRange]

theorem edgeBits_length_le {n : Nat} (es : List (Fin n × Fin n)) :
    (edgeBits es).length ≤ es.length * (4 * logSize n + 2) := by
  unfold edgeBits
  apply block_length_le
  rintro ⟨u,v⟩
  dsimp only
  rw [List.length_append]
  have h₁ := codeNat_length_le (Nat.le_of_lt u.isLt)
  have h₂ := codeNat_length_le (Nat.le_of_lt v.isLt)
  omega

theorem edgeBits_perm_length_le {n : Nat} {g : Graph n} {es : List (Fin n × Fin n)}
    (h : es.Perm (arcList g)) :
    (edgeBits es).length ≤ n * n * (4 * logSize n + 2) := by
  apply (edgeBits_length_le es).trans
  rw [h.length_eq]
  exact Nat.mul_le_mul_right _ (arcList_length_le g)

theorem split_length_le {n : Nat} {g : Graph n} {a b : List (Fin n × Fin n)}
    (h : (a ++ b).Perm (arcList g)) :
    (edgeBits a).length + (edgeBits b).length ≤ n * n * (4 * logSize n + 2) := by
  simpa only [edgeBits_append, List.length_append] using edgeBits_perm_length_le h

/-- Covers the argument head including both endmarkers. -/
theorem args_width_le {n m : Nat} (s t : Fin n)
    (hm : m ≤ (natListCode [n,s.val,t.val]).length + 2) :
    m.log2 + 1 ≤ logSize n + 3 := by
  by_cases h : m = 0
  · simp [h]
  apply Nat.succ_le_of_lt
  apply (Nat.log2_lt h).mpr
  rw [pow_add, show (2:Nat)^3 = 8 by rfl]
  have ha := args_length_le s t
  have hL : logSize n < 2 ^ logSize n := Nat.lt_two_pow_self
  omega

/-- Any length or cursor bound up to the padded stream size has this width. -/
theorem stream_width_le {n m : Nat} (hm : m ≤ n * n * (4 * logSize n + 2) + 2) :
    m.log2 + 1 ≤ 3 * logSize n + 3 := by
  by_cases h : m = 0
  · simp [h]
  apply Nat.succ_le_of_lt
  apply (Nat.log2_lt h).mpr
  have hn : n + 1 < 2 ^ logSize n := Nat.lt_log2_self
  have hL : logSize n < 2 ^ logSize n := Nat.lt_two_pow_self
  have hprod : n * n * (4 * logSize n + 2) ≤
      (2 ^ logSize n) * (2 ^ logSize n) * (4 * (2 ^ logSize n)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have he : (2 : Nat) ^ (3 * logSize n + 3) =
      (2 ^ logSize n) * (2 ^ logSize n) * (8 * (2 ^ logSize n)) := by
    rw [pow_add, Nat.mul_comm 3 (logSize n), pow_mul]
    ring
  rw [he]
  set x := 2 ^ logSize n
  have hpos : 1 ≤ x*x*x := Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega)
    (by omega)) (by omega))
  rw [show x*x*(4*x) = 4*(x*x*x) by ring] at hprod
  rw [show x*x*(8*x) = 8*(x*x*x) by ring]
  omega

theorem args_width {n : Nat} (s t : Fin n) :
    ((natListCode [n,s.val,t.val]).length + 2).log2 + 1 ≤ logSize n + 3 :=
  args_width_le s t le_rfl

theorem edgeBits_width {n : Nat} {g : Graph n} {es : List (Fin n × Fin n)}
    (h : es.Perm (arcList g)) :
    ((edgeBits es).length + 2).log2 + 1 ≤ 3 * logSize n + 3 :=
  stream_width_le (Nat.add_le_add_right (edgeBits_perm_length_le h) 2)

theorem split_width {n : Nat} {g : Graph n} {a b : List (Fin n × Fin n)}
    (h : (a ++ b).Perm (arcList g)) :
    ((edgeBits a).length + 2).log2 + 1 ≤ 3 * logSize n + 3 ∧
    ((edgeBits b).length + 2).log2 + 1 ≤ 3 * logSize n + 3 ∧
    ((edgeBits a ++ edgeBits b).length + 2).log2 + 1 ≤ 3 * logSize n + 3 := by
  have hs := split_length_le h
  rw [List.length_append]
  exact ⟨stream_width_le (by omega), stream_width_le (by omega), stream_width_le (by omega)⟩

end Reach285
