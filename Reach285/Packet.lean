import Reach285.Bounds

/-!
An exact fixed-size state message. The embedding into bits is chosen once for
each *public* parameter tuple. The decoder is total, including unused words.
No running time or random position is transmitted.
-/
namespace Reach285
open AtlasA AtlasA.Stream

variable {M : Machine} {S P a b : Nat}

/-- There are three possibilities per output position: 0, 1, or padding.
Thus an empty output and a string of zeros have distinct representations. -/
def outputSlots (S : Nat) (xs : Bits) : Fin S → Option Bool := fun i => xs[i.val]?

theorem outputSlots_inj {xs ys : Bits} (hx : xs.length ≤ S) (hy : ys.length ≤ S)
    (h : outputSlots S xs = outputSlots S ys) : xs = ys := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < S
  · exact congrFun h ⟨i,hi⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

def indexOfPos (j : Int) (h : InWindow S j) : Fin (2*S+1) :=
  ⟨(j + (S : Int)).toNat, by unfold InWindow at h; omega⟩

theorem indexOfPos_inj {j k : Int} {hj : InWindow S j} {hk : InWindow S k}
    (h : indexOfPos j hj = indexOfPos k hk) : j = k := by
  have he := congrArg Fin.val h
  simp only [indexOfPos] at he
  unfold InWindow at hj hk
  omega

/-- A finite product, in the same order as the ten fields of St. -/
abbrev Packet (M : Machine) (S P a b : Nat) :=
  Fin (M.states+1) × Fin (a+2) × Fin (b+2) × Fin (P+1) ×
  (Fin M.tapes → Fin (2*S+1)) × (Fin M.tapes → Fin (2*S+1)) ×
  (Fin M.tapes → Fin (2*S+1)) ×
  (Fin M.tapes → Fin (2*S+1) → Fin (M.alphabet+1)) ×
  (Fin S → Option Bool) × Bool

def packState (s : St M) (hs : Bounded S P a b s) : Packet M S P a b :=
  (s.q, ⟨s.par.toNat, by obtain ⟨_, h, _⟩ := hs.pos; omega⟩,
    ⟨s.cursor, by have := hs.pos.2.2.1; omega⟩, ⟨s.passes, Nat.lt_succ_of_le hs.pass⟩,
    (fun i => indexOfPos _ (hs.tapes i).1), (fun i => indexOfPos _ (hs.tapes i).2.1),
    (fun i => indexOfPos _ (hs.tapes i).2.2), window S s, outputSlots S s.out, s.done)

theorem packState_inj {s u : St M} {hs : Bounded S P a b s} {hu : Bounded S P a b u}
    (h : packState s hs = packState u hu) : s = u := by
  simp only [packState, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨hq, hp, hc, hpass, hh, hl, hr, hw, ho, hd⟩ := h
  have hpar : s.par = u.par := by
    have hs0 := hs.pos.1
    have hu0 := hu.pos.1
    omega
  have hhead : s.h = u.h := funext fun i => indexOfPos_inj (congrFun hh i)
  have hlo : s.lo = u.lo := funext fun i => indexOfPos_inj (congrFun hl i)
  have hhi : s.hi = u.hi := funext fun i => indexOfPos_inj (congrFun hr i)
  have hcells := cells_eq_of_window_eq hs.blank hu.blank hw
  have hout := outputSlots_inj hs.output hu.output ho
  cases s
  cases u
  exact (St.mk.injEq ..).mpr ⟨hq, hpar, hc, hpass, hhead, hlo, hhi, hcells, hout, hd⟩

/-- A bit budget for a finite type. -/
def Fits (α : Type) [Fintype α] (k : Nat) : Prop := Fintype.card α ≤ 2 ^ k

theorem Fits.pair {α β : Type} [Fintype α] [Fintype β] {j k : Nat}
    (h : Fits α j) (g : Fits β k) : Fits (α × β) (j + k) := by
  unfold Fits
  rw [Fintype.card_prod, pow_add]
  exact Nat.mul_le_mul h g

theorem Fits.array {α : Type} [Fintype α] {k : Nat} (n : Nat) (h : Fits α k) :
    Fits (Fin n → α) (k * n) := by
  unfold Fits
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left h n

theorem Fits.fin (n : Nat) : Fits (Fin n) (n.log2 + 1) := by
  unfold Fits
  rw [Fintype.card_fin]
  exact Nat.le_of_lt Nat.lt_log2_self

theorem Fits.bits {α : Type} [Fintype α] {k : Nat} (h : Fits α k) :
    Nonempty (α ↪ (Fin k → Bool)) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact h

/-- Positions on each work tape can even be allotted a unary-sized budget.
The parameter and input heads, and the pass counter, use logarithmic budgets. -/
def stateWidth (M : Machine) (S P a b : Nat) :=
  ((M.states+1).log2 + 1) + (((a+2).log2 + 1) + (((b+2).log2 + 1) +
  (((P+1).log2 + 1) + ((2*S+1)*M.tapes + ((2*S+1)*M.tapes + ((2*S+1)*M.tapes +
  (((M.alphabet+1).log2 + 1)*(2*S+1)*M.tapes + (2*S + 1))))))))

theorem packet_fits (M : Machine) (S P a b : Nat) :
    Fits (Packet M S P a b) (stateWidth M S P a b) := by
  have hpos : Fits (Fin (2*S+1)) (2*S+1) := by
    unfold Fits
    rw [Fintype.card_fin]
    exact Nat.le_of_lt Nat.lt_two_pow_self
  have hout : Fits (Option Bool) 2 := by
    simp only [Fits, Fintype.card_option, Fintype.card_bool]
    decide
  have hd : Fits Bool 1 := by simp [Fits]
  have ht := hpos.array M.tapes
  have hw := ((Fits.fin (M.alphabet+1)).array (2*S+1)).array M.tapes
  exact (Fits.fin _).pair ((Fits.fin _).pair ((Fits.fin _).pair ((Fits.fin _).pair
    (ht.pair (ht.pair (ht.pair (hw.pair ((hout.array S).pair hd))))))))

end Reach285
