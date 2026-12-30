import Reach285.Simulation
import Reach285.OutputGap

/-! Exact coupling at a finite cutoff. Success may also occur after the cutoff,
so the protocol's probability is bounded below by the finite-time expression. -/
namespace Reach285
open AtlasA AtlasA.Stream
noncomputable section
variable {M : Machine} {p a b : Bits} {S P T B : Nat}

def runTable (M : Machine) (S P B : Nat) (p a b : Bits) (w : Table P T) :
    Record M S P B p :=
  play M S P B p a b (rowsOf w)

def winRate (M : Machine) (S P B T : Nat) (p a b : Bits) (z : Bool) : ℝ :=
  ((Finset.univ.filter fun w : Table P T =>
    answer M S P B p (runTable M S P B p a b w) = z).card : ℝ) / Fintype.card (Table P T)

theorem goodCoins_answer (hr : resource M p (a ++ b) S P true)
    (hab : (a ++ b).length ≤ B) (w : Table P T) (z : Bool)
    (hg : goodCoins M p (a ++ b) (fun y => y = [z]) T
      (Adaptive.read (pick M p a b P T) w T) = true) :
    answer M S P B p (runTable M S P B p a b w) = z := by
  simp only [goodCoins, decide_eq_true_eq] at hg
  exact answer_of_message (passBudget_pos hr)
    (atTime_bounded hr le_rfl hab (readCoins M p a b w) T)
    (last_message hr hab w hg.1) hg.1 hg.2

theorem successAt_le_winRate (hr : resource M p (a ++ b) S P true)
    (hab : (a ++ b).length ≤ B) (T : Nat) (z : Bool) :
    successAt M p (a ++ b) (fun y => y = [z]) T ≤ winRate M S P B T p a b z := by
  have hn : T ≤ Fintype.card (TableIx P T) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.le_trans (Nat.le_succ T) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hden : (Fintype.card (Table P T) : ℝ) = 2 ^ Fintype.card (TableIx P T) := by
    unfold Table
    rw [Fintype.card_fun, Fintype.card_bool]
    push_cast
    rfl
  rw [← Adaptive.successAt_eq (pick_fresh hr T) le_rfl hn, winRate, hden]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro w hw
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, goodCoins_answer hr hab w z
    (Finset.mem_filter.mp hw).2⟩

/-- For finitely many promised inputs there is a single public row length.
No dependence of the protocol on the correct answer or the sample is needed. -/
theorem common_winRate {ι : Type*} [Fintype ι] (M : Machine) (S P B : Nat)
    (p : Bits) (a b : ι → Bits) (z : ι → Bool)
    (h : ∀ i, resource M p (a i ++ b i) S P true ∧ (a i ++ b i).length ≤ B ∧
      (2:ℝ)/3 ≤ prob M p (a i ++ b i) (fun y => y = [z i])) :
    ∃ T, ∀ i, (7:ℝ)/12 < winRate M S P B T p (a i) (b i) (z i) := by
  obtain ⟨T, ht⟩ := exists_common_successAt (Finset.univ : Finset ι) M (fun _ => p)
    (fun i => a i ++ b i) (fun i y => y = [z i]) (fun i _ => (h i).2.2)
  exact ⟨T, fun i => (ht i (Finset.mem_univ _)).trans_le
    (successAt_le_winRate (h i).1 (h i).2.1 T (z i))⟩

end
end Reach285
