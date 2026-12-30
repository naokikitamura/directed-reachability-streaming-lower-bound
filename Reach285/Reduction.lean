import Reach285.Samples
import Reach285.FixedCoins
import Reach285.Budget

/-!
Reduction for TCS-6556. V7Root is a proposition, not an axiom. Its proof,
including construction of the samples and a communication lower bound, is open.
-/
namespace Reach285
open AtlasA AtlasA.Stream
noncomputable section

variable {n B W : Nat} {s t : Fin n} {z : Bool} {M : Machine} {S P : Nat}

def Samples.traceLaw (D : Samples s t z) (π : Alternating B W) (q : Nat) :
    Trace B W q → ℝ :=
  OutputGap.law D.μ (fun i (_ : Unit) => π.trace q (D.alice i) (D.bob i))

theorem Samples.fixed_law (D : Samples s t z) (M : Machine) (S P : Nat) {T : Nat}
    (w : Table P T) :
    D.traceLaw (fixedProtocol M S P (streamCap n) (params s t) w) (2*P) =
      OutputGap.law D.μ (fun i (_ : Unit) => D.experiment M S P T i w) := by
  simp only [Samples.traceLaw, fixedProtocol_trace, Samples.experiment]

/-- The seed is fixed for the *pair of distributions*. It need not preserve
pointwise success, and no individual-input derandomization is claimed. -/
theorem fixed_gap (D₀ : Samples s t false) (D₁ : Samples s t true)
    (h : SolvesAt M S P s t) :
    ∃ π : Alternating (streamCap n) (stateWidth M S P (params s t).length (streamCap n)),
      (1:ℝ)/6 < OutputGap.tv (D₀.traceLaw π (2*P)) (D₁.traceLaw π (2*P)) := by
  obtain ⟨T, ht⟩ := samples_gap D₀ D₁ h
  obtain ⟨w, hw⟩ := OutputGap.tv_fix _ _ _ _ ht
  refine ⟨fixedProtocol M S P (streamCap n) (params s t) w, ?_⟩
  rw [Samples.fixed_law, Samples.fixed_law]
  exact hw

/-- The remaining finite communication problem. The number of rounds includes
the first message. Both laws are on the very same transcript alphabet. -/
def HardPair (D₀ : Samples s t false) (D₁ : Samples s t true) (rounds bits : Nat) : Prop :=
  ∀ (B W q : Nat) (π : Alternating B W), q+1 ≤ rounds → traceWidth B W q ≤ bits →
    OutputGap.tv (D₀.traceLaw π q) (D₁.traceLaw π q) ≤ (1:ℝ)/6

theorem hardPair_excludes (D₀ : Samples s t false) (D₁ : Samples s t true)
    {rounds bits : Nat} (hp : HardPair D₀ D₁ rounds bits) (hr : 2*P+1 ≤ rounds)
    (hw : recordWidth M S P (streamCap n) (params s t) ≤ bits) :
    ¬ SolvesAt M S P s t := by
  intro h
  obtain ⟨π, hπ⟩ := fixed_gap D₀ D₁ h
  exact (not_le_of_gt hπ) (hp _ _ (2*P) π hr hw)

/-- A hard pair for each of arbitrarily large indices suffices. This definition
does not refer to streaming machines, their constants, or their correctness. -/
def HardAt (n k : Nat) : Prop :=
  2 ≤ n ∧ ∃ (s t : Fin n), s ≠ t ∧
    ∃ (D₀ : Samples s t false) (D₁ : Samples s t true),
      HardPair D₀ D₁ (2^k) (n * 2^(8192*k))

def V7Root : Prop := ∀ k₀ : Nat, ∃ k ≥ k₀, HardAt (2^(393216*k)) k

/-- An unconditional consequence of the *positive* official statement. -/
theorem official_excludes_hard (h : TCS6556) :
    ∃ k₀ : Nat, ∀ k ≥ k₀, ¬ HardAt (2^(393216*k)) k := by
  obtain ⟨A, C, a, b, hA⟩ := official_implies_solves h
  obtain ⟨k₀, hb⟩ := public_budget C a b (machineCost A)
  refine ⟨k₀, ?_⟩
  intro k hk
  rintro ⟨hn, s, t, hst, D₀, D₁, hp⟩
  have hg := hb k hk
  have hw := (recordWidth_bound A _ _ s t).trans hg.2
  exact hardPair_excludes D₀ D₁ hp hg.1 hw (hA _ s t hn hst)

/-- Conditional reduction only. The hypothesis is the missing lower bound. -/
theorem not_TCS6556_of_v7Root (root : V7Root) : ¬ AtlasA.Stream.TCS6556 := by
  intro h
  obtain ⟨k₀, hno⟩ := official_excludes_hard h
  obtain ⟨k, hk, hx⟩ := root k₀
  exact hno k hk hx

end
end Reach285
