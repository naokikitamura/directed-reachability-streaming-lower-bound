import Reach285.Reweight

/-!
v7 p. 5. With the original active position fixed, relabel the other rows
and columns by Fin d. Each inactive row or column has two fair coordinates
(mark A, and the free bit), and each eligible matrix entry has one fair
coordinate (entry zero). True denotes each of these favourable outcomes.
Additional independent data are irrelevant to these event probabilities.
-/
namespace Reach285.Reweight
noncomputable section

section Fair
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product of the individual fair-bit masses. -/
def fair (ι : Type*) [Fintype ι] (_ : ι → Bool) : ℝ := ∏ _ : ι, (1:ℝ)/2

omit [DecidableEq ι] in
theorem fair_nonneg (w : ι → Bool) : 0 ≤ fair ι w :=
  Finset.prod_nonneg fun _ _ => by norm_num

theorem fair_mean_prod (f : ι → Bool → ℝ) :
    mean (fair ι) (fun w => ∏ i, f i (w i)) = ∏ i, (f i true + f i false)/2 := by
  simp only [mean, fair, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun i b => (1:ℝ)/2 * f i b)]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  ring

theorem fair_mass (ι : Type*) [Fintype ι] [DecidableEq ι] : ∑ w, fair ι w = 1 := by
  have h := fair_mean_prod (fun (_ : ι) (_ : Bool) => (1:ℝ))
  norm_num [mean] at h
  exact h

/-- Indicator of the event that all the specified coordinates are true. -/
def marked (s : Finset ι) (w : ι → Bool) : ℝ :=
  ∏ i, if i ∈ s then (if w i then 1 else 0) else 1

theorem marked_is_indicator (s : Finset ι) (w : ι → Bool) :
    marked s w = if ∀ i ∈ s, w i = true then 1 else 0 := by
  split
  · rename_i h
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i ∈ s
    · simp [hi, h i hi]
    · simp [hi]
  · rename_i h
    push Not at h
    obtain ⟨i, hi, hw⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hw])

theorem marked_union (s t : Finset ι) (w : ι → Bool) :
    marked s w * marked t w = marked (s ∪ t) w := by
  unfold marked
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> cases w i <;> simp [hi,hj]

theorem mean_marked (s : Finset ι) :
    mean (fair ι) (marked s) = ((1:ℝ)/2)^s.card := by
  unfold marked
  rw [fair_mean_prod (fun i b => if i ∈ s then (if b then 1 else 0) else 1)]
  calc
    _ = ∏ i, if i ∈ s then (1:ℝ)/2 else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> norm_num [hi]
    _ = _ := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

end Fair

variable {d : Nat}

abbrev Coord (d : Nat) := (Fin d × Bool) ⊕ (Fin d × Bool) ⊕ Site d

def needed (x : Site d) : Finset (Coord d) :=
  {.inl (x.1,false), .inl (x.1,true), .inr (.inl (x.2,false)), .inr (.inl (x.2,true)),
    .inr (.inr x)}

theorem needed_card (x : Site d) : (needed x).card = 5 := by
  simp [needed, Finset.card_insert_of_notMem]

theorem needed_union_card (x y : Site d) :
    (needed x ∪ needed y).card =
      if x = y then 5 else if x.1 = y.1 ∨ x.2 = y.2 then 8 else 10 := by
  by_cases h : x.1 = y.1
  · by_cases k : x.2 = y.2
    · rw [Prod.ext h k, Finset.union_idempotent, needed_card, if_pos rfl]
    · simp [needed, Finset.insert_union, Finset.singleton_union, Finset.card_insert_of_notMem,
        Prod.ext_iff, h, k, Ne.symm k]
  · by_cases k : x.2 = y.2
    · simp [needed, Finset.insert_union, Finset.singleton_union, Finset.card_insert_of_notMem,
        Prod.ext_iff, h, k, Ne.symm h]
    · simp [needed, Finset.insert_union, Finset.singleton_union, Finset.card_insert_of_notMem,
        Prod.ext_iff, h, k, Ne.symm h, Ne.symm k]

/-- Any larger probability space with these fair coordinate marginals has
the same moments. The remaining coordinates need not be revealed. -/
theorem moments_of_fair {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (bits : Ω → Coord d → Bool)
    (h : ∀ s, mean μ (fun w => marked s (bits w)) = ((1:ℝ)/2)^s.card) :
    Moments μ (fun x w => marked (needed x) (bits w)) := by
  constructor
  · intro x
    rw [h, needed_card]
    norm_num
  · intro x y
    simp only [marked_union]
    rw [h, needed_union_card, joint]
    split_ifs <;> norm_num

/-- Explicit product space, with no moment assumptions. -/
theorem fair_moments (d : Nat) :
    Moments (fair (Coord d)) (fun x => marked (needed (d := d) x)) :=
  moments_of_fair (fun w => w) (fun s => mean_marked s)

/-- All three numerical conclusions on the actual product of the relevant
coordinates, valid even for a single inactive row and column. -/
theorem fair_reweight (d : Nat) (hd : 0 < d) :
    let μ := fair (Coord d)
    let E := fun x => marked (needed (d := d) x)
    mean μ (weight E) = 1 ∧
    mean μ (fun w => (weight E w - 1)^2) = (6*(d:ℝ)+25)/(d:ℝ)^2 ∧
    OutputGap.tv (weighted μ E) μ ≤ Real.sqrt ((6*(d:ℝ)+25)/(d:ℝ)^2) / 2 :=
  ⟨mean_weight hd (fair_moments d), variance_weight hd (fair_mass _) (fair_moments d),
    tv_weighted hd fair_nonneg (fair_mass _) (fair_moments d)⟩

/-- Restore the full G by G matrix (G=d+1) and exclude the active row and
column. Unused random bits in the active slots are deliberately retained. -/
def inactive (h : Site (d+1)) (x : Site d) : Site (d+1) :=
  (h.1.succAbove x.1, h.2.succAbove x.2)

theorem inactive_ne (h : Site (d+1)) (x : Site d) :
    (inactive h x).1 ≠ h.1 ∧ (inactive h x).2 ≠ h.2 :=
  ⟨Fin.succAbove_ne _ _, Fin.succAbove_ne _ _⟩

theorem inactive_unique (h y : Site (d+1)) (hr : y.1 ≠ h.1) (hc : y.2 ≠ h.2) :
    ∃! x, inactive h x = y := by
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hr
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hc
  have he : inactive h (i,j) = y := Prod.ext hi hj
  refine ⟨(i,j), he, fun x hx => ?_⟩
  have hxy := hx.trans he.symm
  simpa only [inactive, Prod.ext_iff, Fin.succAbove_right_inj] using hxy

/-- At an inactive index the first coin chooses A (true) or B (false).
The second coin supplies just the chosen party's bit. -/
def pairBits {G : Nat} (active : Fin G) (coins : Fin G × Bool → Bool) (i : Fin G) :
    Bool × Bool :=
  if i = active then (true, true)
  else if coins (i,false) then (coins (i,true), false) else (false, coins (i,true))

theorem pairBits_ten {G : Nat} (active i : Fin G) (coins : Fin G × Bool → Bool)
    (hi : i ≠ active) :
    pairBits active coins i = (true,false) ↔ coins (i,false) = true ∧ coins (i,true) = true := by
  cases h : coins (i,false) <;> simp [pairBits, hi, h]

/-- Value zero at an unforced matrix location corresponds to a true coin. -/
def matrixBit {G : Nat} (h : Site G) (z : Bool) (w : Coord G → Bool) (y : Site G) : Bool :=
  if y = h then z else !(w (.inr (.inr y)))

def inactiveEvent (h : Site (d+1)) (x : Site d) : (Coord (d+1) → Bool) → ℝ :=
  marked (needed (inactive h x))

/-- These are the actual three tests in v7. Both pairs being 10 forces
both marks to be A, so explicit mark tests would be redundant. -/
theorem inactiveEvent_eq (h : Site (d+1)) (z : Bool) (x : Site d) (w : Coord (d+1) → Bool) :
    let y := inactive h x
    inactiveEvent h x w = if
      pairBits h.1 (fun i => w (.inl i)) y.1 = (true,false) ∧
      pairBits h.2 (fun j => w (.inr (.inl j))) y.2 = (true,false) ∧
      matrixBit h z w y = false then 1 else 0 := by
  obtain ⟨hr, hc⟩ := inactive_ne h x
  have hn : inactive h x ≠ h := fun he => hr (congrArg Prod.fst he)
  dsimp only
  simp [inactiveEvent, marked_is_indicator, needed, pairBits_ten _ _ _ hr, pairBits_ten _ _ _ hc,
    matrixBit, hn, and_assoc]

theorem inactive_moments (h : Site (d+1)) :
    Moments (fair (Coord (d+1))) (inactiveEvent h) := by
  have hm := fair_moments (d+1)
  refine ⟨fun x => hm.first (inactive h x), ?_⟩
  intro x y
  have he : joint (inactive h x) (inactive h y) = joint x y := by
    simp only [joint, inactive, Prod.ext_iff, Fin.succAbove_right_inj]
  exact (hm.second (inactive h x) (inactive h y)).trans he

theorem inactive_reweight (hd : 0 < d) (h : Site (d+1)) :
    let μ := fair (Coord (d+1))
    let E := inactiveEvent h
    mean μ (weight E) = 1 ∧
    mean μ (fun w => (weight E w - 1)^2) = (6*(d:ℝ)+25)/(d:ℝ)^2 ∧
    OutputGap.tv (weighted μ E) μ ≤ Real.sqrt ((6*(d:ℝ)+25)/(d:ℝ)^2) / 2 :=
  ⟨mean_weight hd (inactive_moments h), variance_weight hd (fair_mass _) (inactive_moments h),
    tv_weighted hd fair_nonneg (fair_mass _) (inactive_moments h)⟩

end
end Reach285.Reweight
