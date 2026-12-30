import Reach285.Marginal

/-! v7, pp. 2–4 and 7. A deterministic protocol includes a fixed choice of
public randomness. Private randomness can be part of the two private inputs.
Rectangularity is required on the entire product, including zero-mass inputs.
The consistency predicates can be defined before either local input map is fixed. -/
namespace Reach285
noncomputable section
open OutputGap
attribute [local instance] Classical.propDecidable

variable {α β τ A B : Type*} {P : α → β → τ}

def Rectangular (P : α → β → τ) : Prop :=
  ∀ ⦃x y x' y'⦄, P x y = P x' y' → P x y' = P x y

theorem Rectangular.const (t : τ) : Rectangular (fun (_ : α) (_ : β) => t) :=
  fun _ _ _ _ _ => rfl

theorem Rectangular.precomp (hP : Rectangular P) (f : A → α) (g : B → β) :
    Rectangular (fun x y => P (f x) (g y)) :=
  fun _ _ _ _ h => hP h

theorem Rectangular.swap (hP : Rectangular P) : Rectangular (fun y x => P x y) := by
  intro y x y' x' h
  exact (hP h.symm).trans h.symm

theorem Alternating.rectangular {m n : Nat} (π : Alternating m n) (q : Nat) :
    Rectangular (π.trace q) :=
  fun _ _ _ _ h => Alternating.rectangle h

def addLeft (P : α → β → τ) (a : τ → α → A) (x : α) (y : β) : τ × A :=
  (P x y, a (P x y) x)

def addRight (P : α → β → τ) (b : τ → β → B) (x : α) (y : β) : τ × B :=
  (P x y, b (P x y) y)

theorem Rectangular.addLeft (hP : Rectangular P) (a : τ → α → A) :
    Rectangular (Reach285.addLeft P a) := by
  intro x y x' y' h
  have h₁ : P x y = P x' y' := congrArg Prod.fst h
  unfold Reach285.addLeft
  rw [hP h₁]

theorem Rectangular.addRight (hP : Rectangular P) (b : τ → β → B) :
    Rectangular (Reach285.addRight P b) := by
  intro x y x' y' h
  have h₁ : P x y = P x' y' := congrArg Prod.fst h
  have h₂ : b (P x y) y = b (P x' y') y' := congrArg Prod.snd h
  unfold Reach285.addRight
  rw [hP h₁, h₂, h₁]

def leftOK (P : α → β → τ) (t : τ) (x : α) : Prop := ∃ y, P x y = t
def rightOK (P : α → β → τ) (t : τ) (y : β) : Prop := ∃ x, P x y = t

theorem Rectangular.fiber (hP : Rectangular P) (t : τ) (x : α) (y : β) :
    P x y = t ↔ leftOK P t x ∧ rightOK P t y := by
  constructor
  · intro h
    exact ⟨⟨y,h⟩,⟨x,h⟩⟩
  · rintro ⟨⟨y',hy⟩,⟨x',hx⟩⟩
    exact (hP (hy.trans hx.symm)).trans hy

/-- Weight of the local consistency event for one party. -/
def massOn [Fintype α] (μ : α → ℝ) (E : α → Prop) : ℝ := ∑ x, if E x then μ x else 0

theorem massOn_nonneg [Fintype α] {μ : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (E : α → Prop) :
    0 ≤ massOn μ E := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact hμ i
  · exact le_rfl

theorem sum_massOn_partition [Fintype α] [Fintype A]
    (μ : α → ℝ) (E : α → Prop) (f : α → A) :
    ∑ a, massOn μ (fun x => E x ∧ f x = a) = massOn μ E := by
  unfold massOn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases h : E x <;> simp [h]

variable [Fintype α] [Fintype β]

/-- The pushforward of a product of finite measures by a transcript. -/
def rectLaw (μ : α → ℝ) (ν : β → ℝ) (P : α → β → τ) (t : τ) : ℝ :=
  ∑ x, ∑ y, if P x y = t then μ x * ν y else 0

theorem rectLaw_push [DecidableEq τ] (μ : α → ℝ) (ν : β → ℝ) (P : α → β → τ) :
    rectLaw μ ν P = push (fun z : α × β => P z.1 z.2) (fun z => μ z.1 * ν z.2) := by
  funext t
  rw [push, Finset.sum_filter, Fintype.sum_prod_type]
  unfold rectLaw
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : P x y = t <;> simp [h]

theorem rectLaw_nonneg {μ : α → ℝ} {ν : β → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) (P : α → β → τ) (t : τ) :
    0 ≤ rectLaw μ ν P t := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  split
  · exact mul_nonneg (hμ x) (hν y)
  · exact le_rfl

theorem sum_rectLaw [Fintype τ] (μ : α → ℝ) (ν : β → ℝ) (P : α → β → τ) :
    ∑ t, rectLaw μ ν P t = (∑ x, μ x) * (∑ y, ν y) := by
  unfold rectLaw
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [Finset.sum_comm, Finset.mul_sum]
  simp

theorem rectLaw_normalized [Fintype τ] {μ : α → ℝ} {ν : β → ℝ}
    (hμ : ∑ x, μ x = 1) (hν : ∑ y, ν y = 1) (P : α → β → τ) :
    ∑ t, rectLaw μ ν P t = 1 := by
  rw [sum_rectLaw, hμ, hν, one_mul]

theorem rectLaw_swap (μ : α → ℝ) (ν : β → ℝ) (P : α → β → τ) :
    rectLaw μ ν P = rectLaw ν μ (fun y x => P x y) := by
  funext t
  unfold rectLaw
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem rectLaw_of_iff (μ : α → ℝ) (ν : β → ℝ) {t : τ} (E : α → Prop) (F : β → Prop)
    (he : ∀ x y, P x y = t ↔ E x ∧ F y) :
    rectLaw μ ν P t = massOn μ E * massOn ν F := by
  unfold rectLaw massOn
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : E x <;> by_cases hy : F y <;> simp [he x y,hx,hy]

theorem rectLaw_factor (hP : Rectangular P) (μ : α → ℝ) (ν : β → ℝ) (t : τ) :
    rectLaw μ ν P t = massOn μ (leftOK P t) * massOn ν (rightOK P t) :=
  rectLaw_of_iff μ ν _ _ (hP.fiber t)

omit [Fintype α] [Fintype β] in
/-- The left factor is independent of g and the right factor independent of f.
Here the ambient α and β can even be infinite, e.g. the type of bit lists. -/
theorem rectLaw_precomp_factor [Fintype A] [Fintype B]
    (hP : Rectangular P) (μ : A → ℝ) (ν : B → ℝ) (f : A → α) (g : B → β) (t : τ) :
    rectLaw μ ν (fun x y => P (f x) (g y)) t =
      massOn μ (fun x => leftOK P t (f x)) * massOn ν (fun y => rightOK P t (g y)) :=
  rectLaw_of_iff μ ν _ _ (fun x y => hP.fiber t (f x) (g y))

theorem rectLaw_cross (hP : Rectangular P) (μ₀ μ₁ : α → ℝ) (ν₀ ν₁ : β → ℝ) (t : τ) :
    rectLaw μ₀ ν₀ P t * rectLaw μ₁ ν₁ P t =
      rectLaw μ₁ ν₀ P t * rectLaw μ₀ ν₁ P t := by
  simp only [rectLaw_factor hP]
  ring

/-- The swap of the two diagonal Hellinger affinities in v7, p. 4. -/
theorem rectLaw_sqrt_sum [Fintype τ] (hP : Rectangular P)
    (μ₀ μ₁ : α → ℝ) (ν₀ ν₁ : β → ℝ) :
    ∑ t, Real.sqrt (rectLaw μ₀ ν₀ P t * rectLaw μ₁ ν₁ P t) =
    ∑ t, Real.sqrt (rectLaw μ₁ ν₀ P t * rectLaw μ₀ ν₁ P t) := by
  simp only [rectLaw_cross hP μ₀ μ₁ ν₀ ν₁]

/-- Bob replies using only the preceding transcript and his own data. -/
theorem rectLaw_addRight (hP : Rectangular P) (μ : α → ℝ) (ν : β → ℝ)
    (b : τ → β → B) (t : τ) (k : B) :
    rectLaw μ ν (addRight P b) (t,k) =
      massOn μ (leftOK P t) * massOn ν (fun y => rightOK P t y ∧ b t y = k) := by
  apply rectLaw_of_iff
  intro x y
  rw [addRight, Prod.mk.injEq, ← and_assoc, ← hP.fiber t x y]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,h⟩

variable [Fintype τ]

/-- If the two experiments share Bob's law, appending his local message
preserves TV exactly. Summing absolute differences within a fiber includes
the case where that fiber has zero mass in either or both experiments. -/
theorem tv_rectLaw_addRight [Fintype B] (hP : Rectangular P) (μ₀ μ₁ : α → ℝ)
    {ν : β → ℝ} (hν : ∀ y, 0 ≤ ν y) (b : τ → β → B) :
    tv (rectLaw μ₀ ν (addRight P b)) (rectLaw μ₁ ν (addRight P b)) =
      tv (rectLaw μ₀ ν P) (rectLaw μ₁ ν P) := by
  unfold tv
  rw [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [rectLaw_addRight hP, rectLaw_factor hP, ← sub_mul, abs_mul,
    abs_of_nonneg (massOn_nonneg hν _), ← Finset.mul_sum]
  rw [sum_massOn_partition ν (rightOK P t) (b t)]

/-- The symmetric statement used when comparing P₁₀ and P₁₁ on p. 4. -/
theorem tv_rectLaw_addLeft [Fintype A] (hP : Rectangular P)
    {μ : α → ℝ} (hμ : ∀ x, 0 ≤ μ x) (ν₀ ν₁ : β → ℝ) (a : τ → α → A) :
    tv (rectLaw μ ν₀ (addLeft P a)) (rectLaw μ ν₁ (addLeft P a)) =
      tv (rectLaw μ ν₀ P) (rectLaw μ ν₁ P) := by
  rw [rectLaw_swap μ ν₀ (addLeft P a), rectLaw_swap μ ν₁ (addLeft P a),
    rectLaw_swap μ ν₀ P, rectLaw_swap μ ν₁ P]
  exact tv_rectLaw_addRight hP.swap ν₀ ν₁ hμ a

/-- v7, p. 3: neither sender sees the other's last message. Bob uses P
alone even though his message is written last in the transcript. -/
theorem tv_rectLaw_simultaneous [Fintype A] [Fintype B]
    (hP : Rectangular P) (μ₀ μ₁ : α → ℝ) {ν : β → ℝ} (hν : ∀ y, 0 ≤ ν y)
    (a : τ → α → A) (b : τ → β → B) :
    let full := fun x y => ((P x y, a (P x y) x), b (P x y) y)
    tv (rectLaw μ₀ ν full) (rectLaw μ₁ ν full) =
      tv (rectLaw μ₀ ν (addLeft P a)) (rectLaw μ₁ ν (addLeft P a)) :=
  tv_rectLaw_addRight (hP.addLeft a) μ₀ μ₁ hν (fun u => b u.1)

end
end Reach285
