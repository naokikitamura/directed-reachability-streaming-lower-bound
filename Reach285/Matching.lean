import Reach285.Independent
import Reach285.Switch
import Reach285.Move
import Mathlib.Algebra.Group.Fin.Basic

/-! v7, p. 4, (1a). A configuration has d fair row bits and d fair column
bits. Pair i,j probes exactly the i-th row and j-th column. All other
coordinates remain random, also when i and j differ. -/
namespace Reach285.Matching
noncomputable section
open TwoSite Independent

variable {d : Nat} {Y : Type}

/-- The two arrays are stored side by side. Pairing equal indices in the
storage format does not impose that pairing on a probe. -/
abbrev Config (d : Nat) := Fin d → Pair

def prior (d : Nat) : Config d → ℝ :=
  prodMass (A := fun _ : Fin d => Pair) (fun _ => unif)

theorem prior_law (d : Nat) : IsLaw (prior d) :=
  ⟨prodMass_nonneg _ (fun _ => unif_law.nonneg), prodMass_sum _ (fun _ => unif_law.mass)⟩

def probe (i j : Fin d) (x : Config d) : Pair := ((x i).1, (x j).2)

def put (i j : Fin d) (u : Pair) (x : Config d) : Config d := fun h =>
  (if h = i then u.1 else (x h).1, if h = j then u.2 else (x h).2)

theorem probe_put (i j : Fin d) (u : Pair) (x : Config d) : probe i j (put i j u x) = u := by
  simp [probe,put]

theorem put_restore (i j : Fin d) (u : Pair) (x : Config d) :
    put i j (probe i j x) (put i j u x) = x := by
  funext h
  apply Prod.ext
  · by_cases hi : h = i <;> simp [put,probe,hi]
  · by_cases hj : h = j <;> simp [put,probe,hj]

/-- Exchange the probed pair with a fresh auxiliary pair. -/
def exchange (i j : Fin d) : Equiv.Perm (Pair × Config d) where
  toFun w := (probe i j w.2, put i j w.1 w.2)
  invFun w := (probe i j w.2, put i j w.1 w.2)
  left_inv _ := Prod.ext (probe_put ..) (put_restore ..)
  right_inv _ := Prod.ext (probe_put ..) (put_restore ..)

/-- Averaging a test after replacing a probe by an independent uniform pair
gives exactly the original average. This also applies to mark arrays. -/
theorem resample_pair (i j : Fin d) (f : Config d → ℝ) :
    ∑ u, unif u * (∑ x, prior d x * f (put i j u x)) = ∑ x, prior d x * f x := by
  have he := Equiv.sum_comp (exchange i j)
    (fun w : Pair × Config d => unif w.1 * (prior d w.2 * f w.2))
  change (∑ w : Pair × Config d, unif w.1 * (prior d w.2 * f (put i j w.1 w.2))) = _ at he
  conv_lhs at he => rw [Fintype.sum_prod_type]
  conv_rhs at he => rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum] at he
  rw [he, ← Finset.sum_mul, unif_law.mass, one_mul]

/-- The exact channel given the two private bits. Sampling the whole vector
and overwriting two bits avoids conditioning on the other realized bits. -/
def pairChannel (K : Config d → Y → ℝ) (i j : Fin d) (u : Pair) : Y → ℝ :=
  mixture (prior d) (fun x => K (put i j u x))

theorem pairChannel_law [Fintype Y] {K : Config d → Y → ℝ}
    (hK : ∀ x, IsLaw (K x)) (i j : Fin d) (u : Pair) :
    IsLaw (pairChannel K i j u) :=
  (prior_law d).mix (fun _ => hK _)

theorem pairChannel_joint (K : Config d → Y → ℝ) (i j : Fin d) (u : Pair) (y : Y) :
    unif u * pairChannel K i j u y =
      ∑ x ∈ Finset.univ.filter (fun x => probe i j x = u), prior d x * K x y := by
  have he := resample_pair i j (fun x => if probe i j x = u then K x y else 0)
  rw [Finset.sum_filter]
  simp only [probe_put, mul_ite_zero, ← Finset.ite_sum_zero, Fintype.sum_ite_eq'] at he
  exact he

section Cyclic
variable [NeZero d]

/-- The k-th perfect matching puts column i+k opposite row i. The direction
of the equivalence reconstructs the physical arrays from matched pairs. -/
def unpack (k : Fin d) : Equiv.Perm (Config d) where
  toFun x i := ((x i).1, (x (i-k)).2)
  invFun x i := ((x i).1, (x (i+k)).2)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem probe_unpack (k i : Fin d) (x : Config d) :
    probe i (i+k) (unpack k x) = x i := by
  simp [probe, unpack]

theorem pairChannel_coord (K : Config d → Y → ℝ) (k i : Fin d) :
    pairChannel K i (i+k) =
      coordLaw (A := fun _ : Fin d => Pair) (fun _ => unif) (fun x => K (unpack k x)) i := by
  funext u y
  apply mul_left_cancel₀ (show unif u ≠ 0 by norm_num [unif])
  rw [pairChannel_joint, coordLaw_mul (A := fun _ : Fin d => Pair) (fun _ => unif)
    (fun x => K (unpack k x)) i u y, marg, Finset.sum_filter, Finset.sum_filter]
  rw [← Equiv.sum_comp (unpack k)
    (fun x => if probe i (i+k) x = u then prior d x * K x y else 0)]
  simp only [probe_unpack]
  rfl

theorem mixture_unpack (K : Config d → Y → ℝ) (k : Fin d) :
    mixture (prior d) (fun x => K (unpack k x)) = mixture (prior d) K := by
  funext y
  exact Equiv.sum_comp (unpack k) (fun x => prior d x * K x y)

variable [Fintype Y]

theorem infoBits_unpack (K : Config d → Y → ℝ) (k : Fin d) :
    infoBits (prior d) (fun x => K (unpack k x)) = infoBits (prior d) K := by
  rw [infoBits, infoBits, mixture_unpack]
  exact Equiv.sum_comp (unpack k) (fun x => prior d x * klBits (K x) (mixture (prior d) K))

theorem matching_bound (K : Config d → Y → ℝ) (hK : ∀ x y, 0 ≤ K x y) (k : Fin d) :
    ∑ i, infoBits unif (pairChannel K i (i+k)) ≤ infoBits (prior d) K := by
  simp only [pairChannel_coord]
  exact (sum_infoBits_le (A := fun _ : Fin d => Pair) (fun _ => unif)
    (fun x => K (unpack k x)) (fun _ => unif_law.nonneg) (fun _ => hK _)).trans_eq
      (infoBits_unpack K k)

theorem sum_offsets (f : Fin d → Fin d → ℝ) :
    ∑ i, ∑ j, f i j = ∑ k, ∑ i, f i (i+k) := by
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Equiv.sum_comp (Equiv.addLeft i) (f i)).symm

end Cyclic

variable [Fintype Y]

/-- Equation (1a) before normalizing. The stochastic kernel is common to
all d² probes. This inequality only requires its pointwise nonnegativity. -/
theorem sum_pair_info (hd : 0 < d) (K : Config d → Y → ℝ) (hK : ∀ x y, 0 ≤ K x y) :
    ∑ i, ∑ j, infoBits unif (pairChannel K i j) ≤ d * infoBits (prior d) K := by
  let _ : NeZero d := ⟨hd.ne'⟩
  rw [sum_offsets]
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun k _ => matching_bound K hK k)

variable {Θ : Type} [Fintype Θ]

/-- External conditions can include the active location, public seed, matrix,
and mark vector. Different probes are averaged under the same context law. -/
theorem sum_cond_pair_info (hd : 0 < d) (ν : Θ → ℝ) (K : Θ → Config d → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hK : ∀ t x y, 0 ≤ K t x y) :
    ∑ i, ∑ j, condInfoBits ν (fun _ => unif) (fun t => pairChannel (K t) i j) ≤
      d * condInfoBits ν (fun _ => prior d) K := by
  unfold condInfoBits
  simp only [Finset.sum_comm (f := fun j t => ν t * infoBits unif (pairChannel (K t) _ j))]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro t _
  simp only [← Finset.mul_sum]
  rw [mul_left_comm (d:ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_pair_info hd _ (hK t)) (hν t)

/-- Explicit division by d² in the uniform pair average of (1a). -/
theorem average_cond_pair_info (hd : 0 < d) (ν : Θ → ℝ) (K : Θ → Config d → Y → ℝ)
    (hν : ∀ t, 0 ≤ ν t) (hK : ∀ t x y, 0 ≤ K t x y) {L : ℝ}
    (hL : condInfoBits ν (fun _ => prior d) K ≤ L) :
    (∑ i, ∑ j, condInfoBits ν (fun _ => unif) (fun t => pairChannel (K t) i j)) /
      (d:ℝ)^2 ≤ L/d := by
  apply (div_le_iff₀ (by positivity : 0 < (d:ℝ)^2)).mpr
  exact (sum_cond_pair_info hd ν K hν hK).trans
    ((mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (d:ℝ))).trans_eq (by field_simp))

section Marked

/-- Select the coordinates from v at Alice marks, and from w at Bob marks. -/
def splice (m v w : Config d) : Config d := fun i =>
  (if (m i).1 then (v i).1 else (w i).1, if (m i).2 then (v i).2 else (w i).2)

def alice (m x : Config d) : Config d :=
  fun h => ((m h).1 && (x h).1, (m h).2 && (x h).2)

def bob (m x : Config d) : Config d :=
  fun h => (!(m h).1 && (x h).1, !(m h).2 && (x h).2)

theorem splice_twice (m v w : Config d) : splice m (splice m v w) (splice m w v) = v := by
  funext h
  cases h₁ : (m h).1 <;> cases h₂ : (m h).2 <;> simp [splice,h₁,h₂]

def spliceEquiv (m : Config d) : Equiv.Perm (Config d × Config d) where
  toFun z := (splice m z.1 z.2, splice m z.2 z.1)
  invFun z := (splice m z.1 z.2, splice m z.2 z.1)
  left_inv _ := Prod.ext (splice_twice ..) (splice_twice ..)
  right_inv _ := Prod.ext (splice_twice ..) (splice_twice ..)

theorem alice_splice (m v w : Config d) : alice m (splice m v w) = alice m v := by
  funext h
  cases h₁ : (m h).1 <;> cases h₂ : (m h).2 <;> simp [alice,splice,h₁,h₂]

theorem bob_splice (m v w : Config d) : bob m (splice m v w) = bob m w := by
  funext h
  cases h₁ : (m h).1 <;> cases h₂ : (m h).2 <;> simp [bob,splice,h₁,h₂]

/-- Although the same vector supplies the free bits, its contributions to
the two parties are independent once the marks have been fixed. -/
theorem marked_independent (m : Config d) (f g : Config d → ℝ) :
    ∑ x, prior d x * (f (alice m x) * g (bob m x)) =
      (∑ v, prior d v * f (alice m v)) * (∑ w, prior d w * g (bob m w)) := by
  have he := Equiv.sum_comp (spliceEquiv m) (fun z : Config d × Config d =>
    prior d z.1 * f (alice m z.1) * (prior d z.2 * g (bob m z.1)))
  change (∑ z : Config d × Config d, prior d z.1 * f (alice m (splice m z.1 z.2)) *
    (prior d z.2 * g (bob m (splice m z.1 z.2)))) = _ at he
  simp only [Fintype.sum_prod_type, alice_splice, bob_splice] at he
  conv_rhs => rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  rw [he]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, (prior_law d).mass, one_mul, mul_assoc]

theorem alice_put (m x : Config d) (i j : Fin d) (σ u : Pair) :
    alice (put i j σ m) (put i j u x) = put i j (σ.1 && u.1, σ.2 && u.2) (alice m x) := by
  funext h
  apply Prod.ext
  · by_cases hi : h = i <;> simp [put,alice,hi]
  · by_cases hj : h = j <;> simp [put,alice,hj]

theorem bob_put (m x : Config d) (i j : Fin d) (σ u : Pair) :
    bob (put i j σ m) (put i j u x) = put i j (!σ.1 && u.1, !σ.2 && u.2) (bob m x) := by
  funext h
  apply Prod.ext
  · by_cases hi : h = i <;> simp [put,bob,hi]
  · by_cases hj : h = j <;> simp [put,bob,hj]

variable {X Z : Type} [Fintype X] [Fintype Z]

theorem massOn_mixture (K : Config d → X → ℝ) (E : X → Prop) :
    massOn (mixture (prior d) K) E = ∑ x, prior d x * massOn (K x) E := by
  unfold mixture massOn
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases he : E v <;> simp [he]

/-- The private kernels may include all private coins and the fixed data.
They receive only the party's own visible vector, without the marks. -/
def experiment (f : Config d → X → ℝ) (g : Config d → Z → ℝ) (P : X → Z → Y)
    (m x : Config d) : Y → ℝ := rectLaw (f (alice m x)) (g (bob m x)) P

def leftPair (f : Config d → X → ℝ) (m : Config d) (i j : Fin d) (u : Pair) : X → ℝ :=
  mixture (prior d) (fun x => f (put i j u (alice m x)))

def rightPair (g : Config d → Z → ℝ) (m : Config d) (i j : Fin d) (u : Pair) : Z → ℝ :=
  mixture (prior d) (fun x => g (put i j u (bob m x)))

variable {P : X → Z → Y} {f : Config d → X → ℝ} {g : Config d → Z → ℝ}

omit [Fintype Y] in
/-- The conditional channel in the matching proof is exactly the one used
by the two-site switch. In particular the new marks only select the fair
bits' owners, not an extra condition on the private kernels. -/
theorem pairChannel_switch (hP : Rectangular P) (f : Config d → X → ℝ)
    (g : Config d → Z → ℝ) (m : Config d) (i j : Fin d) (σ : Pair) :
    pairChannel (experiment f g P (put i j σ m)) i j =
      channel (leftPair f m i j) (rightPair g m i j) P σ := by
  funext u y
  rw [pairChannel, mixture, channel]
  simp only [experiment, alice_put, bob_put, rectLaw_factor hP, leftPair, rightPair,
    massOn_mixture]
  exact marked_independent m
    (fun x => massOn (f (put i j (σ.1 && u.1, σ.2 && u.2) x)) (leftOK P y))
    (fun x => massOn (g (put i j (!σ.1 && u.1, !σ.2 && u.2) x)) (rightOK P y))

theorem cost_eq_cond (hP : Rectangular P) (f : Config d → X → ℝ)
    (g : Config d → Z → ℝ) (i j : Fin d) :
    ∑ m, prior d m * cost (leftPair f m i j) (rightPair g m i j) P =
      condInfoBits (prior d) (fun _ => unif) (fun m => pairChannel (experiment f g P m) i j) := by
  rw [condInfoBits, ← resample_pair i j (fun m =>
    infoBits unif (pairChannel (experiment f g P m) i j))]
  simp only [pairChannel_switch hP, cost, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun m _ => ?_
  exact mul_left_comm ..

/-- The actual marks and bits of the two-site cost satisfy (1a) with the
same prefix experiment. No consistency hypothesis on pair channels. -/
theorem sum_switch_cost (hd : 0 < d) (hf : ∀ x, IsLaw (f x)) (hg : ∀ x, IsLaw (g x))
    (hP : Rectangular P) :
    ∑ i, ∑ j, ∑ m, prior d m * cost (leftPair f m i j) (rightPair g m i j) P ≤
      d * condInfoBits (prior d) (fun _ => prior d) (experiment f g P) := by
  simp only [cost_eq_cond hP]
  exact sum_cond_pair_info hd (prior d) _ (prior_law d).nonneg
    (fun _ _ => ((hf _).rect (hg _) P).nonneg)

/-- Averaging over the remaining external conditions, with the actual
matrix and public seed among those conditions when appropriate. -/
theorem average_switch_cost (hd : 0 < d) (ν : Θ → ℝ)
    (f : Θ → Config d → X → ℝ) (g : Θ → Config d → Z → ℝ) (P : Θ → X → Z → Y)
    (hν : ∀ t, 0 ≤ ν t) (hf : ∀ t x, IsLaw (f t x)) (hg : ∀ t x, IsLaw (g t x))
    (hP : ∀ t, Rectangular (P t)) {L : ℝ}
    (hL : ∑ t, ν t * condInfoBits (prior d) (fun _ => prior d) (experiment (f t) (g t) (P t)) ≤ L) :
    (∑ t, ν t * (∑ i, ∑ j, ∑ m, prior d m *
      cost (leftPair (f t) m i j) (rightPair (g t) m i j) (P t))) / (d:ℝ)^2 ≤ L/d := by
  apply (div_le_iff₀ (by positivity : 0 < (d:ℝ)^2)).mpr
  rw [show L/d*(d:ℝ)^2 = d*L by field_simp]
  apply le_trans _ (mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (d:ℝ)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sum_switch_cost hd (hf t) (hg t) (hP t)) (hν t)

/-- The averaging space for the switch is a context, two independently
chosen inactive indices, and independent marks. -/
abbrev Trial (Θ : Type) (d : Nat) := Θ × Fin d × Fin d × Config d

def trialLaw (d : Nat) (ν : Θ → ℝ) (r : Trial Θ d) : ℝ :=
  ν r.1 * prior d r.2.2.2 / (d:ℝ)^2

theorem trialLaw_isLaw (hd : 0 < d) {ν : Θ → ℝ} (hν : IsLaw ν) :
    IsLaw (trialLaw d ν) := by
  constructor
  · intro r
    exact div_nonneg (mul_nonneg (hν.nonneg r.1) ((prior_law d).nonneg _)) (sq_nonneg _)
  · simp only [trialLaw, Fintype.sum_prod_type, ← Finset.sum_div, ← Finset.mul_sum,
      (prior_law d).mass, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, hν.mass]
    field_simp

def switchCost (f : Θ → Config d → X → ℝ) (g : Θ → Config d → Z → ℝ) (P : Θ → X → Z → Y)
    (r : Trial Θ d) : ℝ :=
  let (t,i,j,m) := r
  cost (leftPair (f t) m i j) (rightPair (g t) m i j) (P t)

theorem trial_cost (hd : 0 < d) {ν : Θ → ℝ}
    {f : Θ → Config d → X → ℝ} {g : Θ → Config d → Z → ℝ} {P : Θ → X → Z → Y}
    (hν : IsLaw ν) (hf : ∀ t x, IsLaw (f t x)) (hg : ∀ t x, IsLaw (g t x))
    (hP : ∀ t, Rectangular (P t)) {L : ℝ}
    (hL : ∑ t, ν t * condInfoBits (prior d) (fun _ => prior d) (experiment (f t) (g t) (P t)) ≤ L) :
    ∑ r, trialLaw d ν r * switchCost f g P r ≤ L/d := by
  simp only [trialLaw, switchCost, Fintype.sum_prod_type, div_mul_eq_mul_div, mul_assoc,
    ← Finset.sum_div, ← Finset.mul_sum]
  exact average_switch_cost hd ν f g P hν.nonneg hf hg hP hL

variable {A : Type} [Fintype A]

/-- Compare the two tested positions set simultaneously to 10 or to 11.
The transcript includes Alice's final message. -/
def switchGap (f : Θ → Config d → X → ℝ) (g : Θ → Config d → Z → ℝ) (P : Θ → X → Z → Y)
    (a : Θ → Y → X → A) (r : Trial Θ d) : ℝ :=
  let (t,i,j,m) := r
  let μ := leftPair (f t) m i j (true,true)
  let ξ := rightPair (g t) m i j
  let T := addLeft (P t) (a t)
  OutputGap.tv (rectLaw μ (ξ (false,false)) T) (rectLaw μ (ξ (true,true)) T)

omit [Fintype Θ] in
theorem switchGap_sq {f : Θ → Config d → X → ℝ} {g : Θ → Config d → Z → ℝ}
    {P : Θ → X → Z → Y}
    (hf : ∀ t x, IsLaw (f t x)) (hg : ∀ t x, IsLaw (g t x))
    (hP : ∀ t, Rectangular (P t)) (a : Θ → Y → X → A) (r : Trial Θ d) :
    (switchGap f g P a r)^2 ≤ 160 * Real.log 2 * switchCost f g P r := by
  obtain ⟨t,i,j,m⟩ := r
  have hl : ∀ u, IsLaw (leftPair (f t) m i j u) := fun _ =>
    (prior_law d).mix fun _ => hf t _
  have hr : ∀ u, IsLaw (rightPair (g t) m i j u) := fun _ =>
    (prior_law d).mix fun _ => hg t _
  simp only [switchGap, switchCost, tv_rectLaw_addLeft (hP t) (hl _).nonneg]
  exact switch_information_sq hl hr (hP t)

/-- Apply (1a) and (1b) jointly. A density at most 2 allows the additional
conditioning on a fair matrix entry from p. 5. Only the original experiment
must obey the information bound. -/
theorem average_switch_gap (hd : 0 < d) {ν : Θ → ℝ} {ρ : Trial Θ d → ℝ}
    {f : Θ → Config d → X → ℝ} {g : Θ → Config d → Z → ℝ} {P : Θ → X → Z → Y}
    (hν : IsLaw ν) (hρ : IsLaw ρ) (hdom : ∀ r, ρ r ≤ 2 * trialLaw d ν r)
    (hf : ∀ t x, IsLaw (f t x)) (hg : ∀ t x, IsLaw (g t x))
    (hP : ∀ t, Rectangular (P t)) (a : Θ → Y → X → A) {L : ℝ}
    (hL : ∑ t, ν t * condInfoBits (prior d) (fun _ => prior d) (experiment (f t) (g t) (P t)) ≤ L) :
    ∑ r, ρ r * switchGap f g P a r ≤ Real.sqrt (320 * Real.log 2 * L / d) := by
  rw [show 320 * Real.log 2 * L / d = 160 * Real.log 2 * (2 * (L/d)) by ring]
  exact average_cost (trialLaw_isLaw hd hν) hρ (by norm_num)
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
    hdom (switchGap_sq hf hg hP a) (trial_cost hd hν hf hg hP hL)

end Marked

section Matrix
variable {M U : Type} [Fintype M] [Fintype U]

/-- Condition on the auxiliary matrix M. The upper bound treats the matrix
as part of the private data, and does not charge its entropy. The matrix
law can depend on the original context t but not on the inactive marks. -/
theorem condition_matrix_le {ν : Θ → ℝ} {ξ : Θ → M → ℝ}
    (hν : IsLaw ν) (hξ : ∀ t, IsLaw (ξ t))
    (K : Θ × M → Config d → Config d → Y → ℝ)
    (hK : ∀ t m x, IsLaw (K t m x)) :
    ∑ t : Θ × M, (ν t.1 * ξ t.1 t.2) * condInfoBits (prior d) (fun _ => prior d) (K t) ≤
      ∑ t, ν t * condInfoBits (prior d)
        (fun _ (z : M × Config d) => ξ t z.1 * prior d z.2)
        (fun m z => K (t,z.1) m z.2) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hν.nonneg t)
  unfold condInfoBits
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ => ?_
  simp only [mul_left_comm (ξ t _) (prior d m), ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ ((prior_law d).nonneg m)
  exact condInfoBits_le_joint (ξ t) (fun _ => prior d) (fun v => K (t,v) m)
    (hξ t).nonneg (hξ t).mass (fun _ => (prior_law d).nonneg) (fun _ => (prior_law d).mass)
    (fun _ x => (hK _ m x).nonneg) (fun _ x => (hK _ m x).mass)

omit [Fintype Y] in
theorem push_expect [DecidableEq U] (g : M → U) (μ : M → ℝ) (f : U → ℝ) :
    ∑ u, OutputGap.push g μ u * f u = ∑ x, μ x * f (g x) := by
  rw [← Finset.sum_fiberwise Finset.univ g (fun x => μ x * f (g x))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [OutputGap.push, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

/-- The global experiment may be represented by many independent coins
encoding the same private input. If the transcript only uses this input,
the information is unchanged by pushing forward. -/
theorem infoBits_push [DecidableEq U] (g : M → U) (μ : M → ℝ) (K : U → Y → ℝ) :
    infoBits (OutputGap.push g μ) K = infoBits μ (fun x => K (g x)) := by
  have hm : mixture (OutputGap.push g μ) K = mixture μ (fun x => K (g x)) := by
    funext y
    exact push_expect g μ (fun u => K u y)
  rw [infoBits, infoBits, hm]
  exact push_expect g μ _

theorem condition_matrix_raw [DecidableEq U] {ν : Θ → ℝ} {ξ : Θ → M → ℝ}
    (hν : IsLaw ν) (hξ : ∀ t, IsLaw (ξ t))
    (g : Θ → Config d → M × Config d → U)
    (K : Θ → Config d → U → Y → ℝ) (hK : ∀ t m u, IsLaw (K t m u)) :
    ∑ t : Θ × M, (ν t.1 * ξ t.1 t.2) * condInfoBits (prior d) (fun _ => prior d)
      (fun m x => K t.1 m (g t.1 m (t.2,x))) ≤
      ∑ t, ν t * condInfoBits (prior d)
        (fun m => OutputGap.push (g t m) (fun z => ξ t z.1 * prior d z.2)) (K t) := by
  simp only [condInfoBits, infoBits_push]
  exact condition_matrix_le hν hξ (fun t m x => K t.1 m (g t.1 m (t.2,x)))
    (fun _ _ _ => hK _ _ _)

end Matrix
end
end Reach285.Matching
