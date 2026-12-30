import Reach285.ChangeSampling

/-! Exact probability law of the extended protocol. The entire corrected
history is an encoding of (old prefix, decision, parent history, codes). -/
namespace Reach285
noncomputable section
open OutputGap Independent ChildProduct ChildSampling Correction ChangeProtocol ChangeSampling

namespace ChangeLaw
set_option synthInstance.maxSize 2048
variable {R X Z P C A B : Type}
  [Fintype X] [Fintype Z] [Fintype P] [Fintype C] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq A] [DecidableEq B]

abbrev Record (N c n : Nat) (P C A B : Type) :=
  History P C A B c × Bool × History P C A B (c+n) × (Code N × Code N)

def codes (N : Nat) {T : Type} (p : X → Z → T) (hp : Rectangular p)
    (μ μ' : X → ℝ) (ν ν' : Z → ℝ) (t : T) : Code N × Code N :=
  (encode N (localRatio μ μ' ((hp.split).left t)),
   encode N (localRatio ν ν' ((hp.split).right t)))

def recView {N c n : Nat} (π : Rounds R X Z P C A B) (pad : C × A × B) (r : R)
    (v : History P C A B c × Journal N × X × Z) : Record N c n P C A B :=
  (v.1,v.2.1.2.2,resume π pad r v.2.2.1 v.2.2.2 v.2.1.2.2 v.1 n,(v.2.1.1,v.2.1.2.1))

def encodeRecord {N c n : Nat} (v : Record N c n P C A B) :
    History P (Journal N × C) A B (c+n) :=
  liftHistory c (v.2.2.2.1,v.2.2.2.2,v.2.1) v.2.2.1

def decodeRecord {N c n : Nat} (pad : C × A × B)
    (v : History P (Journal N × C) A B (c+n)) : Record N c n P C A B :=
  (takePrefix c pad (strip v),(kept c v).2.2,strip v,((kept c v).1,(kept c v).2.1))

omit [Fintype X] [Fintype Z] [Fintype P] [Fintype C] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq A] [DecidableEq B] in
theorem decode_view {N c n : Nat} (hn : 0 < n) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) (v : History P C A B c × Journal N × X × Z) :
    decodeRecord pad (encodeRecord (recView (n := n) π pad r v)) = recView π pad r v := by
  simp only [decodeRecord,encodeRecord,recView,strip_lift,kept_lift _ _ _ (by omega : c < c+n),
    resume_prefix]

/-- Explicit law of the corrected record at one fixed central input
and public context. Old prefix and both codes are retained. -/
def recordMass (N c n : Nat) (π : Rounds R X Z P C A B) (pad : C × A × B) (r : R)
    (μ μ' : X → ℝ) (ν ν' : Z → ℝ) (v : Record N c n P C A B) : ℝ :=
  let p := π.trace c r
  let d := (π.prefix_rect c r).split
  let j := codes N p (π.prefix_rect c r) μ μ' ν ν' v.1
  rectLaw μ' ν' p v.1 *
    (coinLaw N j v.2.1 *
      (rectLaw (resample μ (d.left v.1)) (resample ν (d.right v.1))
        (fun a b => resume π pad r a b v.2.1 v.1 n) v.2.2.1 *
          (if v.2.2.2 = j then 1 else 0)))

/-- Integrate the independent private tables, retaining only the actual
record (the journal's two codewords are determined by the old prefix
and the two fixed raw inputs). -/
theorem record_expect (N c n : Nat) (π : Rounds R X Z P C A B) (pad : C × A × B) (r : R)
    {μ μ' : X → ℝ} {ν ν' : Z → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (f : Record N c n P C A B → ℝ) :
    (∑ v, rectLaw (push (leftDecode N (π.prefix_rect c r).split μ μ') (leftMass N (π.prefix_rect c r).split μ μ'))
      (push (rightDecode N (π.prefix_rect c r).split ν ν') (rightMass (π.prefix_rect c r).split ν ν'))
      (view (π.trace c r)) v * f (recView π pad r v)) =
    ∑ v, recordMass N c n π pad r μ μ' ν ν' v * f v := by
  rw [view_expect (π.prefix_rect c r).split hμ hν]
  simp only [recordMass,recView,Fintype.sum_prod_type (α₁ := History P C A B c)
      (α₂ := Bool × History P C A B (c+n) × (Code N × Code N)),
    Fintype.sum_prod_type (α₁ := Bool) (α₂ := History P C A B (c+n) × (Code N × Code N)),
    Fintype.sum_prod_type (α₁ := History P C A B (c+n)) (α₂ := Code N × Code N)]
  refine Finset.sum_congr rfl fun t _ => ?_
  let d := (π.prefix_rect c r).split
  let j := codes N (π.trace c r) (π.prefix_rect c r) μ μ' ν ν' t
  let p := rectLaw μ' ν' (π.trace c r) t
  change p * (∑ a, resample μ (d.left t) a * ∑ k : Bool, coinLaw N j k *
      ∑ b, resample ν (d.right t) b * f (t,k,resume π pad r a b k t n,j)) =
    ∑ k : Bool, ∑ h : History P C A B (c+n), ∑ jj : Code N × Code N,
      p * (coinLaw N j k * (rectLaw (resample μ (d.left t)) (resample ν (d.right t))
        (fun a b => resume π pad r a b k t n) h * (if jj = j then 1 else 0))) * f (t,k,h,jj)
  have hs (k : Bool) (h : History P C A B (c+n)) :
      (∑ jj : Code N × Code N,
        p * (coinLaw N j k * (rectLaw (resample μ (d.left t)) (resample ν (d.right t))
          (fun a b => resume π pad r a b k t n) h * (if jj = j then 1 else 0))) * f (t,k,h,jj)) =
      p * (coinLaw N j k * rectLaw (resample μ (d.left t)) (resample ν (d.right t))
        (fun a b => resume π pad r a b k t n) h) * f (t,k,h,j) := by
    simp only [mul_ite,mul_zero,mul_one]
    rw [show (∑ jj : Code N × Code N,
      (if jj = j then p * (coinLaw N j k * rectLaw (resample μ (d.left t)) (resample ν (d.right t))
        (fun a b => resume π pad r a b k t n) h) else 0) * f (t,k,h,jj)) =
      ∑ jj : Code N × Code N, if jj = j then
        p * (coinLaw N j k * rectLaw (resample μ (d.left t)) (resample ν (d.right t))
        (fun a b => resume π pad r a b k t n) h) * f (t,k,h,jj) else 0 by
        refine Finset.sum_congr rfl fun jj _ => ?_
        split <;> simp]
    simp
  simp_rw [hs]
  simp only [mul_assoc,← Finset.mul_sum]
  apply congrArg (p * ·)
  conv_lhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [mul_left_comm (resample μ (d.left t) _) (coinLaw N j k)]
  simp only [← Finset.mul_sum]
  apply congrArg (coinLaw N j k * ·)
  exact (rect_expect _ _ _ (fun h => f (t,k,h,j))).symm

/-- The old-prefix and new-state tables are not communicated; the actual
short-block protocol has exactly the explicit record law after decoding. -/
theorem actual_expect {N c n : Nat} (hn : 0 < n) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν)
    (f : History P (Journal N × C) A B (c+n) → ℝ) :
    (∑ y, rectLaw (push (leftDecode N (π.prefix_rect c r).split μ μ') (leftMass N (π.prefix_rect c r).split μ μ'))
      (push (rightDecode N (π.prefix_rect c r).split ν ν') (rightMass (π.prefix_rect c r).split ν ν'))
      ((rounds N c π pad).trace (c+n) r) y * f y) =
    ∑ v : Record N c n P C A B, recordMass N c n π pad r μ μ' ν ν' v * f (encodeRecord v) := by
  rw [← record_expect N c n π pad r hμ hν (fun v => f (encodeRecord v))]
  rw [rect_expect,rect_expect]
  refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  refine Finset.sum_congr rfl fun z _ => congrArg (_ * ·) ?_
  apply congrArg f
  rw [trace_late N c π pad n hn r x z]
  rfl

omit [Fintype P] [Fintype C] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq A] [DecidableEq B] in
/-- Zero-probability fibers are supported by the total posterior rules;
accepted executions are dominated even on those fibers. -/
theorem accepted_domination (N c n : Nat) (hN : 0 < N) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) (hμ' : IsLaw μ') (hν' : IsLaw ν')
    (t : History P C A B c) (h : History P C A B (c+n)) :
    ∑ j : Code N × Code N, recordMass N c n π pad r μ μ' ν ν' (t,true,h,j) ≤
      rectLaw μ ν (fun a b => (π.trace c r a b,π.trace (c+n) r a b)) (t,h) := by
  let d := (π.prefix_rect c r).split
  let j := codes N (π.trace c r) (π.prefix_rect c r) μ μ' ν ν' t
  have he : (∑ jj : Code N × Code N, recordMass N c n π pad r μ μ' ν ν' (t,true,h,jj)) =
      (rectLaw μ' ν' (π.trace c r) t * rate d N μ μ' ν ν' t) *
        rectLaw (resample μ (d.left t)) (resample ν (d.right t))
          (fun a b => resume π pad r a b true t n) h := by
    change (∑ jj : Code N × Code N, rectLaw μ' ν' (π.trace c r) t *
      (coinLaw N j true * (rectLaw (resample μ (d.left t)) (resample ν (d.right t))
        (fun a b => resume π pad r a b true t n) h * (if jj = j then 1 else 0)))) = _
    simp only [← Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_one]
    change rectLaw μ' ν' (π.trace c r) t * (rate d N μ μ' ν ν' t *
      rectLaw (resample μ (d.left t)) (resample ν (d.right t))
        (fun a b => resume π pad r a b true t n) h) = _
    ring
  rw [he]
  have hg := grid_continuation d hN hμ hν hμ' hν'
    (fun t a b => resume π pad r a b true t n) t h
  simpa only [resume_true] using hg

omit [Fintype P] [Fintype C] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq A] [DecidableEq B] in
/-- In the rejected slice the parent history is a fixed continuation of
the old prefix, independent of the new private-state values. -/
theorem rejected_padding (N c n : Nat) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) (μ μ' : X → ℝ) (ν ν' : Z → ℝ)
    (t : History P C A B c) (h : History P C A B (c+n))
    (x₀ : X) (z₀ : Z) (hn : h ≠ resume π pad r x₀ z₀ false t n) :
    ∑ j : Code N × Code N, recordMass N c n π pad r μ μ' ν ν' (t,false,h,j) = 0 := by
  have hz (a : X) (b : Z) : resume π pad r a b false t n ≠ h :=
    fun he => hn (he.symm.trans (resume_false π pad r a x₀ b z₀ t n))
  simp only [recordMass,rectLaw,hz,if_false,Finset.sum_const_zero,zero_mul,mul_zero]

/-- Summing out the two deterministic codewords leaves exactly the
old-prefix law times the Bernoulli decision and the resampled history. -/
theorem forget_codes (N c n : Nat) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) (μ μ' : X → ℝ) (ν ν' : Z → ℝ)
    (t : History P C A B c) (b : Bool) (h : History P C A B (c+n)) :
    (∑ j : Code N × Code N, recordMass N c n π pad r μ μ' ν ν' (t,b,h,j)) =
      rectLaw μ' ν' (π.trace c r) t *
        (coinLaw N (codes N (π.trace c r) (π.prefix_rect c r) μ μ' ν ν' t) b *
          rectLaw (resample μ ((π.prefix_rect c r).split.left t))
            (resample ν ((π.prefix_rect c r).split.right t))
            (fun x z => resume π pad r x z b t n) h) := by
  let j := codes N (π.trace c r) (π.prefix_rect c r) μ μ' ν ν' t
  change (∑ jj : Code N × Code N, rectLaw μ' ν' (π.trace c r) t *
    (coinLaw N j b * (rectLaw (resample μ ((π.prefix_rect c r).split.left t))
      (resample ν ((π.prefix_rect c r).split.right t))
      (fun x z => resume π pad r x z b t n) h * (if jj = j then 1 else 0)))) = _
  simp only [← Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_one]
  rfl

theorem accept_mass (N c n : Nat) (hN : 0 < N) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) (hμ' : IsLaw μ') (hν' : IsLaw ν') :
    1 - tv (rectLaw μ ν (π.trace c r)) (rectLaw μ' ν' (π.trace c r)) - 4*(1/(N:ℝ)) ≤
      ∑ t : History P C A B c, ∑ h : History P C A B (c+n), ∑ j : Code N × Code N,
        recordMass N c n π pad r μ μ' ν ν' (t,true,h,j) := by
  have hm (t : History P C A B c) :=
    (IsLaw.rect (resample_law hμ ((π.prefix_rect c r).split.left t))
      (resample_law hν ((π.prefix_rect c r).split.right t))
        (fun x z => resume π pad r x z true t n)).mass
  simp only [forget_codes,← Finset.mul_sum,hm,mul_one]
  exact grid_mass (π.prefix_rect c r).split hN hμ hν hμ' hν'

theorem old_marginal (N c n : Nat) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) (t : History P C A B c) :
    (∑ b : Bool, ∑ h : History P C A B (c+n), ∑ j : Code N × Code N,
      recordMass N c n π pad r μ μ' ν ν' (t,b,h,j)) = rectLaw μ' ν' (π.trace c r) t := by
  have hm (b : Bool) :=
    (IsLaw.rect (resample_law hμ ((π.prefix_rect c r).split.left t))
      (resample_law hν ((π.prefix_rect c r).split.right t))
        (fun x z => resume π pad r x z b t n)).mass
  simp only [forget_codes,← Finset.mul_sum,hm,mul_one,(coinLaw_law N _).mass]

theorem recordMass_law (N c n : Nat) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) (hμ' : IsLaw μ') (hν' : IsLaw ν') :
    IsLaw (recordMass N c n π pad r μ μ' ν ν') := by
  constructor
  · intro v
    refine mul_nonneg ((hμ'.rect hν' _).nonneg _) (mul_nonneg ((coinLaw_law N _).nonneg _) ?_)
    refine mul_nonneg ((IsLaw.rect (resample_law hμ _) (resample_law hν _) _).nonneg _) ?_
    split <;> norm_num
  · simp only [Fintype.sum_prod_type (α₁ := History P C A B c)
      (α₂ := Bool × History P C A B (c+n) × (Code N × Code N)),
    Fintype.sum_prod_type (α₁ := Bool) (α₂ := History P C A B (c+n) × (Code N × Code N)),
    Fintype.sum_prod_type (α₁ := History P C A B (c+n)) (α₂ := Code N × Code N),
    old_marginal N c n π pad r hμ hν,(hμ'.rect hν' _).mass]

/-- The implementable corrected transcript law is a pushforward of the
explicit law for the information accounting. -/
theorem actual_push {N c n : Nat} (hn : 0 < n) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) :
    rectLaw (push (leftDecode N (π.prefix_rect c r).split μ μ') (leftMass N (π.prefix_rect c r).split μ μ'))
      (push (rightDecode N (π.prefix_rect c r).split ν ν') (rightMass (π.prefix_rect c r).split ν ν'))
      ((rounds N c π pad).trace (c+n) r) =
    push encodeRecord (recordMass N c n π pad r μ μ' ν ν') := by
  funext y
  have he := actual_expect hn π pad r (μ' := μ') (ν' := ν') hμ hν
    (fun v => if v = y then (1:ℝ) else 0)
  simp only [mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,if_true] at he
  simpa only [push,Finset.sum_filter] using he


/-- The record's retained T is the old portion of the parent history
on its support, so no information needs to be supplied to decode it. -/
theorem supported_prefix (N c n : Nat) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) (μ μ' : X → ℝ) (ν ν' : Z → ℝ)
    (v : Record N c n P C A B) (hv : recordMass N c n π pad r μ μ' ν ν' v ≠ 0) :
    takePrefix c pad v.2.2.1 = v.1 := by
  by_contra he
  have hz (x : X) (z : Z) : resume π pad r x z v.2.1 v.1 n ≠ v.2.2.1 := by
    intro h
    exact he ((congrArg (takePrefix c pad) h).symm.trans (resume_prefix π pad r x z v.2.1 v.1 n))
  apply hv
  simp only [recordMass,rectLaw,hz,if_false,Finset.sum_const_zero,zero_mul,mul_zero]

theorem decoded_push {N c n : Nat} (hn : 0 < n) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) :
    push (decodeRecord pad) (rectLaw
      (push (leftDecode N (π.prefix_rect c r).split μ μ') (leftMass N (π.prefix_rect c r).split μ μ'))
      (push (rightDecode N (π.prefix_rect c r).split ν ν') (rightMass (π.prefix_rect c r).split ν ν'))
      ((rounds N c π pad).trace (c+n) r)) =
    recordMass N c n π pad r μ μ' ν ν' := by
  rw [actual_push hn π pad r hμ hν,push_comp]
  funext y
  unfold push
  rw [Finset.sum_filter]
  calc
    _ = ∑ v : Record N c n P C A B, if v = y then recordMass N c n π pad r μ μ' ν ν' v else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : recordMass N c n π pad r μ μ' ν ν' v = 0
      · simp [hv]
      · have he : decodeRecord pad (encodeRecord v) = v := by
          have hpre := supported_prefix N c n π pad r μ μ' ν ν' v hv
          simp only [decodeRecord,encodeRecord,strip_lift,kept_lift _ _ _ (by omega : c<c+n),hpre]
        rw [Function.comp_apply,he]
    _ = _ := by simp

omit [Fintype X] [Fintype Z] [Fintype P] [Fintype C] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Z] [DecidableEq P] [DecidableEq C] [DecidableEq A] [DecidableEq B] in
theorem takePrefix_trace (π : Rounds R X Z P C A B) (pad : C × A × B)
    (r : R) (x : X) (z : Z) (i c : Nat) (hi : i ≤ c) :
    takePrefix i pad (π.trace c r x z) = π.trace i r x z := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
  induction n with
  | zero => exact prefix_self pad _
  | succ n ih =>
    change takePrefix i pad (π.trace ((i+n)+1) r x z) = π.trace i r x z
    rw [Rounds.trace,prefix_snoc (by omega),ih (by omega)]

/-- No charge for correction or independent unused tables through c. -/
theorem early_expect {N c i : Nat} (hi : i ≤ c) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν)
    (f : History P (Journal N × C) A B i → ℝ) :
    (∑ y, rectLaw (push (leftDecode N (π.prefix_rect c r).split μ μ') (leftMass N (π.prefix_rect c r).split μ μ'))
      (push (rightDecode N (π.prefix_rect c r).split ν ν') (rightMass (π.prefix_rect c r).split ν ν'))
      ((rounds N c π pad).trace i r) y * f y) =
    ∑ y, rectLaw μ' ν' (π.trace i r) y * f (liftHistory c (blank N) y) := by
  calc
    _ = ∑ v, rectLaw
        (push (leftDecode N (π.prefix_rect c r).split μ μ') (leftMass N (π.prefix_rect c r).split μ μ'))
        (push (rightDecode N (π.prefix_rect c r).split ν ν') (rightMass (π.prefix_rect c r).split ν ν'))
        (view (π.trace c r)) v * f (liftHistory c (blank N) (takePrefix i pad v.1)) := by
      rw [rect_expect,rect_expect]
      refine Finset.sum_congr rfl fun x _ => congrArg (_ * ·) ?_
      refine Finset.sum_congr rfl fun z _ => congrArg (_ * ·) ?_
      rw [trace_early N c π pad i hi r x z,view,takePrefix_trace _ _ _ _ _ _ _ hi]
    _ = ∑ t, rectLaw μ' ν' (π.trace c r) t * f (liftHistory c (blank N) (takePrefix i pad t)) := by
      rw [view_expect (π.prefix_rect c r).split hμ hν]
      have hx (t : History P C A B c) := (resample_law hμ ((π.prefix_rect c r).split.left t)).mass
      have hz (t : History P C A B c) := (resample_law hν ((π.prefix_rect c r).split.right t)).mass
      simp only [← Finset.sum_mul,hz,one_mul,← Finset.mul_sum,(coinLaw_law N _).mass,mul_one,hx]
    _ = _ := by
      rw [rect_expect,rect_expect]
      simp only [takePrefix_trace _ _ _ _ _ _ _ hi]

theorem early_push {N c i : Nat} (hi : i ≤ c) (π : Rounds R X Z P C A B)
    (pad : C × A × B) (r : R) {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν) :
    rectLaw (push (leftDecode N (π.prefix_rect c r).split μ μ') (leftMass N (π.prefix_rect c r).split μ μ'))
      (push (rightDecode N (π.prefix_rect c r).split ν ν') (rightMass (π.prefix_rect c r).split ν ν'))
      ((rounds N c π pad).trace i r) =
    push (liftHistory c (blank N)) (rectLaw μ' ν' (π.trace i r)) := by
  funext y
  have he := early_expect hi π pad r (μ' := μ') (ν' := ν') hμ hν
    (fun v => if v = y then (1:ℝ) else 0)
  simp only [mul_ite,mul_zero,mul_one,Finset.sum_ite_eq',Finset.mem_univ,if_true] at he
  simpa only [push,Finset.sum_filter] using he

end ChangeLaw
end
end Reach285
