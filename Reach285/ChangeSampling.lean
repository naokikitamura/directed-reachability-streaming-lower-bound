import Reach285.ChangeProtocol
import Reach285.CorrectionLaw

/-! Finite private tables implementing posterior resampling and fresh
acceptance coins. They are drawn privately before the run, conditional
only on that party's raw input and public seed. -/
namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap Correction

namespace ChangeSampling

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]

/-- Unused independently drawn table entries integrate to one. -/
theorem table_expect (μ : ι → A → ℝ) (hμ : ∀ i, IsLaw (μ i))
    (i : ι) (f : A → ℝ) :
    ∑ w, prodMass μ w * f (w i) = ∑ a, μ i a * f a := by
  rw [split_expect μ i]
  simp only [merge_self,← Finset.sum_mul,(restMass_law hμ i).mass,one_mul]

variable {X Z T Y : Type} [Fintype X] [Fintype Z] [Fintype T] [Fintype Y] [DecidableEq T]

theorem resample_law {μ : A → ℝ} (h : IsLaw μ) (E : A → Prop) :
    IsLaw (resample μ E) := ⟨resample_nonneg h.nonneg E,sum_resample h.mass E⟩

/-- Private acceptance table, with one independent coin for every pair
of finite codewords. Its distribution depends on the codes alone. -/
def coinLaw (N : Nat) (p : Code N × Code N) : Bool → ℝ :=
  CorrectionLaw.decision (accept p.1 p.2)

theorem coinLaw_law (N : Nat) (p : Code N × Code N) : IsLaw (coinLaw N p) :=
  CorrectionLaw.decision_law (accept_nonneg _ _) (accept_le_one _ _)

abbrev LeftRaw (N : Nat) (T X : Type) := X × ((T → X) × (Code N × Code N → Bool))
abbrev RightRaw (T Z : Type) := Z × (T → Z)
abbrev LeftState (N : Nat) (T X : Type) :=
  X × ((T → Code N) × ((T → X) × (Code N × Code N → Bool)))
abbrev RightState (N : Nat) (T Z : Type) := Z × ((T → Code N) × (T → Z))

def leftMass (N : Nat) {P : X → Z → T} (d : RectSplit P) (μ μ' : X → ℝ)
    (x : LeftRaw N T X) : ℝ :=
  μ' x.1 * (prodMass (fun t => resample μ (d.left t)) x.2.1 * prodMass (coinLaw N) x.2.2)

def rightMass {P : X → Z → T} (d : RectSplit P) (ν ν' : Z → ℝ)
    (z : RightRaw T Z) : ℝ :=
  ν' z.1 * prodMass (fun t => resample ν (d.right t)) z.2

omit [Fintype Z] in
theorem leftMass_law (N : Nat) {P : X → Z → T} (d : RectSplit P) {μ μ' : X → ℝ}
    (hμ : IsLaw μ) (hμ' : IsLaw μ') : IsLaw (leftMass N d μ μ') :=
  product_law hμ' (product_law (prodLaw (fun t => resample_law hμ (d.left t)))
    (prodLaw (coinLaw_law N)))

omit [Fintype X] in
theorem rightMass_law {P : X → Z → T} (d : RectSplit P) {ν ν' : Z → ℝ}
    (hν : IsLaw ν) (hν' : IsLaw ν') : IsLaw (rightMass d ν ν') :=
  product_law hν' (prodLaw (fun t => resample_law hν (d.right t)))

def leftDecode (N : Nat) {P : X → Z → T} (d : RectSplit P) (μ μ' : X → ℝ)
    (x : LeftRaw N T X) : LeftState N T X :=
  (x.1,((fun t => encode N (localRatio μ μ' (d.left t))),x.2))

def rightDecode (N : Nat) {P : X → Z → T} (d : RectSplit P) (ν ν' : Z → ℝ)
    (z : RightRaw T Z) : RightState N T Z :=
  (z.1,((fun t => encode N (localRatio ν ν' (d.right t))),z.2))

/-- Normalized independent local private decoders. Each code table and
each posterior table is generated without the other party's raw input.
The rectangular split is of the parent trace on private states. -/
def kernels {R I J : Type} {N : Nat} [DecidableEq X] [DecidableEq Z]
    (old new : LocalKernels R I J X Z) (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r)) :
    LocalKernels R I J (LeftState N T X) (RightState N T Z) where
  f r a := push (leftDecode N ((hp r).split) (new.f r a) (old.f r a))
    (leftMass N ((hp r).split) (new.f r a) (old.f r a))
  g r b := push (rightDecode N ((hp r).split) (new.g r b) (old.g r b))
    (rightMass ((hp r).split) (new.g r b) (old.g r b))
  f_law r a := push_isLaw (leftDecode N ((hp r).split) (new.f r a) (old.f r a))
    (leftMass_law N ((hp r).split) (new.f_law r a) (old.f_law r a))
  g_law r b := push_isLaw (rightDecode N ((hp r).split) (new.g r b) (old.g r b))
    (rightMass_law ((hp r).split) (new.g_law r b) (old.g_law r b))

/-- The sampled old prefix, the journal, and the two selected new local
states. The selected table index is a function of the old states, not
of any unused posterior or acceptance-table entry. -/
def view {N : Nat} (P : X → Z → T) (x : LeftState N T X) (z : RightState N T Z) :
    T × ChangeProtocol.Journal N × X × Z :=
  let t := P x.1 z.1
  let l := x.2.1 t
  let r := z.2.1 t
  (t,(l,r,x.2.2.2 (l,r)),x.2.2.1 t,z.2.2 t)

theorem rect_expect (μ : X → ℝ) (ν : Z → ℝ) (P : X → Z → Y) (f : Y → ℝ) :
    ∑ y, rectLaw μ ν P y * f y = ∑ x, μ x * (∑ z, ν z * f (P x z)) := by
  classical
  rw [rectLaw_push,Matching.push_expect,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,mul_assoc]

/-- All entries except the chosen one can be integrated out after fixing
the old pair of states and therefore fixing T and the two codewords. -/
theorem raw_expect {N : Nat} {P : X → Z → T} (d : RectSplit P)
    {μ μ' : X → ℝ} {ν ν' : Z → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν)
    (f : T × ChangeProtocol.Journal N × X × Z → ℝ) (x : X) (z : Z) :
    let t := P x z
    let l := encode N (localRatio μ μ' (d.left t))
    let r := encode N (localRatio ν ν' (d.right t))
    (∑ a : T → X, ∑ m : Code N × Code N → Bool, ∑ b : T → Z,
      prodMass (fun t => resample μ (d.left t)) a *
        (prodMass (coinLaw N) m * (prodMass (fun t => resample ν (d.right t)) b *
          f (t,(l,r,m (l,r)),a t,b t)))) =
      ∑ a, resample μ (d.left t) a * (∑ k : Bool, coinLaw N (l,r) k *
        (∑ b, resample ν (d.right t) b * f (t,(l,r,k),a,b))) := by
  dsimp only
  let t := P x z
  let l := encode N (localRatio μ μ' (d.left t))
  let r := encode N (localRatio ν ν' (d.right t))
  change (∑ a : T → X, ∑ m : Code N × Code N → Bool, ∑ b : T → Z,
      prodMass (fun t => resample μ (d.left t)) a *
        (prodMass (coinLaw N) m * (prodMass (fun t => resample ν (d.right t)) b *
          f (t,(l,r,m (l,r)),a t,b t)))) =
      ∑ a, resample μ (d.left t) a * (∑ k : Bool, coinLaw N (l,r) k *
        (∑ b, resample ν (d.right t) b * f (t,(l,r,k),a,b)))
  simp only [← Finset.mul_sum]
  have hb (a : T → X) (m : Code N × Code N → Bool) :=
    table_expect (fun t => resample ν (d.right t)) (fun t => resample_law hν (d.right t))
      t (fun b => f (t,(l,r,m (l,r)),a t,b))
  calc
    _ = ∑ a : T → X, prodMass (fun t => resample μ (d.left t)) a *
        ∑ m : Code N × Code N → Bool, prodMass (coinLaw N) m *
          ∑ b, resample ν (d.right t) b * f (t,(l,r,m (l,r)),a t,b) := by
      refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
      refine Finset.sum_congr rfl fun m _ => congrArg (_ * ·) ?_
      exact hb a m
    _ = ∑ a : T → X, prodMass (fun t => resample μ (d.left t)) a *
        ∑ k, coinLaw N (l,r) k * ∑ b, resample ν (d.right t) b * f (t,(l,r,k),a t,b) := by
      refine Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_
      exact table_expect (coinLaw N) (coinLaw_law N) (l,r)
        (fun k => ∑ b, resample ν (d.right t) b * f (t,(l,r,k),a t,b))
    _ = _ := table_expect (fun t => resample μ (d.left t)) (fun t => resample_law hμ (d.left t))
      t (fun a => ∑ k, coinLaw N (l,r) k * ∑ b, resample ν (d.right t) b * f (t,(l,r,k),a,b))

/-- The actual sampled-view expectation factors through the old prefix
law and the two posterior resamplings. -/
theorem view_expect {N : Nat} {P : X → Z → T} (d : RectSplit P)
    {μ μ' : X → ℝ} {ν ν' : Z → ℝ}
    (hμ : IsLaw μ) (hν : IsLaw ν)
    [DecidableEq X] [DecidableEq Z]
    (f : T × ChangeProtocol.Journal N × X × Z → ℝ) :
    (∑ y, rectLaw (push (leftDecode N d μ μ') (leftMass N d μ μ'))
      (push (rightDecode N d ν ν') (rightMass d ν ν')) (view P) y * f y) =
    ∑ t, rectLaw μ' ν' P t *
      (∑ a, resample μ (d.left t) a *
        (∑ k : Bool, coinLaw N (encode N (localRatio μ μ' (d.left t)),encode N (localRatio ν ν' (d.right t))) k *
          (∑ b, resample ν (d.right t) b *
            f (t,(encode N (localRatio μ μ' (d.left t)),encode N (localRatio ν ν' (d.right t)),k),a,b)))) := by
  rw [rect_expect]
  simp_rw [Matching.push_expect]
  rw [rect_expect]
  simp only [Fintype.sum_prod_type,leftMass,rightMass,leftDecode,rightDecode,view]
  -- Move the right old state outside the two left-table sums.
  simp only [Finset.mul_sum,mul_assoc]
  refine Finset.sum_congr rfl fun x _ => ?_
  let F := fun (a : T → X) (m : Code N × Code N → Bool) (z : Z) (b : T → Z) =>
    let t := P x z
    let l := encode N (localRatio μ μ' (d.left t))
    let r := encode N (localRatio ν ν' (d.right t))
    μ' x * (prodMass (fun t => resample μ (d.left t)) a *
      (prodMass (coinLaw N) m * (ν' z * (prodMass (fun t => resample ν (d.right t)) b *
        f (t,(l,r,m (l,r)),a t,b t)))))
  change (∑ a, ∑ m, ∑ z, ∑ b, F a m z b) = _
  have he (a : T → X) : (∑ m, ∑ z, ∑ b, F a m z b) =
      ∑ z, ∑ m, ∑ b, F a m z b := Finset.sum_comm
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  let t := P x z
  let l := encode N (localRatio μ μ' (d.left t))
  let r := encode N (localRatio ν ν' (d.right t))
  have hf (a : T → X) (m : Code N × Code N → Bool) (b : T → Z) :
      F a m z b = (μ' x * ν' z) *
        (prodMass (fun t => resample μ (d.left t)) a *
          (prodMass (coinLaw N) m * (prodMass (fun t => resample ν (d.right t)) b *
            f (t,(l,r,m (l,r)),a t,b t)))) := by
    dsimp only [F,t,l,r]
    ring
  simp_rw [hf]
  simp only [← Finset.mul_sum]
  have hr := raw_expect (μ' := μ') (ν' := ν') d hμ hν f x z
  dsimp only at hr
  simp only [← Finset.mul_sum] at hr
  rw [hr]
  simp only [mul_assoc]

end ChangeSampling
end
end Reach285
