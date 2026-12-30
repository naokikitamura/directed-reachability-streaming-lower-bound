import Reach285.StateEmbedding

/-! v7 p.8, equation (4). A single public-seed embedding of A, including
the diagonal case; then exchange the independent uniform group labels. -/
namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap

namespace SelectorSwitch
variable {G H S L I J U V R X Z T : Type}
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype S] [Fintype L] [Fintype I] [Fintype J] [Fintype U] [Fintype V]
  [Fintype R] [Fintype X] [Fintype Z] [Fintype T]

open SelectFamily

abbrev Extra (G H L U V R : Type) :=
  (G × H) × ((G × H → L) × (R × (G × H → U × V)))

abbrev Context (G H S L U V R : Type) :=
  (Latent G H S L × R) × (G × H → U × V)

abbrev SwitchSeed (G H S L U V R : Type) := Seed G S (Extra G H L U V R)

/-- C is public only for this A-comparison. Its law is the zero law
and does not depend on the latent value of the external A. -/
def extraLaw (B : InputFamily L U V) (ν : R → ℝ) (e : Extra G H L U V R) : ℝ :=
  (uniform G e.1.1 * uniform H e.1.2) *
  (prodMass (fun _ => B.latent) e.2.1 * (ν e.2.2.1 * prodMass (bZero B e.2.1) e.2.2.2))

theorem extraLaw_law (B : InputFamily L U V) (ν : R → ℝ) (hν : IsLaw ν)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H) :
    IsLaw (extraLaw (G := G) (H := H) B ν) := by
  constructor
  · intro e
    exact mul_nonneg (mul_nonneg ((uniform_law hg).nonneg _) ((uniform_law hh).nonneg _))
      (mul_nonneg ((prodLaw (fun _ => B.latent_law)).nonneg _)
        (mul_nonneg (hν.nonneg _) ((prodLaw (fun k => B.raw_law false (e.2.1 k))).nonneg _)))
  · have hC (θ : G × H → L) : (∑ y, prodMass (bZero B θ) y) = 1 := (prodLaw (fun k => B.raw_law false (θ k))).mass
    have hL : (∑ θ : G × H → L, prodMass (fun _ => B.latent) θ) = 1 :=
      (prodLaw (fun _ => B.latent_law)).mass
    simp only [extraLaw,Fintype.sum_prod_type,mul_assoc,← Finset.mul_sum,hC,mul_one,hν.mass,hL,
      (uniform_law hg).mass,(uniform_law hh).mass]

def arrange (G H S L U V R : Type) :
    (G × (G → S)) × Extra G H L U V R ≃ G × Context G H S L U V R where
  toFun t := (t.1.1,(( (t.2.1,(t.1.2,t.2.2.1)),t.2.2.2.1),t.2.2.2.2))
  invFun t := ((t.1,t.2.1.1.2.1),(t.2.1.1.1,(t.2.1.1.2.2,(t.2.1.2,t.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

def fullEquiv (G H S L U V R : Type) [DecidableEq G] :
    S × SwitchSeed G H S L U V R ≃ G × Context G H S L U V R :=
  (contextEquiv G S (Extra G H L U V R)).trans (arrange G H S L U V R)

def weight (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (ν : R → ℝ) (t : Context G H S L U V R) : ℝ :=
  (family A B hg hh).context ν t.1 * prodMass (bZero B t.1.1.2.2) t.2

theorem weight_nonneg (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (ν : R → ℝ) (hν : IsLaw ν) (t : Context G H S L U V R) :
    0 ≤ weight A B hg hh ν t :=
  mul_nonneg (((family A B hg hh).context_law hν).nonneg t.1)
    ((prodLaw (fun k => B.raw_law false (t.1.1.2.2 k))).nonneg t.2)

omit [Fintype R] in
theorem context_mass (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (ν : R → ℝ) (t : S × SwitchSeed G H S L U V R) :
    A.context (seedLaw A (extraLaw B ν)) t =
      uniform G (fullEquiv G H S L U V R t).1 * weight A B hg hh ν (fullEquiv G H S L U V R t).2 := by
  rcases t with ⟨s,⟨i,w,⟨⟨g,x⟩,l,r,C⟩⟩⟩
  change A.latent s * (uniform G i * (prodMass (fun _ => A.latent) w *
      ((uniform G g * uniform H x) * (prodMass (fun _ => B.latent) l *
        (ν r * prodMass (bZero B l) C))))) =
    uniform G i * (((uniform G g * uniform H x) *
      (prodMass (fun _ => A.latent) (merge i s w) * prodMass (fun _ => B.latent) l)) *
      ν r * prodMass (bZero B l) C)
  rw [prodMass_merge]
  unfold restMass prodMass
  ring

def stat (g i : G) (b : Bool) (j : G) : Bool :=
  if j = i then b else selector g j

def laws (A : InputFamily S I J) (g i : G) (θ : G → S) (b : Bool) (j : G) :=
  A.raw (stat g i b j) (θ j)

omit [Fintype G] in
theorem stat_false {g i : G} (h : i ≠ g) : stat g i false = selector g := by
  funext j
  by_cases hj : j = i
  · subst j; simp [stat,selector,h]
  · simp [stat,hj]

omit [Fintype G] in
theorem stat_true_swap (g i : G) : stat g i true = stat i g true := by
  funext j
  by_cases h : j = i <;> by_cases k : j = g <;> simp [stat,selector,h,k]

omit [Fintype G] in
theorem stat_true_self (g : G) : stat g g true = selector g := by
  funext j
  by_cases h : j = g <;> simp [stat,selector,h]

def selectMix (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (t : Context G H S L U V R) (s : G → Bool) : T → ℝ :=
  mixture (prodMass (fun j => A.raw (s j) (t.1.1.2.1 j)))
    (fun y => SelectFamily.channel κ p t.1 (t.2,y))

def fixedC (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z) :
    LocalKernels (Extra G H L U V R) (G → I) (G → J) X Z where
  f e a := κ.f e.2.2.1 (a,fun k => (e.2.2.2 k).1)
  g e b := κ.g e.2.2.1 (b,fun k => (e.2.2.2 k).2)
  f_law _e _a := κ.f_law .. 
  g_law _e _b := κ.g_law ..

def plainEmbed (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z) :
    LocalKernels (SwitchSeed G H S L U V R) I J X Z :=
  StateEmbedding.kernels A (fixedC κ) (fun e => selector e.1.1)

/-- If the selected child is already the true group, ignore both of its
input values. This avoids a width increase and contributes zero information
and TV even when the selected child's latent value is private. -/
def embed (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (dummy : I × J) : LocalKernels (SwitchSeed G H S L U V R) I J X Z where
  f s a := (plainEmbed A κ).f s (if s.1 = s.2.2.1.1 then dummy.1 else a)
  g s b := (plainEmbed A κ).g s (if s.1 = s.2.2.1.1 then dummy.2 else b)
  f_law _s _a := (plainEmbed A κ).f_law .. 
  g_law _s _b := (plainEmbed A κ).g_law ..

def parentSeed (s : SwitchSeed G H S L U V R) : R := s.2.2.2.2.1

omit [Fintype H] [DecidableEq H] [Fintype L] [Fintype U] [Fintype V] [Fintype R] [Fintype T] in
theorem run_off (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r))
    (dummy : I × J) (t : S × SwitchSeed G H S L U V R)
    (h : t.2.1 ≠ t.2.2.2.1.1) (b : Bool) (a : I × J) :
    (embed A κ dummy).run (fun s => p (parentSeed s)) t.2 a =
      insertedChannel (laws A t.2.2.2.1.1 t.2.1 (merge t.2.1 t.1 t.2.2.1) b)
        (fun y => SelectFamily.channel κ p (fullEquiv G H S L U V R t).2.1
          ((fullEquiv G H S L U V R t).2.2,y)) t.2.1 a := by
  have he : (embed A κ dummy).run (fun s => p (parentSeed s)) t.2 a =
      (plainEmbed A κ).run (fun s => p (parentSeed s)) t.2 a := by
    simp only [LocalKernels.run,embed,if_neg h]
  rw [he]
  apply StateEmbedding.run_inserted A (fixedC κ) (fun e => selector e.1.1)
    (fun e => p e.2.2.1) (fun e => hp e.2.2.1) t.2 a
  intro j x
  unfold laws stat
  rw [if_neg j.2,merge_other]

omit [Fintype H] [DecidableEq H] [Fintype L] [Fintype U] [Fintype V] [Fintype R] [Fintype T] in
theorem run_diag (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (dummy : I × J) (s : SwitchSeed G H S L U V R)
    (h : s.1 = s.2.2.1.1) :
    (embed A κ dummy).run (fun s => p (parentSeed s)) s =
      fun _ => (plainEmbed A κ).run (fun s => p (parentSeed s)) s dummy := by
  funext a
  simp [LocalKernels.run,embed,h]

omit [Fintype G] [Fintype H] [DecidableEq H] [Fintype L] [Fintype U] [Fintype V] [Fintype R] in
theorem raw_at (A : InputFamily S I J) (g : G) (t : S × SwitchSeed G H S L U V R)
    (b : Bool) : A.raw b t.1 =
      laws A g t.2.1 (merge t.2.1 t.1 t.2.2.1) b t.2.1 := by
  simp [laws,stat,merge_self]

/-- Pointwise budget equality, with zero charge on the diagonal. -/
theorem info_at (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r)) (dummy : I × J)
    (t : S × SwitchSeed G H S L U V R) :
    let i := (fullEquiv G H S L U V R t).1
    let v := (fullEquiv G H S L U V R t).2
    infoBits (A.raw false t.1) ((embed A κ dummy).run (fun s => p (parentSeed s)) t.2) =
      if i = v.1.1.1.1 then 0 else
        infoBits (aLaws A v.1.1.1.1 v.1.1.2.1 i)
          (insertedChannel (aLaws A v.1.1.1.1 v.1.1.2.1)
            (fun y => SelectFamily.channel κ p v.1 (v.2,y)) i) := by
  dsimp only
  change _ = if t.2.1 = t.2.2.2.1.1 then 0 else _
  by_cases h : t.2.1 = t.2.2.2.1.1
  · rw [if_pos h,run_diag A κ p dummy t.2 h]
    exact infoBits_constant (A.raw_law false t.1) _
  · rw [if_neg h]
    rw [funext (run_off A κ p hp dummy t h false)]
    rw [raw_at A t.2.2.2.1.1 t false]
    unfold laws
    rw [stat_false h]
    rfl

/-- Pointwise TV comparison. The diagonal is zero on both sides. -/
theorem tv_at (A : InputFamily S I J)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r)) (dummy : I × J)
    (t : S × SwitchSeed G H S L U V R) :
    let i := (fullEquiv G H S L U V R t).1
    let v := (fullEquiv G H S L U V R t).2
    tv (mixture (A.raw false t.1) ((embed A κ dummy).run (fun s => p (parentSeed s)) t.2))
      (mixture (A.raw true t.1) ((embed A κ dummy).run (fun s => p (parentSeed s)) t.2)) =
      tv (selectMix A κ p v (selector v.1.1.1.1)) (selectMix A κ p v (stat v.1.1.1.1 i true)) := by
  dsimp only
  by_cases h : t.2.1 = t.2.2.2.1.1
  · rw [run_diag A κ p dummy t.2 h,mixture_constant (A.raw_law false t.1),
      mixture_constant (A.raw_law true t.1)]
    change tv _ _ = tv (selectMix A κ p _ (selector t.2.2.2.1.1))
      (selectMix A κ p _ (stat t.2.2.2.1.1 t.2.1 true))
    have hs : stat t.2.2.2.1.1 t.2.1 true = selector t.2.2.2.1.1 :=
      (congrArg (fun j => stat t.2.2.2.1.1 j true) h).trans (stat_true_self _)
    rw [hs]
    simp [tv]
  · have hm (b : Bool) :
        mixture (A.raw b t.1) ((embed A κ dummy).run (fun s => p (parentSeed s)) t.2) =
          selectMix A κ p (fullEquiv G H S L U V R t).2 (stat t.2.2.2.1.1 t.2.1 b) := by
      rw [funext (run_off A κ p hp dummy t h b),raw_at A t.2.2.2.1.1 t b,inserted_mix]
      rfl
    rw [hm false,hm true,stat_false h]
    rfl

/-- All prefix budgets of the implemented A protocol are the average
with the diagonal omitted. -/
theorem budget (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (p : R → X → Z → T)
    (hp : ∀ r, Rectangular (p r)) (dummy : I × J) {M : ℝ}
    (hM : (family A B hg hh).budget κ ν p ≤ M) :
    A.budget (embed A κ dummy) (seedLaw A (extraLaw B ν)) (fun s => p (parentSeed s)) ≤
      M / Fintype.card G := by
  classical
  let f := fun (q : G × Context G H S L U V R) =>
    uniform G q.1 * (weight A B hg hh ν q.2 *
      (if q.1 = q.2.1.1.1.1 then 0 else
        infoBits (aLaws A q.2.1.1.1.1 q.2.1.1.2.1 q.1)
          (insertedChannel (aLaws A q.2.1.1.1.1 q.2.1.1.2.1)
            (fun y => SelectFamily.channel κ p q.2.1 (q.2.2,y)) q.1)))
  unfold InputFamily.budget condInfoBits
  calc
    _ = ∑ t : S × SwitchSeed G H S L U V R, f (fullEquiv G H S L U V R t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [context_mass A B hg hh ν t,info_at A κ p hp dummy t]
      dsimp only [f]
      ring
    _ = ∑ q, f q := Equiv.sum_comp _ _
    _ = (∑ i : G, ∑ t : Context G H S L U V R, weight A B hg hh ν t *
        (if i = t.1.1.1.1 then 0 else
          infoBits (aLaws A t.1.1.1.1 t.1.1.2.1 i)
            (insertedChannel (aLaws A t.1.1.1.1 t.1.1.2.1)
              (fun y => SelectFamily.channel κ p t.1 (t.2,y)) i))) / Fintype.card G := by
      simp only [f,Fintype.sum_prod_type (α₁ := G) (α₂ := Context G H S L U V R),
        uniform,← Finset.mul_sum,one_div]
      ring
    _ ≤ _ := SelectFamily.selector_budget A B hg hh κ ν hν p hM

/-- The TV of the actual simulated child is exactly the first leg of
the selection switch, with all of F and C in its analyst's context. -/
theorem tv_average (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (p : R → X → Z → T)
    (hp : ∀ r, Rectangular (p r)) (dummy : I × J) :
    tv (A.obs (embed A κ dummy) (seedLaw A (extraLaw B ν)) (fun s => p (parentSeed s)) false)
      (A.obs (embed A κ dummy) (seedLaw A (extraLaw B ν)) (fun s => p (parentSeed s)) true) =
    ∑ q : G × Context G H S L U V R, uniform G q.1 * weight A B hg hh ν q.2 *
      tv (selectMix A κ p q.2 (selector q.2.1.1.1.1))
        (selectMix A κ p q.2 (stat q.2.1.1.1.1 q.1 true)) := by
  rw [A.obs_tv _ _ (seedLaw_law A (extraLaw_law B ν hν hg hh) hg)]
  rw [← Equiv.sum_comp (fullEquiv G H S L U V R)]
  exact Finset.sum_congr rfl fun t _ => by
    rw [context_mass A B hg hh ν t,tv_at A κ p hp dummy t]

/-- Use the same child protocol for every prefix and apply the A
hypothesis once, not separately to each choice of index. -/
theorem first_leg (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    {P C D E : Type} [Fintype P] [Fintype C] [Fintype D] [Fintype E]
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E)
    (u c : Nat) (M : Nat → ℝ) (epsA : ℝ)
    (hA : Hu A u c (fun i => M i / Fintype.card G) epsA)
    (hu : Fintype.card C ≤ 2^u)
    (hM : ∀ i ≤ c, (family A B hg hh).budget κ ν (π.trace i) ≤ M i) :
    (∑ q : G × Context G H S L U V R, uniform G q.1 * weight A B hg hh ν q.2 *
      tv (selectMix A κ (π.trace c) q.2 (selector q.2.1.1.1.1))
        (selectMix A κ (π.trace c) q.2 (stat q.2.1.1.1.1 q.1 true))) ≤ epsA := by
  let s₀ := Classical.choice A.latent_law.type_nonempty
  let dummy : I × J :=
    Classical.choice ((A.raw_law false s₀).type_nonempty)
  let ν' : SwitchSeed G H S L U V R → ℝ := seedLaw A (extraLaw B ν)
  let π' := π.seedMap (parentSeed (G := G) (H := H) (S := S) (L := L) (U := U) (V := V))
  have ht (i : Nat) : π'.trace i = fun s => π.trace i (parentSeed s) :=
    funext (π.seedMap_trace _ i)
  have hb (i : Nat) (hi : i ≤ c) : A.budget (embed A κ dummy) ν' (π'.trace i) ≤
      M i / Fintype.card G := by
    rw [ht]
    exact budget A B hg hh κ ν hν _ (π.prefix_rect i) dummy (hM i hi)
  have h := hA _ X Z P C D E ν' (embed A κ dummy) π'
    (seedLaw_law A (extraLaw_law B ν hν hg hh) hg) hu hb
  rw [ht,tv_average A B hg hh κ ν hν (π.trace c) (π.prefix_rect c) dummy] at h
  exact h

/-- Exchange the independent group labels without changing the
candidate, any latent child value, public coins, or central raw input. -/
def exchange (G H S L U V R : Type) : G × Context G H S L U V R ≃ G × Context G H S L U V R where
  toFun q := (q.2.1.1.1.1,((((q.1,q.2.1.1.1.2),q.2.1.1.2),q.2.1.2),q.2.2))
  invFun q := (q.2.1.1.1.1,((((q.1,q.2.1.1.1.2),q.2.1.1.2),q.2.1.2),q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype R] in
theorem exchange_mass (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    (ν : R → ℝ) (q : G × Context G H S L U V R) :
    uniform G (exchange G H S L U V R q).1 * weight A B hg hh ν (exchange G H S L U V R q).2 =
      uniform G q.1 * weight A B hg hh ν q.2 := rfl

/-- Equation (4) of v7. Both legs use the A hypothesis with the original
short-block width and the full d denominator, including diagonal draws. -/
theorem equation4 (A : InputFamily S I J) (B : InputFamily L U V)
    (hg : 0 < Fintype.card G) (hh : 0 < Fintype.card H)
    {P C D E : Type} [Fintype P] [Fintype C] [Fintype D] [Fintype E]
    (κ : LocalKernels R ((G → I) × (G × H → U)) ((G → J) × (G × H → V)) X Z)
    (ν : R → ℝ) (hν : IsLaw ν) (π : Rounds R X Z P C D E)
    (u c : Nat) (M : Nat → ℝ) (epsA : ℝ)
    (hA : Hu A u c (fun i => M i / Fintype.card G) epsA)
    (hu : Fintype.card C ≤ 2^u)
    (hM : ∀ i ≤ c, (family A B hg hh).budget κ ν (π.trace i) ≤ M i) :
    (∑ q : G × Context G H S L U V R, uniform G q.1 * weight A B hg hh ν q.2 *
      tv (selectMix A κ (π.trace c) q.2 (selector q.2.1.1.1.1))
        (selectMix A κ (π.trace c) q.2 (selector q.1))) ≤ 2 * epsA := by
  let f := fun q : G × Context G H S L U V R =>
    uniform G q.1 * weight A B hg hh ν q.2
  let g := fun q : G × Context G H S L U V R =>
    tv (selectMix A κ (π.trace c) q.2 (selector q.2.1.1.1.1))
      (selectMix A κ (π.trace c) q.2 (stat q.2.1.1.1.1 q.1 true))
  let h := fun q : G × Context G H S L U V R =>
    tv (selectMix A κ (π.trace c) q.2 (stat q.2.1.1.1.1 q.1 true))
      (selectMix A κ (π.trace c) q.2 (selector q.1))
  have ha : ∑ q, f q * g q ≤ epsA := first_leg A B hg hh κ ν hν π u c M epsA hA hu hM
  have hb : ∑ q, f q * h q ≤ epsA := by
    have he (q : G × Context G H S L U V R) : f (exchange G H S L U V R q) * g (exchange G H S L U V R q) =
        f q * h q := by
      rw [show f (exchange G H S L U V R q) = f q from exchange_mass A B hg hh ν q]
      apply congrArg (f q * ·)
      change tv (selectMix A κ (π.trace c) q.2 (selector q.1))
        (selectMix A κ (π.trace c) q.2 (stat q.1 q.2.1.1.1.1 true)) = _
      rw [stat_true_swap q.1 q.2.1.1.1.1,tv_symm]
    rw [← Equiv.sum_comp (exchange G H S L U V R)] at ha
    simp_rw [he] at ha
    exact ha
  calc
    _ ≤ ∑ q, f q * (g q + h q) := by
      refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (tv_triangle _ _ _) ?_
      exact mul_nonneg ((uniform_law hg).nonneg q.1) (weight_nonneg A B hg hh ν hν q.2)
    _ = (∑ q, f q * g q) + (∑ q, f q * h q) := by
      simp only [mul_add,Finset.sum_add_distrib]
    _ ≤ _ := by linarith

end SelectorSwitch

end
end Reach285
