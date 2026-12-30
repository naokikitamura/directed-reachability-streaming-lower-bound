import Reach285.ChildProduct

/-! Shared sampling construction for the OR lemma and later child
embeddings. The public seed contains the selected index, the latent
values of *other* children, and the original public seed. The selected
child's latent value is not in the public seed. -/
namespace Reach285
noncomputable section
open Independent ChildProduct OutputGap

namespace ChildSampling

variable {ι Θ I J R X Z T : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ]
  [Fintype I] [Fintype J] [Fintype R] [Fintype X] [Fintype Z] [Fintype T]

def uniform (ι : Type) [Fintype ι] (_ : ι) : ℝ := 1 / (Fintype.card ι : ℝ)

omit [DecidableEq ι] in
theorem uniform_law (h : 0 < Fintype.card ι) : IsLaw (uniform ι) := by
  constructor
  · intro i; unfold uniform; positivity
  · unfold uniform
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

theorem prodLaw {A : Type} [Fintype A] {μ : ι → A → ℝ} (h : ∀ i, IsLaw (μ i)) :
    IsLaw (prodMass μ) :=
  ⟨prodMass_nonneg _ (fun i => (h i).nonneg),prodMass_sum _ (fun i => (h i).mass)⟩

abbrev Seed (ι Θ R : Type) := Σ i : ι, Others ι i Θ × R

def seedLaw (D : InputFamily Θ I J) (ν : R → ℝ) (s : Seed ι Θ R) : ℝ :=
  uniform ι s.1 * (prodMass (fun _ => D.latent) s.2.1 * ν s.2.2)

theorem seedLaw_law (D : InputFamily Θ I J) {ν : R → ℝ} (hν : IsLaw ν)
    (hι : 0 < Fintype.card ι) : IsLaw (seedLaw (ι := ι) D ν) := by
  constructor
  · intro s
    exact mul_nonneg ((uniform_law hι).nonneg s.1)
      (mul_nonneg ((restMass_law (fun _ : ι => D.latent_law) s.1).nonneg s.2.1) (hν.nonneg s.2.2))
  · unfold seedLaw
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    change (∑ i : ι, ∑ w : Others ι i Θ, ∑ r : R,
      uniform ι i * (prodMass (fun _ => D.latent) w * ν r)) = 1
    have hs (i : ι) : (∑ w : Others ι i Θ, prodMass (fun _ => D.latent) w) = 1 :=
      (restMass_law (fun _ : ι => D.latent_law) i).mass
    simp only [← Finset.mul_sum,hν.mass,mul_one,hs,(uniform_law hι).mass]

/-- Parent latent value is the index and the entire vector of latent
values. The missing coordinate in the public seed can only be supplied
by the analyst's latent variable. This is a bijection, not merely a
projection; thus no extra latent information is provided to the protocol. -/
def contextEquiv (ι Θ R : Type) [DecidableEq ι] :
    Θ × Seed ι Θ R ≃ (ι × (ι → Θ)) × R where
  toFun t := ((t.2.1,merge t.2.1 t.1 t.2.2.1),t.2.2.2)
  invFun t := (t.1.2 t.1.1,⟨t.1.1, (fun j => t.1.2 j.1,t.2)⟩)
  left_inv t := by
    rcases t with ⟨a,⟨i,w,r⟩⟩
    have hm : (fun j : {j : ι // j ≠ i} => merge i a w j.1) = w := funext (merge_other i a w)
    change (merge i a w i,(⟨i,((fun j => merge i a w j.1),r)⟩ : Seed ι Θ R)) = (a,(⟨i,(w,r)⟩ : Seed ι Θ R))
    rw [merge_self,hm]
  right_inv t := by
    rcases t with ⟨⟨i,x⟩,r⟩
    change ((i,merge i (x i) (fun j => x j.1)),r) = ((i,x),r)
    rw [merge_split]

/-- Pair of arrays versus array of pairs. -/
def arrayEquiv (k A B : Type) : (k → A × B) ≃ (k → A) × (k → B) where
  toFun x := (fun i => (x i).1,fun i => (x i).2)
  invFun x := fun i => (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq ι] [Fintype I] [Fintype J] in
theorem prodMass_pairs (l : ι → I → ℝ) (r : ι → J → ℝ) (x : ι → I × J) :
    prodMass (fun i a => l i a.1 * r i a.2) x =
      prodMass l (fun i => (x i).1) * prodMass r (fun i => (x i).2) := by
  simp only [prodMass,Finset.prod_mul_distrib]

omit [Fintype ι] [Fintype I] [Fintype J] in
theorem merge_pairs (i : ι) (a : I × J) (w : Others ι i (I × J)) :
    arrayEquiv ι I J (merge i a w) =
     (merge i a.1 (fun j => (w j).1), merge i a.2 (fun j => (w j).2)) := by
  refine Prod.ext ?_ ?_
  · funext k
    change (merge i a w k).1 = merge i a.1 (fun j => (w j).1) k
    by_cases h : k = i
    · subst k; simp only [merge_self]
    · exact (congrArg Prod.fst (merge_other i a w ⟨k,h⟩)).trans
        (merge_other i a.1 (fun j => (w j).1) ⟨k,h⟩).symm
  · funext k
    change (merge i a w k).2 = merge i a.2 (fun j => (w j).2) k
    by_cases h : k = i
    · subst k; simp only [merge_self]
    · exact (congrArg Prod.snd (merge_other i a w ⟨k,h⟩)).trans
        (merge_other i a.2 (fun j => (w j).2) ⟨k,h⟩).symm

omit [Fintype T] in
/-- Independent mixing of the two local private input kernels. -/
theorem rectLaw_mix_product {U V : Type} [Fintype U] [Fintype V]
    (l : U → ℝ) (r : V → ℝ) (f : U → X → ℝ) (g : V → Z → ℝ)
    {p : X → Z → T} (hp : Rectangular p) :
    rectLaw (mixture l f) (mixture r g) p =
      fun t => ∑ u, l u * (∑ v, r v * rectLaw (f u) (g v) p t) := by
  rw [rectLaw_mix_left (μ := l) f _ hp]
  funext t
  unfold mixture
  refine Finset.sum_congr rfl fun u _ => congrArg (l u * ·) ?_
  calc
    _ = rectLaw (mixture r g) (f u) (fun z x => p x z) t :=
      congrFun (rectLaw_swap (f u) (mixture r g) p) t
    _ = ∑ v, r v * rectLaw (g v) (f u) (fun z x => p x z) t :=
      congrFun (rectLaw_mix_left (μ := r) g (f u) hp.swap) t
    _ = _ := Finset.sum_congr rfl fun v _ =>
      congrArg (r v * ·) (congrFun (rectLaw_swap (f u) (g v) p).symm t)

omit [Fintype R] in
/-- Actual local decoders for a child. The argument s contains the
other children's latent values, but never the external child's latent
value. Both decoders sample independent raw inputs of all other children
at zero, then run the parent's local decoder. -/
def embedKernels (D : InputFamily Θ I J)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) : LocalKernels (Seed ι Θ R) I J X Z where
  f s a := mixture (prodMass (fun j => D.left false (s.2.1 j)))
    (fun w => κ.f s.2.2 (merge s.1 a w))
  g s b := mixture (prodMass (fun j => D.right false (s.2.1 j)))
    (fun w => κ.g s.2.2 (merge s.1 b w))
  f_law s _a := (prodLaw (fun j => D.left_law false (s.2.1 j))).mix (fun _ => κ.f_law ..)
  g_law s _b := (prodLaw (fun j => D.right_law false (s.2.1 j))).mix (fun _ => κ.g_law ..)

/- Pointwise equality between the implemented two independent local
decoders and the abstract insertion channel on the pair of raw inputs.
The law at the externally supplied coordinate is irrelevant. -/
omit [Fintype R] [Fintype T] in
theorem run_inserted (D : InputFamily Θ I J)
    (κ : LocalKernels R (ι → I) (ι → J) X Z)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r))
    (s : Seed ι Θ R) (a : I × J) (μ : ι → I × J → ℝ)
    (hrest : ∀ (j : {j : ι // j ≠ s.1}) (x : I × J),
      μ j.1 x = D.left false (s.2.1 j) x.1 * D.right false (s.2.1 j) x.2) :
    (embedKernels D κ).run (fun s => p s.2.2) s a =
      insertedChannel μ (fun x => κ.run p s.2.2 (arrayEquiv ι I J x)) s.1 a := by
  funext y
  change rectLaw (mixture (prodMass (fun j => D.left false (s.2.1 j)))
      (fun w => κ.f s.2.2 (merge s.1 a.1 w)))
    (mixture (prodMass (fun j => D.right false (s.2.1 j)))
      (fun w => κ.g s.2.2 (merge s.1 a.2 w))) (p s.2.2) y = _
  rw [rectLaw_mix_product _ _ _ _ (hp s.2.2)]
  unfold insertedChannel
  rw [← Equiv.sum_comp (arrayEquiv {j : ι // j ≠ s.1} I J).symm]
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  change prodMass (fun j => D.left false (s.2.1 j)) w *
    (prodMass (fun j => D.right false (s.2.1 j)) v *
      rectLaw (κ.f s.2.2 (merge s.1 a.1 w)) (κ.g s.2.2 (merge s.1 a.2 v)) (p s.2.2) y) =
    restMass μ s.1 (fun j => (w j,v j)) *
      κ.run p s.2.2 (arrayEquiv ι I J (merge s.1 a (fun j => (w j,v j)))) y
  rw [merge_pairs]
  simp only [LocalKernels.run,restMass,hrest,Finset.prod_mul_distrib,prodMass]
  ring

end ChildSampling

namespace Rounds
variable {R S X Z P C A B : Type}

/-- Change only the public seed used by an existing protocol. -/
def seedMap (π : Rounds R X Z P C A B) (f : S → R) : Rounds S X Z P C A B where
  pre s := π.pre (f s)
  short i s := π.short i (f s)
  sendA i s := π.sendA i (f s)
  sendB i s := π.sendB i (f s)
  pre_rect s := π.pre_rect (f s)
  short_rect i s := π.short_rect i (f s)

theorem seedMap_trace (π : Rounds R X Z P C A B) (f : S → R) (i : Nat) (s : S) :
    (π.seedMap f).trace i s = π.trace i (f s) := by
  funext x z
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [trace]
    rw [ih]
    rfl

end Rounds

end
end Reach285
