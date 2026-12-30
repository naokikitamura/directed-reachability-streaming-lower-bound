import Reach285.ChildSampling
import Reach285.RoundBudget

/-! v7 p.9 Lemma 4. All children have the *same* distribution pair.
The target index is uniform; the external child's actual latent value
fills precisely the missing entry of the analyst's latent vector. -/
namespace Reach285
noncomputable section
open Independent ChildProduct ChildSampling OutputGap

namespace OrFamily
variable {ι Θ I J R X Z T : Type} [Fintype ι] [DecidableEq ι] [Fintype Θ]
  [Fintype I] [Fintype J] [Fintype R] [Fintype X] [Fintype Z] [Fintype T]

def active (i j : ι) (z : Bool) : Bool := if j = i then z else false

omit [Fintype ι] in
theorem active_self (i : ι) (z : Bool) : active i i z = z := by simp [active]
omit [Fintype ι] in
theorem active_other {i j : ι} (h : j ≠ i) (z : Bool) : active i j z = false := by simp [active,h]
omit [Fintype ι] in
theorem active_zero (i j : ι) : active i j false = false := by simp [active]

def family (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι) :
    InputFamily (ι × (ι → Θ)) (ι → I) (ι → J) where
  latent t := uniform ι t.1 * prodMass (fun _ => D.latent) t.2
  left z t := prodMass (fun j => D.left (active t.1 j z) (t.2 j))
  right z t := prodMass (fun j => D.right (active t.1 j z) (t.2 j))
  latent_law := product_law (uniform_law hι) (prodLaw (fun _ => D.latent_law))
  left_law _z _t := prodLaw (fun _j => D.left_law _ _)
  right_law _z _t := prodLaw (fun _j => D.right_law _ _)

def childLaws (D : InputFamily Θ I J) (z : Bool) (i : ι) (θ : ι → Θ) (j : ι) : I × J → ℝ :=
  D.raw (active i j z) (θ j)

def zeroLaws (D : InputFamily Θ I J) (θ : ι → Θ) (j : ι) : I × J → ℝ := D.raw false (θ j)

omit [Fintype ι] in
theorem childLaws_zero (D : InputFamily Θ I J) (i : ι) (θ : ι → Θ) :
    childLaws D false i θ = zeroLaws D θ := by
  funext j a
  rw [childLaws,active_zero]
  rfl

/-- Product raw distribution before separating the two parties' arrays. -/
theorem raw_relabel (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (z : Bool) (i : ι) (θ : ι → Θ) (x : ι → I × J) :
    (family D hι).raw z (i,θ) (arrayEquiv ι I J x) = prodMass (childLaws D z i θ) x := by
  exact (prodMass_pairs (fun j => D.left (active i j z) (θ j))
    (fun j => D.right (active i j z) (θ j)) x).symm

def channel (κ : LocalKernels R (ι → I) (ι → J) X Z) (p : R → X → Z → T) (r : R)
    (x : ι → I × J) : T → ℝ := κ.run p r (arrayEquiv ι I J x)

omit [Fintype ι] [DecidableEq ι] [Fintype I] [Fintype J] [Fintype R] in
theorem channel_law (κ : LocalKernels R (ι → I) (ι → J) X Z) (p : R → X → Z → T) (r : R)
    (x : ι → I × J) : IsLaw (channel κ p r x) := κ.run_law _ _ _

def plainContext (D : InputFamily Θ I J) (ν : R → ℝ) (t : (ι → Θ) × R) : ℝ :=
  prodMass (fun _ => D.latent) t.1 * ν t.2

theorem plainContext_law (D : InputFamily Θ I J) {ν : R → ℝ} (hν : IsLaw ν) :
    IsLaw (plainContext (ι := ι) D ν) := product_law (prodLaw (fun _ => D.latent_law)) hν

omit [Fintype R] in
theorem context_relabel (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (ν : R → ℝ) (t : Θ × Seed ι Θ R) :
    D.context (seedLaw D ν) t = (family D hι).context ν (contextEquiv ι Θ R t) := by
  rcases t with ⟨θ,⟨i,w,r⟩⟩
  change D.latent θ * (uniform ι i * (prodMass (fun _ => D.latent) w * ν r)) =
    (uniform ι i * prodMass (fun _ => D.latent) (merge i θ w)) * ν r
  rw [prodMass_merge]
  unfold restMass prodMass
  ring

omit [Fintype R] [Fintype T] in
/-- This is valid at either input state. The external state is used
only for the supplied child, with all other children drawn at zero.
The parent's latent values are used solely in the analysis. -/
theorem run_relabel (D : InputFamily Θ I J)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (p : R → X → Z → T)
    (hp : ∀ r, Rectangular (p r)) (t : Θ × Seed ι Θ R) (z : Bool) (a : I × J) :
    (embedKernels D κ).run (fun s => p s.2.2) t.2 a =
      insertedChannel (childLaws D z t.2.1 (merge t.2.1 t.1 t.2.2.1))
        (channel κ p t.2.2.2) t.2.1 a := by
  apply run_inserted D κ p hp t.2 a
  intro j x
  unfold childLaws
  rw [active_other j.2,merge_other]
  rfl

omit [Fintype R] [Fintype ι] in
theorem raw_selected (D : InputFamily Θ I J) (t : Θ × Seed ι Θ R) (z : Bool) :
    D.raw z t.1 = childLaws D z t.2.1 (merge t.2.1 t.1 t.2.2.1) t.2.1 := by
  unfold childLaws
  rw [active_self,merge_self]

/-- Information under an equivalent raw-input representation. -/
theorem info_relabel {U V : Type} [Fintype U] [Fintype V] (e : U ≃ V)
    (μ : V → ℝ) (K : V → T → ℝ) :
    infoBits μ K = infoBits (fun u => μ (e u)) (fun u => K (e u)) := by
  have hm : mixture (fun u => μ (e u)) (fun u => K (e u)) = mixture μ K := by
    funext y
    exact Equiv.sum_comp e (fun v => μ v * K v y)
  unfold infoBits
  rw [hm]
  exact (Equiv.sum_comp e (fun v => μ v * klBits (K v) (mixture μ K))).symm

omit [Fintype R] in
theorem parent_info (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (p : R → X → Z → T)
    (z : Bool) (i : ι) (θ : ι → Θ) (r : R) :
    infoBits ((family D hι).raw z (i,θ)) (κ.run p r) =
      infoBits (prodMass (childLaws D z i θ)) (channel κ p r) := by
  rw [info_relabel (arrayEquiv ι I J)]
  simp_rw [raw_relabel]
  rfl

omit [Fintype R] [Fintype T] in
theorem parent_mix (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (p : R → X → Z → T)
    (z : Bool) (i : ι) (θ : ι → Θ) (r : R) :
    mixture ((family D hι).raw z (i,θ)) (κ.run p r) =
      mixture (prodMass (childLaws D z i θ)) (channel κ p r) := by
  funext y
  unfold mixture
  rw [← Equiv.sum_comp (arrayEquiv ι I J)]
  simp_rw [raw_relabel]
  rfl

omit [Fintype R] [Fintype T] in
/-- Child observation law after relabeling all latent/public context.
This retains the selected index and every parent's latent coordinate;
it is not a TV estimate that would forget information. -/
theorem obs_relabel (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (ν : R → ℝ)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r)) (z : Bool) :
    D.obs (embedKernels D κ) (seedLaw D ν) (fun s => p s.2.2) z =
      fun t => (family D hι).obs κ ν p z (contextEquiv ι Θ R t.1,t.2) := by
  funext t
  unfold InputFamily.obs tagged
  rw [context_relabel D hι ν]
  apply congrArg ((family D hι).context ν (contextEquiv ι Θ R t.1) * ·)
  change mixture (D.raw z t.1.1) ((embedKernels D κ).run (fun s => p s.2.2) t.1.2) t.2 =
    mixture ((family D hι).raw z (contextEquiv ι Θ R t.1).1) (κ.run p (contextEquiv ι Θ R t.1).2) t.2
  rw [raw_selected D t.1 z]
  have hk : (embedKernels D κ).run (fun s => p s.2.2) t.1.2 =
      insertedChannel (childLaws D z t.1.2.1 (merge t.1.2.1 t.1.1 t.1.2.2.1))
        (channel κ p t.1.2.2.2) t.1.2.1 := funext (run_relabel D κ p hp t.1 z)
  rw [hk,inserted_mix]
  exact congrFun (parent_mix D hι κ p z t.1.2.1 _ t.1.2.2.2).symm t.2

theorem tv_relabel (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (ν : R → ℝ)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r)) :
    tv (D.obs (embedKernels D κ) (seedLaw D ν) (fun s => p s.2.2) false)
       (D.obs (embedKernels D κ) (seedLaw D ν) (fun s => p s.2.2) true) =
    tv ((family D hι).obs κ ν p false) ((family D hι).obs κ ν p true) := by
  rw [obs_relabel D hι κ ν p hp,obs_relabel D hι κ ν p hp]
  exact tv_equiv_output
    (Equiv.prodCongr (contextEquiv ι Θ R).symm (Equiv.refl T)) _ _

/-- Parent's zero-input budget does not depend on the selected index.
Averaging over the uniform index yields the unselected product budget. -/
theorem parent_budget (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (ν : R → ℝ)
    (p : R → X → Z → T) :
    (family D hι).budget κ ν p =
      condInfoBits (plainContext D ν) (fun t => prodMass (zeroLaws D t.1))
        (fun t => channel κ p t.2) := by
  unfold InputFamily.budget condInfoBits
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type (α₁ := ι) (α₂ := ι → Θ)]
  simp only [parent_info,childLaws_zero]
  have he (i : ι) (θ : ι → Θ) (r : R) :
      (family D hι).context ν ((i,θ),r) =
        uniform ι i * plainContext D ν (θ,r) := by
    change (uniform ι i * prodMass (fun _ => D.latent) θ) * ν r = _
    unfold plainContext
    ring
  simp only [he,mul_assoc,← Finset.mul_sum]
  rw [← Finset.sum_mul,(uniform_law hι).mass,one_mul]
  rw [Fintype.sum_prod_type]

omit [Fintype R] in
theorem child_info_relabel (D : InputFamily Θ I J)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (p : R → X → Z → T)
    (hp : ∀ r, Rectangular (p r)) (t : Θ × Seed ι Θ R) :
    infoBits (D.raw false t.1) ((embedKernels D κ).run (fun s => p s.2.2) t.2) =
      infoBits (zeroLaws D (merge t.2.1 t.1 t.2.2.1) t.2.1)
        (insertedChannel (zeroLaws D (merge t.2.1 t.1 t.2.2.1))
          (channel κ p t.2.2.2) t.2.1) := by
  rw [raw_selected D t false,childLaws_zero]
  have hk : (embedKernels D κ).run (fun s => p s.2.2) t.2 =
      insertedChannel (childLaws D false t.2.1 (merge t.2.1 t.1 t.2.2.1))
        (channel κ p t.2.2.2) t.2.1 := funext (run_relabel D κ p hp t false)
  rw [hk,childLaws_zero]

/-- Exact average of the coordinate information of the zero parent law.
The averaging is inside a single simulated child protocol, including
one independent public draw of the selected index. -/
theorem child_budget_average (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (ν : R → ℝ)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r)) :
    D.budget (embedKernels D κ) (seedLaw D ν) (fun s => p s.2.2) =
      (∑ i : ι, condInfoBits (plainContext D ν) (fun t => zeroLaws D t.1 i)
        (fun t => insertedChannel (zeroLaws D t.1) (channel κ p t.2) i)) / Fintype.card ι := by
  let f := fun t : (ι × (ι → Θ)) × R => (family D hι).context ν t *
      infoBits (zeroLaws D t.1.2 t.1.1)
        (insertedChannel (zeroLaws D t.1.2) (channel κ p t.2) t.1.1)
  unfold InputFamily.budget condInfoBits
  calc
    _ = ∑ t : Θ × Seed ι Θ R, f (contextEquiv ι Θ R t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [context_relabel D hι ν,child_info_relabel D κ p hp]
      rfl
    _ = ∑ t, f t := Equiv.sum_comp _ _
    _ = _ := by
      simp only [f,Fintype.sum_prod_type (α₁ := ι × (ι → Θ)) (α₂ := R),
        Fintype.sum_prod_type (α₁ := ι) (α₂ := ι → Θ)]
      have he (i : ι) (θ : ι → Θ) (r : R) :
          (family D hι).context ν ((i,θ),r) =
            (1 / (Fintype.card ι : ℝ)) * plainContext D ν (θ,r) := by
        change (uniform ι i * prodMass (fun _ => D.latent) θ) * ν r = _
        unfold uniform plainContext
        ring
      simp only [he,mul_assoc,← Finset.mul_sum]
      simp only [Fintype.sum_prod_type (α₁ := ι → Θ) (α₂ := R),one_div]
      ring

/-- Every prefix costs at most M/b in the child simulation. -/
theorem child_budget_le (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (κ : LocalKernels R (ι → I) (ι → J) X Z) (ν : R → ℝ) (hν : IsLaw ν)
    (p : R → X → Z → T) (hp : ∀ r, Rectangular (p r)) :
    D.budget (embedKernels D κ) (seedLaw D ν) (fun s => p s.2.2) ≤
      (family D hι).budget κ ν p / Fintype.card ι := by
  classical
  rw [child_budget_average D hι κ ν p hp,parent_budget]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [condInfoBits,inserted_info]
  exact sum_condInfoBits_le (A := fun _ : ι => I × J) (plainContext D ν)
    (fun t => zeroLaws D t.1) (fun t => channel κ p t.2)
    (plainContext_law D hν).nonneg (fun t j => (D.raw_law false (t.1 j)).nonneg)
    (fun t x => (channel_law κ p t.2 x).nonneg)

/-- v7 Lemma 4 (communication statement): identical child distribution
pairs, one uniformly chosen child receives state z, other children zero.
A single child protocol works at the averaged information budget for
*all* prefixes simultaneously. -/
theorem lemma4 (D : InputFamily Θ I J) (hι : 0 < Fintype.card ι)
    (u r : Nat) (M : Nat → ℝ) (eps : ℝ)
    (h : Hu D u r (fun i => M i / Fintype.card ι) eps) :
    Hu (family D hι) u r M eps := by
  intro R X Z P C A B _ _ _ _ _ _ _ ν κ π hν hu hM
  let κ' := embedKernels D κ
  let π' := π.seedMap (fun s : Seed ι Θ R => s.2.2)
  have he (i : Nat) : π'.trace i = fun s => π.trace i s.2.2 :=
    funext (π.seedMap_trace (fun s : Seed ι Θ R => s.2.2) i)
  have hν' : IsLaw (seedLaw (ι := ι) D ν) := seedLaw_law D hν hι
  have hb (i : Nat) (hi : i ≤ r) :
      D.budget κ' (seedLaw D ν) (π'.trace i) ≤ M i / Fintype.card ι := by
    rw [he]
    exact (child_budget_le D hι κ ν hν (π.trace i) (π.prefix_rect i)).trans
      (div_le_div_of_nonneg_right (hM i hi) (by positivity))
  have hh := h (Seed ι Θ R) X Z P C A B (seedLaw D ν) κ' π' hν' hu hb
  rw [he,tv_relabel D hι κ ν (π.trace r) (π.prefix_rect r)] at hh
  exact hh

end OrFamily

end
end Reach285
