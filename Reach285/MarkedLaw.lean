import Reach285.BaseInputs

/-! Factor the finite law while keeping all non-probed free bits random.
The rectangular transcript is the only hypothesis about the protocol. -/
namespace Reach285
noncomputable section
open Matching OutputGap

variable {d : Nat} {X Z T M : Type} [Fintype X] [Fintype Z] [Fintype M]
variable {P : X → Z → T}

theorem marked_rect_mixture (m : Config d) (f : Config d → X → ℝ)
    (g : Config d → Z → ℝ) (hP : Rectangular P) :
    mixture (prior d) (fun x => rectLaw (f (alice m x)) (g (bob m x)) P) =
      rectLaw (mixture (prior d) (fun x => f (alice m x)))
              (mixture (prior d) (fun x => g (bob m x))) P := by
  funext t
  simp only [mixture, rectLaw_factor hP]
  rw [massOn_mixture, massOn_mixture]
  exact marked_independent m (fun u => massOn (f u) (leftOK P t))
    (fun u => massOn (g u) (rightOK P t))

theorem massOn_mix {μ : M → ℝ} (f : M → X → ℝ) (E : X → Prop) :
    massOn (mixture μ f) E = ∑ b, μ b * massOn (f b) E := by
  classical
  unfold massOn mixture
  have he (x : X) : (if E x then ∑ b, μ b * f b x else 0) =
      ∑ b, μ b * (if E x then f b x else 0) := by
    by_cases hx : E x <;> simp [hx]
  simp only [he, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem rectLaw_mix_left {μ : M → ℝ} (f : M → X → ℝ) (ν : Z → ℝ)
    (hP : Rectangular P) :
    rectLaw (mixture μ f) ν P = mixture μ (fun b => rectLaw (f b) ν P) := by
  funext t
  rw [rectLaw_factor hP, massOn_mix, Finset.sum_mul]
  simp only [mixture, rectLaw_factor hP, mul_assoc]

/-- Common setting of the two marked pairs. The marks themselves are not
included in the resulting private inputs. -/
def pin {G : Nat} (h y : Reweight.Site G) (a b : TwoSite.Pair) (x : Config G) : Config G :=
  put y.1 y.2 b (put h.1 h.2 a x)

theorem pin_comm {G : Nat} {h y : Reweight.Site G}
    (hr : h.1 ≠ y.1) (hc : h.2 ≠ y.2) (a b : TwoSite.Pair) (x : Config G) :
    pin h y a b x = pin y h b a x := by
  funext i
  apply Prod.ext
  · by_cases h₁ : i = h.1 <;> by_cases h₂ : i = y.1
    · exact (hr (h₁.symm.trans h₂)).elim
    · simp [pin,put,h₁,hr]
    · simp [pin,put,h₂,Ne.symm hr]
    · simp [pin,put,h₁,h₂]
  · by_cases h₁ : i = h.2 <;> by_cases h₂ : i = y.2
    · exact (hc (h₁.symm.trans h₂)).elim
    · simp [pin,put,h₁,hc]
    · simp [pin,put,h₂,Ne.symm hc]
    · simp [pin,put,h₁,h₂]

theorem pin_shrink {d : Nat} (h : Reweight.Site (d+1)) (k : Reweight.Site d)
    (a b : TwoSite.Pair) (m : Config (d+1)) :
    pin h (Reweight.inactive h k) a b m = extend h a (put k.1 k.2 b (shrink h m)) := by
  rw [extend_put]
  unfold pin
  have hm := extend_shrink h m
  conv_lhs => rw [← hm]
  rw [put_extend_active]

theorem setEntry_comm {G : Nat} {h y : Reweight.Site G} (hxy : h ≠ y)
    (a b : Bool) (x : MatrixIn G) :
    setEntry h a (setEntry y b x) = setEntry y b (setEntry h a x) := by
  funext i
  by_cases hi : i = h <;> by_cases hj : i = y
  · exact (hxy (hi.symm.trans hj)).elim
  · simp [setEntry,hi,hxy]
  · simp [setEntry,hj,Ne.symm hxy]
  · simp [setEntry,hi,hj]

end
end Reach285
