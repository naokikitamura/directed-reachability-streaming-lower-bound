import Reach285.OutputGap

/-!
v7, page 5. The row and column of the auxiliary position are forgotten
before the total variation estimate. Here d is the number of *inactive*
indices on each side. The hypotheses are pointwise in the original fixed
position and answer, so there is no averaging over different answers.
-/
namespace Reach285.Reweight
noncomputable section
open Reach285.OutputGap

abbrev Site (d : Nat) := Fin d × Fin d

variable {Ω : Type*} [Fintype Ω] {d : Nat}

def mean (μ f : Ω → ℝ) : ℝ := ∑ w, μ w * f w

theorem mean_sum {I : Type*} [Fintype I] (μ : Ω → ℝ) (f : I → Ω → ℝ) :
    mean μ (fun w => ∑ i, f i w) = ∑ i, mean μ (f i) := by
  unfold mean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mean_scale (μ : Ω → ℝ) (c : ℝ) (f : Ω → ℝ) :
    mean μ (fun w => c * f w) = c * mean μ f := by
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

def joint (x y : Site d) : ℝ :=
  if x = y then 1 / 32
  else if x.1 = y.1 ∨ x.2 = y.2 then 4 / 1024 else 1 / 1024

/-- The diagonal and the two kinds of overlap. No higher moments are needed. -/
structure Moments (μ : Ω → ℝ) (E : Site d → Ω → ℝ) : Prop where
  first : ∀ x, mean μ (E x) = 1 / 32
  second : ∀ x y, mean μ (fun w => E x w * E y w) = joint x y

theorem joint_expand (x y : Site d) :
    joint x y = 1/1024 + (if x.1 = y.1 then 3/1024 else 0) +
      (if x.2 = y.2 then 3/1024 else 0) + (if x = y then 25/1024 else 0) := by
  by_cases h : x.1 = y.1 <;> by_cases k : x.2 = y.2 <;>
    norm_num [joint, Prod.ext_iff, h, k]

/-- Summing over one site uses ordered pairs, including the site itself.
No division by d-1 or case split at d=1 occurs. -/
theorem joint_sum (x : Site d) :
    ∑ y, joint x y = ((d:ℝ)^2 + 6*d + 25) / 1024 := by
  simp only [joint_expand, Finset.sum_add_distrib, Fintype.sum_ite_eq]
  have hr : (∑ y : Site d, if x.1 = y.1 then (3:ℝ)/1024 else 0) = d*(3:ℝ)/1024 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp
    ring
  have hc : (∑ y : Site d, if x.2 = y.2 then (3:ℝ)/1024 else 0) = d*(3:ℝ)/1024 := by
    rw [Fintype.sum_prod_type]
    simp
    ring
  rw [hr, hc]
  simp only [Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

def weight (E : Site d → Ω → ℝ) (w : Ω) : ℝ :=
  32 / (d:ℝ)^2 * (∑ x, E x w)

def weighted (μ : Ω → ℝ) (E : Site d → Ω → ℝ) (w : Ω) : ℝ := μ w * weight E w

omit [Fintype Ω] in
theorem weighted_nonneg {μ : Ω → ℝ} {E : Site d → Ω → ℝ} (hm : ∀ w, 0 ≤ μ w)
    (hE : ∀ x w, 0 ≤ E x w) (w : Ω) : 0 ≤ weighted μ E w :=
  mul_nonneg (hm w) (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hE x w))

variable {μ : Ω → ℝ} {E : Site d → Ω → ℝ}

omit [Fintype Ω] in
/-- Each law conditioned on one auxiliary event has density 32 times
its indicator. Its average over sites is exactly the reweighted law. -/
theorem weighted_eq_mixture (μ : Ω → ℝ) (E : Site d → Ω → ℝ) (w : Ω) :
    weighted μ E w = (∑ x, μ w * (32 * E x w)) / (d:ℝ)^2 := by
  rw [weighted, weight, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem conditioned_mass (h : Moments μ E) (x : Site d) :
    ∑ w, μ w * (32 * E x w) = 1 := by
  change mean μ (fun w => 32 * E x w) = 1
  rw [mean_scale, h.first]
  norm_num

theorem mean_weight (hd : 0 < d) (h : Moments μ E) :
    mean μ (weight E) = 1 := by
  have h0 : (d:ℝ) ≠ 0 := by positivity
  unfold weight
  rw [mean_scale, mean_sum]
  simp only [h.first, Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp

theorem weighted_mass (hd : 0 < d) (h : Moments μ E) : ∑ w, weighted μ E w = 1 :=
  mean_weight hd h

theorem second_weight (hd : 0 < d) (h : Moments μ E) :
    mean μ (fun w => (weight E w)^2) = ((d:ℝ)^2 + 6*d + 25)/(d:ℝ)^2 := by
  have h0 : (d:ℝ) ≠ 0 := by positivity
  have hex (w : Ω) : (weight E w)^2 =
      (32 / (d:ℝ)^2)^2 * ∑ x, ∑ y, E x w * E y w := by
    rw [weight, mul_pow, pow_two (∑ x, E x w), Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [hex]
  rw [mean_scale]
  simp only [mean_sum, h.second, joint_sum]
  simp only [Finset.sum_const, Finset.card_univ, Site, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  field_simp
  ring

theorem variance_weight (hd : 0 < d) (hm : ∑ w, μ w = 1) (h : Moments μ E) :
    mean μ (fun w => (weight E w - 1)^2) = (6*(d:ℝ)+25)/(d:ℝ)^2 := by
  have h0 : (d:ℝ) ≠ 0 := by positivity
  calc
    _ = mean μ (fun w => (weight E w)^2) - 2 * mean μ (weight E) + ∑ w, μ w := by
      unfold mean
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [second_weight hd h, mean_weight hd h, hm]
      field_simp
      ring

/-- Weighted Cauchy–Schwarz on a finite probability space. -/
theorem mean_abs_le (hn : ∀ w, 0 ≤ μ w) (hm : ∑ w, μ w = 1) (f : Ω → ℝ) :
    mean μ (fun w => |f w|) ≤ Real.sqrt (mean μ (fun w => (f w)^2)) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun w => Real.sqrt (μ w)) (fun w => Real.sqrt (μ w) * |f w|)
  simp only [← mul_assoc, ← sq, Real.sq_sqrt (hn _), mul_pow, sq_abs, hm, one_mul] at hc
  exact Real.le_sqrt_of_sq_le hc

theorem tv_weighted_eq (hn : ∀ w, 0 ≤ μ w) (E : Site d → Ω → ℝ) :
    tv (weighted μ E) μ = mean μ (fun w => |weight E w - 1|) / 2 := by
  unfold tv mean
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [weighted, show μ w * weight E w - μ w = μ w * (weight E w - 1) by ring,
    abs_mul, abs_of_nonneg (hn w)]

theorem tv_weighted (hd : 0 < d) (hn : ∀ w, 0 ≤ μ w) (hm : ∑ w, μ w = 1)
    (h : Moments μ E) :
    tv (weighted μ E) μ ≤ Real.sqrt ((6*(d:ℝ)+25)/(d:ℝ)^2) / 2 := by
  rw [tv_weighted_eq hn, ← variance_weight hd hm h]
  exact div_le_div_of_nonneg_right (mean_abs_le hn hm _) (by norm_num)

/-- The two answer laws are charged separately, using identical d. -/
theorem tv_weighted_pair {Ω' : Type*} [Fintype Ω'] {ν : Ω' → ℝ} {F : Site d → Ω' → ℝ}
    (hd : 0 < d) (hn : ∀ w, 0 ≤ μ w) (hm : ∑ w, μ w = 1) (h : Moments μ E)
    (hn' : ∀ w, 0 ≤ ν w) (hm' : ∑ w, ν w = 1) (h' : Moments ν F) :
    tv (weighted μ E) μ + tv (weighted ν F) ν ≤ Real.sqrt (6*(d:ℝ)+25) / d := by
  apply (add_le_add (tv_weighted hd hn hm h) (tv_weighted hd hn' hm' h')).trans
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  linarith

end
end Reach285.Reweight
