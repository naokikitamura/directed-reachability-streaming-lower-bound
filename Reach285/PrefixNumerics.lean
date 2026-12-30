import Reach285.ConcreteSamples

/-! p.17, equation (12). Use the slightly larger fixed dyadic multiplier
2^3637 instead of J = 512 F/t. All inequalities below hold at every
prefix. The dyadic vertex budgets are exact on our subsequence. -/
namespace Reach285.RecGraph
noncomputable section

def growth : ℝ := (2:ℝ)^3637

theorem cast_pow_two {v e : Nat} (h : v = 2^e) : (v:ℝ) = (2:ℝ)^e := by
  rw [h,Nat.cast_pow,Nat.cast_ofNat]

theorem growth_bound_nat : 512*F H0 ≤ candidates0*2^3637 := by
  have hF := mul_powers2 512 (F H0) 9 35876 (by decide) F0
  have ht := Nat.mul_le_mul_right (2^3637) candidates_bound
  have hpow := pow_two_mul 32248 3637
  -- Both total exponents are 35885.
  exact hF.le.trans (hpow.ge.trans ht)

theorem growth_pos : 0 < growth := pow_pos (by norm_num) _

theorem growth_ge_one : 1 ≤ growth := one_le_pow₀ (by norm_num)

theorem count_cast_pos : 0 < (candidates0:ℝ) := Nat.cast_pos.mpr candidates_pos

theorem d_cast_pos : 0 < (d H0:ℝ) := Nat.cast_pos.mpr (pow_pos H0_pos _)

theorem F_cast_pos : 0 < (F H0:ℝ) := by
  rw [cast_pow_two F0]
  positivity

theorem growth_bound : 512*(F H0:ℝ)/(candidates0:ℝ) ≤ growth := by
  apply (div_le_iff₀ count_cast_pos).mpr
  have h := Nat.cast_le (α := ℝ).mpr growth_bound_nat
  push_cast at h
  change 512*(F H0:ℝ) ≤ growth*(candidates0:ℝ)
  unfold growth
  linarith [h]

theorem growth_exponent (k q : Nat) (h : q ≤ 4*k) : 3637*q ≤ 16384*k := by omega

theorem two_pow_mono {a b : Nat} (h : a ≤ b) : (2:ℝ)^a ≤ (2:ℝ)^b :=
  pow_le_pow_right₀ (by norm_num) h

theorem two_pow_pos (a : Nat) : 0 < (2:ℝ)^a := pow_pos (by norm_num) _

def boundRatio (k q D : Nat) : ℝ :=
  (2:ℝ)^(8192*k+3637*q) / (2:ℝ)^(32768*min D k)

theorem boundRatio_pos (k q D : Nat) : 0 < boundRatio k q D :=
  div_pos (two_pow_pos _) (two_pow_pos _)

theorem boundRatio_succ (k q D : Nat) :
    boundRatio k (q+1) D = growth*boundRatio k q D := by
  have he : 8192*k+3637*(q+1) = 8192*k+3637*q+3637 := by omega
  unfold boundRatio growth
  rw [he,pow_add]
  ring

theorem boundRatio_advance (k q D : Nat) :
    growth/(d H0:ℝ)*boundRatio k q D ≤ boundRatio k (q+1) (D+1) := by
  rw [boundRatio_succ]
  unfold boundRatio
  have hm : 32768*min (D+1) k ≤ 32768*min D k+32768 := by omega
  have hp := two_pow_mono hm
  rw [pow_add] at hp
  have hd : (d H0:ℝ) = (2:ℝ)^32768 := cast_pow_two d0
  rw [← hd] at hp
  have h0 := two_pow_pos (32768*min D k)
  have h1 := two_pow_pos (32768*min (D+1) k)
  have h2 := two_pow_pos (8192*k+3637*q)
  have h := div_le_div_of_nonneg_left h2.le h1 hp
  rw [← div_div] at h
  calc
    growth / (d H0:ℝ) * ((2:ℝ)^(8192*k+3637*q)/(2:ℝ)^(32768*min D k)) =
        growth * (((2:ℝ)^(8192*k+3637*q)/(2:ℝ)^(32768*min D k))/(d H0:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h growth_pos.le

theorem Node.W_pos (s : Node) : 0 < (s.W:ℝ) :=
  Nat.cast_pos.mpr (Nat.pow_pos (by decide))

theorem GoodNode.W_lower_real {k : Nat} {s : Node} (g : GoodNode k s) :
    (2:ℝ)^(65536*k) ≤ (s.W:ℝ) := by exact_mod_cast g.W_lower

theorem GoodNode.left_exact_real {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) :
    (s.left.W:ℝ)*(64*(d H0:ℝ)*(F H0:ℝ)) = (s.W:ℝ) := by
  exact_mod_cast g.left_exact hl

theorem GoodNode.right_exact_real {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) :
    ((s.right k).W:ℝ)*(64*(F H0:ℝ)) = (s.W:ℝ) := by
  exact_mod_cast g.right_exact hl

def Ainfo (M : Nat → ℝ) (i : Nat) : ℝ :=
  M i / ((d H0:ℝ)*(candidates0:ℝ))

def Binfo (k : Nat) (s : Node) (M : Nat → ℝ) (i : Nat) : ℝ :=
  if i ≤ Schedule.cut s.clock then Ainfo M i
  else (2*M i+(shortWidth k:ℝ)+2)/(candidates0:ℝ)

theorem left_ratio {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) (M : Nat → ℝ) (i : Nat) :
    Ainfo M i/(s.left.W:ℝ) = (64*(F H0:ℝ)/(candidates0:ℝ))*(M i/(s.W:ℝ)) := by
  unfold Ainfo
  rw [← g.left_exact_real hl]
  have hd := d_cast_pos.ne'
  have ht := count_cast_pos.ne'
  have hf := F_cast_pos.ne'
  have hw := s.left.W_pos.ne'
  field_simp
  <;> ring

theorem right_ratio_early {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) (M : Nat → ℝ) (i : Nat)
    (hi : i ≤ Schedule.cut s.clock) :
    Binfo k s M i/((s.right k).W:ℝ) =
      (64*(F H0:ℝ)/((d H0:ℝ)*(candidates0:ℝ)))*(M i/(s.W:ℝ)) := by
  rw [Binfo,if_pos hi]
  unfold Ainfo
  rw [← g.right_exact_real hl]
  have hd := d_cast_pos.ne'
  have ht := count_cast_pos.ne'
  have hf := F_cast_pos.ne'
  have hw := (s.right k).W_pos.ne'
  field_simp
  <;> ring

theorem right_ratio_late {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) (M : Nat → ℝ) (i : Nat)
    (hi : Schedule.cut s.clock < i) :
    Binfo k s M i/((s.right k).W:ℝ) =
      (128*(F H0:ℝ)/(candidates0:ℝ))*(M i/(s.W:ℝ)) +
      ((shortWidth k:ℝ)+2)/((candidates0:ℝ)*((s.right k).W:ℝ)) := by
  rw [Binfo,if_neg (not_le.mpr hi),← g.right_exact_real hl]
  have ht := count_cast_pos.ne'
  have hf := F_cast_pos.ne'
  have hw := (s.right k).W_pos.ne'
  field_simp
  <;> ring

theorem nat_le_pow_two (k : Nat) : k ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hp : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega

theorem short_width_bound (k : Nat) (hk : 1 ≤ k) :
    shortWidth k+2 ≤ 2^(32768*k) := by
  have hp : k^2 ≤ (2^k)^2 := Nat.pow_le_pow_left (nat_le_pow_two k) 2
  have h1 : 1 ≤ (2:Nat)^(2*k) := Nat.one_le_pow _ _ (by decide)
  have h2 : k^2 ≤ (2:Nat)^(2*k) := by rwa [←pow_mul,Nat.mul_comm] at hp
  calc
    shortWidth k+2 ≤ 128*2^(2*k) := by unfold shortWidth; omega
    _ = 2^(7+2*k) := mul_powers2 128 _ 7 (2*k) (by decide) rfl
    _ ≤ 2^(32768*k) := Nat.pow_le_pow_right (by decide) (by omega)

theorem additive_bound {k : Nat} {s : Node} (g : GoodNode k s)
    (hk : 1 ≤ k) (D : Nat) :
    ((shortWidth k:ℝ)+2)/((candidates0:ℝ)*(s.W:ℝ)) ≤
      boundRatio k s.q D/2 := by
  have h1 : (1:ℝ) ≤ (candidates0:ℝ) := by exact_mod_cast candidates_pos
  have hW := g.W_lower_real
  have hx : (shortWidth k:ℝ)+2 ≤ (2:ℝ)^(32768*k) := by exact_mod_cast short_width_bound k hk
  have hW' : (2:ℝ)^(65536*k) ≤ (candidates0:ℝ)*(s.W:ℝ) := by nlinarith [s.W_pos]
  have hden : 0 < (candidates0:ℝ)*(s.W:ℝ) := mul_pos count_cast_pos s.W_pos
  have h := div_le_div_of_nonneg_right hx hden.le
  have h' := div_le_div_of_nonneg_left (two_pow_pos (32768*k)).le (two_pow_pos (65536*k)) hW'
  have hpow : (2:ℝ)^(65536*k) = (2:ℝ)^(32768*k)*(2:ℝ)^(32768*k) := by
    rw [←pow_add]
    congr 1
    omega
  have hcancel : (2:ℝ)^(32768*k)/(2:ℝ)^(65536*k) = 1/(2:ℝ)^(32768*k) := by
    rw [hpow]
    have hp := (two_pow_pos (32768*k)).ne'
    field_simp
  have hb : (2:ℝ)^(32768*min D k) ≤ (2:ℝ)^(32768*k) :=
    two_pow_mono (by omega)
  have htop : (2:ℝ) ≤ (2:ℝ)^(8192*k+3637*s.q) := by
    simpa only [pow_one] using (two_pow_mono (a := 1) (b := 8192*k+3637*s.q) (by omega))
  calc
    _ ≤ (2:ℝ)^(32768*k)/(2:ℝ)^(65536*k) := h.trans h'
    _ = 1/(2:ℝ)^(32768*k) := hcancel
    _ ≤ 1/(2:ℝ)^(32768*min D k) :=
      div_le_div_of_nonneg_left (by norm_num) (two_pow_pos _) hb
    _ ≤ boundRatio k s.q D/2 := by
      unfold boundRatio
      have hL := div_le_div_of_nonneg_right htop (two_pow_pos (32768*min D k)).le
      rw [show (2:ℝ)/(2:ℝ)^(32768*min D k) = 2*(1/(2:ℝ)^(32768*min D k)) by ring] at hL
      linarith

/-- A dyadic upper envelope for (12), including the zero initial budget. -/
def PrefixOK (k : Nat) (s : Node) (M : Nat → ℝ) : Prop :=
  M 0 = 0 ∧ ∀ i, 0 < i → i ≤ s.clock.r →
    0 ≤ M i ∧ M i/(s.W:ℝ) ≤ boundRatio k s.q (s.clock.D i)

def rootInfo (k i : Nat) : ℝ :=
  if i = 0 then 0 else ((nRoot k:Nat):ℝ)*(2:ℝ)^(8192*k)

theorem root_info_ok (k : Nat) : PrefixOK k (Node.root k) (rootInfo k) := by
  refine ⟨by simp [rootInfo],?_⟩
  intro i hi hir
  have hne := Nat.ne_of_gt hi
  have hw := (Node.root k).W_pos.ne'
  have he : (nRoot k:ℝ) = ((Node.root k).W:ℝ) := rfl
  rw [rootInfo,if_neg hne,he]
  constructor
  · positivity
  · change ((Node.root k).W:ℝ)*(2:ℝ)^(8192*k)/((Node.root k).W:ℝ) ≤
      boundRatio k 0 0
    simp only [boundRatio,Nat.mul_zero,Nat.add_zero,Nat.zero_min,pow_zero,div_one]
    field_simp
    exact le_rfl

theorem prefix_left {k : Nat} {s : Node} (g : GoodNode k s)
    (hl : Schedule.live k s.clock) {M : Nat → ℝ} (h : PrefixOK k s M) :
    PrefixOK k s.left (Ainfo M) := by
  refine ⟨by unfold Ainfo; rw [h.1,zero_div],?_⟩
  intro i hi hir
  have hir' : i ≤ s.clock.r := hir.trans ((Schedule.cut_le s.clock).trans (Nat.sub_le _ _))
  have hM := h.2 i hi hir'
  have hnon := div_nonneg hM.1 (mul_pos d_cast_pos count_cast_pos).le
  refine ⟨hnon,?_⟩
  change Ainfo M i/(s.left.W:ℝ) ≤ boundRatio k (s.q+1) (s.clock.D i)
  rw [left_ratio g hl,boundRatio_succ]
  have hr : 0 ≤ M i/(s.W:ℝ) := div_nonneg hM.1 s.W_pos.le
  have hF : 0 ≤ 64*(F H0:ℝ)/candidates0 :=
    div_nonneg (mul_nonneg (by norm_num) F_cast_pos.le) count_cast_pos.le
  have hg : 64*(F H0:ℝ)/candidates0 ≤ growth := by
    have h := growth_bound
    have ht := count_cast_pos.ne'
    rw [show (512*(F H0:ℝ)/candidates0) = 8*(64*(F H0:ℝ)/candidates0) by ring] at h
    linarith
  exact (mul_le_mul_of_nonneg_right hg hr).trans (mul_le_mul_of_nonneg_left hM.2 growth_pos.le)

theorem prefix_right {k : Nat} {s : Node} (hk : 1 ≤ k) (g : GoodNode k s)
    (hl : Schedule.live k s.clock) {M : Nat → ℝ} (h : PrefixOK k s M) :
    PrefixOK k (s.right k) (Binfo k s M) := by
  refine ⟨by rw [Binfo,if_pos (Nat.zero_le _)]; unfold Ainfo; rw [h.1,zero_div],?_⟩
  intro i hi hir
  have hM := h.2 i hi hir
  have hr : 0 ≤ M i/(s.W:ℝ) := div_nonneg hM.1 s.W_pos.le
  have hF : 0 ≤ 64*(F H0:ℝ)/candidates0 :=
    div_nonneg (mul_nonneg (by norm_num) F_cast_pos.le) count_cast_pos.le
  have hg : 8*(64*(F H0:ℝ)/candidates0) ≤ growth := by
    have h := growth_bound
    rwa [show (512*(F H0:ℝ)/candidates0) = 8*(64*(F H0:ℝ)/candidates0) by ring] at h
  by_cases hic : i ≤ Schedule.cut s.clock
  · refine ⟨by rw [Binfo,if_pos hic]; exact div_nonneg hM.1 (mul_pos d_cast_pos count_cast_pos).le,?_⟩
    rw [right_ratio_early g hl _ _ hic]
    change _ ≤ boundRatio k (s.q+1) (Schedule.advance s.clock.D (Schedule.cut s.clock) i)
    rw [Schedule.advance,if_pos hic]
    have hcoef : 64*(F H0:ℝ)/((d H0:ℝ)*(candidates0:ℝ)) ≤ growth/(d H0:ℝ) := by
      rw [show 64*(F H0:ℝ)/((d H0:ℝ)*(candidates0:ℝ)) = (64*(F H0:ℝ)/candidates0)/(d H0:ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith : 64*(F H0:ℝ)/candidates0 ≤ growth) d_cast_pos.le
    exact ((mul_le_mul_of_nonneg_right hcoef hr).trans
      (mul_le_mul_of_nonneg_left hM.2 (div_nonneg growth_pos.le d_cast_pos.le))).trans (boundRatio_advance _ _ _)
  · refine ⟨?_,?_⟩
    · rw [Binfo,if_neg hic]
      have hwn : 0 ≤ (shortWidth k:ℝ) := Nat.cast_nonneg _
      exact div_nonneg (by linarith [hM.1]) count_cast_pos.le
    rw [right_ratio_late g hl _ _ (by omega)]
    change _ ≤ boundRatio k (s.q+1) (Schedule.advance s.clock.D (Schedule.cut s.clock) i)
    rw [Schedule.advance,if_neg hic]
    have hcoef : 128*(F H0:ℝ)/candidates0 ≤ growth/2 := by
      rw [show 128*(F H0:ℝ)/candidates0 = 2*(64*(F H0:ℝ)/candidates0) by ring]
      linarith
    have hh := (mul_le_mul_of_nonneg_right hcoef hr).trans
      (mul_le_mul_of_nonneg_left hM.2 (div_nonneg growth_pos.le (by norm_num) : 0 ≤ growth/2))
    have ha := additive_bound (g.right_good hl) hk (s.clock.D i)
    change _ ≤ boundRatio k (s.q+1) (s.clock.D i)/2 at ha
    rw [boundRatio_succ] at ha ⊢
    rw [show growth/2*boundRatio k s.q (s.clock.D i) = growth*boundRatio k s.q (s.clock.D i)/2 by ring] at hh
    linarith

end
end Reach285.RecGraph
