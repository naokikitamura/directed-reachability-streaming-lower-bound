import Reach285.PrefixNumerics

/-! Numerical estimates at the actual terminal nodes of the certified
tree. The same parameter d = floor(W/8)-1 is used by Lemma 2. -/
namespace Reach285.RecGraph
noncomputable section

def Plan.AllPrefixes {k : Nat} {s : Node} : Plan k s → (Nat → ℝ) → Prop
  | .leaf _ _, M => PrefixOK k s M
  | .fork _ _ A B, M =>
    PrefixOK k s M ∧ A.AllPrefixes (Ainfo M) ∧ B.AllPrefixes (Binfo k s M)

theorem Plan.all_prefixes {k : Nat} {s : Node} (hk : 1 ≤ k) (p : Plan k s)
    {M : Nat → ℝ} (h : PrefixOK k s M) : p.AllPrefixes M := by
  induction p generalizing M with
  | leaf g hs => exact h
  | fork g hs A B ihA ihB =>
    exact ⟨h,ihA (prefix_left g hs h),ihB (prefix_right hk g hs h)⟩

theorem root_all_prefixes (k : Nat) (hk : 1 ≤ k) :
    (rootPlan k).AllPrefixes (rootInfo k) :=
  (rootPlan k).all_prefixes hk (root_info_ok k)

theorem boundRatio_upper (k q D : Nat) (h : q ≤ 4*k) :
    boundRatio k q D ≤ (2:ℝ)^(24576*k) := by
  have hd : (1:ℝ) ≤ (2:ℝ)^(32768*min D k) := one_le_pow₀ (by norm_num)
  unfold boundRatio
  have hN := two_pow_pos (8192*k+3637*q)
  have hq : (2:ℝ)^(8192*k+3637*q) ≤ (2:ℝ)^(24576*k) := two_pow_mono (by omega)
  calc
    _ ≤ (2:ℝ)^(8192*k+3637*q)/1 := div_le_div_of_nonneg_left hN.le (by norm_num) hd
    _ ≤ _ := by rwa [div_one]

theorem boundRatio_stopped (k q D : Nat) (h : q ≤ 4*k) (hD : k ≤ D) :
    boundRatio k q D ≤ 1/(2:ℝ)^(8192*k) := by
  unfold boundRatio
  rw [Nat.min_eq_right hD]
  have hp := two_pow_pos (32768*k)
  have hp' := two_pow_pos (8192*k)
  have hn : (2:ℝ)^(8192*k+3637*q) ≤ (2:ℝ)^(24576*k) := two_pow_mono (by omega)
  have he : (2:ℝ)^(32768*k) = (2:ℝ)^(24576*k)*(2:ℝ)^(8192*k) := by
    rw [←pow_add]
    congr 1
    omega
  calc
    _ ≤ (2:ℝ)^(24576*k)/(2:ℝ)^(32768*k) := div_le_div_of_nonneg_right hn hp.le
    _ = 1/(2:ℝ)^(8192*k) := by
      rw [he]
      have h0 := (two_pow_pos (24576*k)).ne'
      field_simp

theorem last_before_bound {k : Nat} {s : Node} (g : GoodNode k s)
    (hs : Schedule.stopped k s.clock) {M : Nat → ℝ} (h : PrefixOK k s M) :
    0 ≤ M (s.clock.r-1) ∧ M (s.clock.r-1)/(s.W:ℝ) ≤ 1/(2:ℝ)^(8192*k) := by
  by_cases hi : s.clock.r-1 = 0
  · rw [hi,h.1,zero_div]
    exact ⟨le_rfl,div_nonneg (by norm_num) (two_pow_pos _).le⟩
  · have hpre := h.2 (s.clock.r-1) (by omega) (Nat.sub_le _ _)
    have hD : k ≤ s.clock.D (s.clock.r-1) := hs.resolve_left (by intro he; rw [he] at hi; exact hi rfl)
    exact ⟨hpre.1,hpre.2.trans (boundRatio_stopped _ _ _ g.depth hD)⟩

theorem last_round_bound {k : Nat} {s : Node} (g : GoodNode k s) {M : Nat → ℝ}
    (h : PrefixOK k s M) :
    0 ≤ M s.clock.r ∧ M s.clock.r/(s.W:ℝ) ≤ (2:ℝ)^(24576*k) := by
  have hM := h.2 _ g.valid.1 le_rfl
  exact ⟨hM.1,hM.2.trans (boundRatio_upper _ _ _ g.depth)⟩

theorem width_poly (k : Nat) (hk : 1 ≤ k) : 4*k*shortWidth k ≤ 2^(32768*k) := by
  have hkpow := nat_le_pow_two k
  have h2 : k^2 ≤ (2:Nat)^(2*k) := by
    have h := Nat.pow_le_pow_left hkpow 2
    rwa [←pow_mul,Nat.mul_comm] at h
  have hpos : 1 ≤ (2:Nat)^(2*k) := Nat.one_le_pow _ _ (by decide)
  have hW : shortWidth k ≤ 128*2^(2*k) := by unfold shortWidth; omega
  have h4 : 4*k ≤ 4*2^k := Nat.mul_le_mul_left _ hkpow
  calc
    4*k*shortWidth k ≤ (4*2^k)*(128*2^(2*k)) := Nat.mul_le_mul h4 hW
    _ = 512*2^k*2^(2*k) := by ring
    _ = 2^(9+k+2*k) := mul_powers3 512 _ _ 9 k (2*k) (by decide) rfl rfl
    _ ≤ 2^(32768*k) := Nat.pow_le_pow_right (by decide) (by omega)

theorem prelude_bound {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    (s.u:ℝ)/(s.W:ℝ) ≤ 1/(2:ℝ)^(8192*k) := by
  have hu : s.u ≤ 2^(32768*k) := g.width.trans
    ((Nat.mul_le_mul_right _ g.depth).trans (width_poly k hk))
  have hu' : (s.u:ℝ) ≤ (2:ℝ)^(32768*k) := by exact_mod_cast hu
  have hp := two_pow_pos (65536*k)
  have hq := two_pow_pos (32768*k)
  have he : (2:ℝ)^(65536*k) = (2:ℝ)^(32768*k)*(2:ℝ)^(32768*k) := by
    rw [←pow_add]
    congr 1
    omega
  calc
    _ ≤ (2:ℝ)^(32768*k)/(s.W:ℝ) := div_le_div_of_nonneg_right hu' s.W_pos.le
    _ ≤ (2:ℝ)^(32768*k)/(2:ℝ)^(65536*k) :=
      div_le_div_of_nonneg_left hq.le hp g.W_lower_real
    _ = 1/(2:ℝ)^(32768*k) := by rw [he]; field_simp [hq.ne']
    _ ≤ 1/(2:ℝ)^(8192*k) :=
      div_le_div_of_nonneg_left (by norm_num) (two_pow_pos _) (two_pow_mono (by omega))

theorem GoodNode.W_32 {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    32 ≤ s.W :=
  (show 32 ≤ (2:Nat)^5 from by decide).trans
    ((Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show 5 ≤ 65536*k by omega)).trans g.W_lower)

theorem GoodNode.base_lower {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    (s.W:ℝ) ≤ 16*(s.base:ℝ) := by
  have hW := g.W_32 hk
  have h : s.W ≤ 16*s.base := by unfold Node.base; omega
  exact_mod_cast h

theorem GoodNode.base_pos {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k) :
    0 < (s.base:ℝ) := Nat.cast_pos.mpr (by have := g.base_ge hk; omega)

theorem leaf_prefix_ratio {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k)
    (hs : Schedule.stopped k s.clock) {M : Nat → ℝ} (h : PrefixOK k s M) :
    (M (s.clock.r-1)+(s.u:ℝ))/(s.base:ℝ) ≤ 32/(2:ℝ)^(8192*k) := by
  have hpre := last_before_bound g hs h
  have hu := prelude_bound g hk
  have hL : (M (s.clock.r-1)+(s.u:ℝ))/(s.W:ℝ) ≤ 2/(2:ℝ)^(8192*k) := by
    rw [add_div]
    exact (add_le_add hpre.2 hu).trans_eq (by ring)
  have hLn : 0 ≤ M (s.clock.r-1)+(s.u:ℝ) := add_nonneg hpre.1 (Nat.cast_nonneg _)
  have hW := g.base_lower hk
  have hb := g.base_pos hk
  have hdiv := div_le_div_of_nonneg_left hLn s.W_pos hW
  have hdiv' : (M (s.clock.r-1)+(s.u:ℝ))/(16*(s.base:ℝ)) ≤ _ := hdiv
  rw [show (M (s.clock.r-1)+(s.u:ℝ))/(16*(s.base:ℝ)) =
      ((M (s.clock.r-1)+(s.u:ℝ))/(s.base:ℝ))/16 by ring] at hdiv'
  calc
    _ = 16*(((M (s.clock.r-1)+(s.u:ℝ))/(s.base:ℝ))/16) := by ring
    _ ≤ 16*((M (s.clock.r-1)+(s.u:ℝ))/(s.W:ℝ)) := mul_le_mul_of_nonneg_left hdiv' (by norm_num)
    _ ≤ 16*(2/(2:ℝ)^(8192*k)) := mul_le_mul_of_nonneg_left hL (by norm_num)
    _ = _ := by ring

theorem leaf_last_ratio {k : Nat} {s : Node} (g : GoodNode k s)
    {M : Nat → ℝ} (h : PrefixOK k s M) :
    M s.clock.r ≤ ((s.W:ℝ)/(2:ℝ)^(20480*k))^2 := by
  have hlast := last_round_bound g h
  have hM := (div_le_iff₀ s.W_pos).mp hlast.2
  have hp := two_pow_pos (20480*k)
  have he : (2:ℝ)^(24576*k)*((2:ℝ)^(20480*k))^2 = (2:ℝ)^(65536*k) := by
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  have hm : (2:ℝ)^(24576*k) ≤ (s.W:ℝ)/((2:ℝ)^(20480*k))^2 := by
    apply (le_div_iff₀ (pow_pos hp _)).mpr
    rw [he]
    exact g.W_lower_real
  calc
    _ ≤ (2:ℝ)^(24576*k)*(s.W:ℝ) := hM
    _ ≤ ((s.W:ℝ)/((2:ℝ)^(20480*k))^2)*(s.W:ℝ) :=
      mul_le_mul_of_nonneg_right hm s.W_pos.le
    _ = _ := by ring

def leafError (k : Nat) : ℝ := 780/(2:ℝ)^(4096*k)

theorem leaf_error_bound {k : Nat} {s : Node} (g : GoodNode k s) (hk : 1 ≤ k)
    (hs : Schedule.stopped k s.clock) {M : Nat → ℝ} (h : PrefixOK k s M) :
    30 * (Real.sqrt ((M (s.clock.r-1)+(s.u:ℝ))/(s.base:ℝ)) +
      Real.sqrt (M s.clock.r)/(s.base:ℝ) + 1/Real.sqrt (s.base:ℝ)) ≤ leafError k := by
  have hpre := leaf_prefix_ratio g hk hs h
  have hp := two_pow_pos (4096*k)
  have he : (2:ℝ)^(8192*k) = ((2:ℝ)^(4096*k))^2 := by
    rw [←pow_mul]
    congr 1
    omega
  have hpre' : Real.sqrt ((M (s.clock.r-1)+(s.u:ℝ))/(s.base:ℝ)) ≤ 6/(2:ℝ)^(4096*k) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨div_nonneg (by norm_num) hp.le,?_⟩
    rw [he] at hpre
    exact hpre.trans (by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  have hsqrt : Real.sqrt (M s.clock.r) ≤ (s.W:ℝ)/(2:ℝ)^(20480*k) :=
    Real.sqrt_le_iff.mpr ⟨div_nonneg s.W_pos.le (two_pow_pos _).le,leaf_last_ratio g h⟩
  have hb := g.base_pos hk
  have hB := g.base_lower hk
  have hlast : Real.sqrt (M s.clock.r)/(s.base:ℝ) ≤ 16/(2:ℝ)^(4096*k) := by
    have h1 := div_le_div_of_nonneg_right hsqrt hb.le
    have h2 : ((s.W:ℝ)/(2:ℝ)^(20480*k))/(s.base:ℝ) ≤ 16/(2:ℝ)^(20480*k) := by
      calc
        _ = ((s.W:ℝ)/(s.base:ℝ))/(2:ℝ)^(20480*k) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ hb).mpr hB) (two_pow_pos _).le
    exact (h1.trans h2).trans
      (div_le_div_of_nonneg_left (by norm_num) hp (two_pow_mono (by omega)))
  have hw : (2:ℝ)^(65536*k) ≤ 16*(s.base:ℝ) := g.W_lower_real.trans hB
  have hpowB : ((2:ℝ)^(32768*k))^2 = (2:ℝ)^(65536*k) := by
    rw [←pow_mul]
    congr 1
    omega
  have hpB := two_pow_pos (32768*k)
  have hB2 : ((2:ℝ)^(32768*k)/4)^2 ≤ s.base := by
    rw [div_pow,hpowB]
    apply (div_le_iff₀ (by norm_num : 0 < (4:ℝ)^2)).mpr
    nlinarith only [hw]
  have hS : (2:ℝ)^(32768*k)/4 ≤ Real.sqrt (s.base:ℝ) := by
    apply (Real.le_sqrt (by positivity) hb.le).mpr
    exact hB2
  have hthird : 1/Real.sqrt (s.base:ℝ) ≤ 4/(2:ℝ)^(4096*k) := by
    have h0 := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (1:ℝ)) (div_pos hpB (by norm_num)) hS
    rw [one_div_div] at h0
    exact h0.trans (div_le_div_of_nonneg_left (by norm_num) hp (two_pow_mono (by omega)))
  unfold leafError
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hpre' hlast) hthird) (by norm_num)).trans_eq (by ring)

end
end Reach285.RecGraph
