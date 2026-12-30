import Reach285.Coordinates

/-! Lemma 8, using integer slack rather than analytic geometric series.
All bounds hold for the larger set of histories allowing every radix digit. -/
namespace Reach285.Geo
noncomputable section
open scoped BigOperators
variable {H : Nat}

def Good (H q : Nat) (f : Frame 128) : Prop :=
  (∀ i, 0 ≤ f.V i ∧ 32768*f.V i+1 ≤ R H^q) ∧
  (∀ j ≤ 16, ∀ i, 0 ≤ pos f j i ∧ pos f j i+R H^q ≤ Q H^q) ∧
  (∀ j ≤ 16, 0 ≤ clock f j ∧ clock f j+(R H^q)^2 ≤ (R H*Q H)^q)

theorem good_root (H : Nat) : Good H 0 (root 128) := by
  simp [Good,root,pos,clock,scale,sq,ip]

theorem radix_large (hh : 0 < H) : 1 ≤ R H ∧ 2*R H ≤ Q H := by
  have := R_pos hh
  unfold Q
  omega

theorem good_child (hh : 0 < H) {q j : Nat} (hj : j ≤ 16) {f : Frame 128}
    (hf : Good H q f) (v Y : Digit 128 H) : Good H (q+1) (child f j v Y) := by
  rcases hf with ⟨hV,hP,hT⟩
  have hr := R_pos hh
  have hQ := Q_pos hh
  have hpow : 1 ≤ R H^q := one_le_pow₀ (by omega : 1 ≤ R H)
  have hnext : R H^q * R H = R H^(q+1) := by rw [pow_succ]
  have hs : 0 < R H^(q+1) := pow_pos hr _
  have hD (x : Digit 128 H) (i : Fin 128) : 0 ≤ vec x i ∧ 32768*vec x i+1 ≤ R H := by
    have := digit_range x i
    unfold R
    omega
  have hW (i : Fin 128) : 0 ≤ (child f j v Y).V i ∧
      32768*(child f j v Y).V i+1 ≤ R H^(q+1) := by
    change 0 ≤ R H*f.V i+vec v i ∧ 32768*(R H*f.V i+vec v i)+1 ≤ R H^(q+1)
    have hm := mul_le_mul_of_nonneg_left (hV i).2 hr.le
    have hp := mul_nonneg hr.le (hV i).1
    rw [← hnext]
    constructor
    · linarith [(hD v i).1]
    · nlinarith [(hD v i).2]
  have hY (i : Fin 128) : 0 ≤ vec Y i ∧ 32768*vec Y i ≤ R H := by
    have := hD Y i
    omega
  have hY' (i : Fin 128) : 32768*vec Y i ≤ R H^(q+1) := by
    rw [← hnext]
    exact (hY i).2.trans (by nlinarith)
  refine ⟨hW,?_,?_⟩
  · intro k hk i
    have hki : (k:ℤ) ≤ 16 := by exact_mod_cast hk
    have hk0 : (0:ℤ) ≤ k := Int.natCast_nonneg _
    have hinc : vec Y i + (k:ℤ)*(child f j v Y).V i ≤ R H^(q+1) := by
      have hmul := mul_le_mul_of_nonneg_right hki (hW i).1
      linarith [hY' i,(hW i).2]
    have hPmul := mul_le_mul_of_nonneg_left (hP j hj i).2 hQ.le
    have hslack : 2*R H^(q+1) ≤ Q H*R H^q := by
      rw [← hnext,Q]
      nlinarith [mul_nonneg hr.le (show 0 ≤ R H^q by omega)]
    change 0 ≤ Q H*pos f j i+vec Y i+(k:ℤ)*(child f j v Y).V i ∧
      Q H*pos f j i+vec Y i+(k:ℤ)*(child f j v Y).V i+R H^(q+1) ≤ Q H^(q+1)
    rw [show Q H^(q+1) = Q H^q * Q H from pow_succ _ _]
    constructor
    · exact add_nonneg (add_nonneg (mul_nonneg hQ.le (hP j hj i).1) (hY i).1)
        (mul_nonneg hk0 (hW i).1)
    · nlinarith
  · intro k hk
    have hki : (k:ℤ) ≤ 16 := by exact_mod_cast hk
    have hk0 : (0:ℤ) ≤ k := Int.natCast_nonneg _
    have hi0 : 0 ≤ ip f.V (vec Y) :=
      Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hV i).1 (hY i).1
    have hVY (i : Fin 128) : 32768^2*(f.V i*vec Y i) ≤ R H^(q+1) := by
      have h1 : 32768*f.V i ≤ R H^q := by linarith [(hV i).2]
      have h2 := mul_le_mul h1 (hY i).2 (mul_nonneg (by norm_num) (hY i).1) (by omega : 0 ≤ R H^q)
      rw [← hnext]
      nlinarith only [h2]
    have hip : 32768^2*ip f.V (vec Y) ≤ 128*R H^(q+1) := by
      unfold ip
      rw [Finset.mul_sum]
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 128))) (fun i _ => hVY i)
    have hWi (i : Fin 128) : 32768^2*((child f j v Y).V i*(child f j v Y).V i) ≤ (R H^(q+1))^2 := by
      have h1 : 32768*(child f j v Y).V i ≤ R H^(q+1) := by linarith [(hW i).2]
      have h2 := mul_le_mul h1 h1 (by linarith [(hW i).1]) hs.le
      nlinarith only [h2]
    have hsq : 32768^2*sq (child f j v Y).V ≤ 128*(R H^(q+1))^2 := by
      unfold sq ip
      rw [Finset.mul_sum]
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 128))) (fun i _ => hWi i)
    have hRR : R H ≤ R H^(q+1) := by rw [← hnext]; nlinarith
    have h1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ 2*R H by omega)
    have h2 := mul_le_mul_of_nonneg_left hsq hk0
    have h3 := mul_le_mul_of_nonneg_right hRR hs.le
    have h4 := mul_le_mul_of_nonneg_right hki (sq_nonneg (child f j v Y).V)
    have hinc : 2*R H*ip f.V (vec Y)+(k:ℤ)*sq (child f j v Y).V ≤ (R H^(q+1))^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hki (show 0 ≤ (R H^(q+1))^2 by positivity)]
    have hslack : 2*(R H^(q+1))^2 ≤ R H*Q H*(R H^q)^2 := by
      rw [← hnext,Q]
      nlinarith only [show 0 ≤ (R H^q*R H)^2 by positivity]
    have hTmul := mul_le_mul_of_nonneg_left (hT j hj).2 (mul_nonneg hr.le hQ.le)
    change 0 ≤ R H*Q H*clock f j+2*R H*ip f.V (vec Y)+(k:ℤ)*sq (child f j v Y).V ∧
      R H*Q H*clock f j+2*R H*ip f.V (vec Y)+(k:ℤ)*sq (child f j v Y).V+
        (R H^(q+1))^2 ≤ (R H*Q H)^(q+1)
    rw [show (R H*Q H)^(q+1) = (R H*Q H)^q*(R H*Q H) from pow_succ _ _]
    constructor
    · exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hr.le hQ.le) (hT j hj).1)
        (mul_nonneg (by omega) hi0)) (mul_nonneg hk0 (sq_nonneg _))
    · nlinarith

theorem good_frame (hh : 0 < H) (js : List Nat) (hjs : ∀ j ∈ js, j ≤ 16) (x : Hist 128 H js) :
    Good H js.length (frame js x) := by
  induction js with
  | nil => exact good_root _
  | cons j js ih =>
    exact good_child hh (hjs _ (List.mem_cons_self)) (ih (fun k hk => hjs k (List.mem_cons_of_mem _ hk)) x.1) x.2.1 x.2.2

end
end Reach285.Geo
