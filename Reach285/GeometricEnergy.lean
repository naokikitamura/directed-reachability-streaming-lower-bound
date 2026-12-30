import Reach285.CoordinateBounds
import Reach285.Energy

/-! The integer version of v7 (8)–(10), allowing unrelated entrance
and exit witnesses. No assumption that a child path is logically correct. -/
namespace Reach285.Geo
noncomputable section
open scoped BigOperators
variable {p H : Nat}

def energy (b : ℤ) (V P T : Vec p) (dt : ℤ) : ℤ :=
  b*sq V - 2*ip V (T-P) + dt

theorem energy_add (b c : ℤ) (V P M T : Vec p) (dt du : ℤ) :
    energy b V P M dt + energy c V M T du = energy (b+c) V P T (dt+du) := by
  simp only [energy,ip_sub_right]; ring

theorem ordinary_energy (V W P : Vec p) :
    energy 1 V P (P+W) (sq W) = sq (W-V) := by
  simp only [energy,ip_sub_right,ip_add_right,sq_sub,ip_symm W V]
  ring

theorem sq_sum_le {n : Nat} (e : Fin n → Vec p) :
    sq (∑ j, e j) ≤ (n:ℤ)*∑ j, sq (e j) := by
  unfold sq ip
  simp only [Finset.sum_apply]
  conv_rhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1:ℤ)) (fun j => e j i)
  rw [← Finset.mul_sum]
  simpa [pow_two] using h

theorem sq_add_bound (x y : Vec p) : sq (x+y) ≤ 2*(sq x+sq y) := by
  rw [sq_add]
  have h := sq_nonneg (x-y)
  rw [sq_sub] at h
  linarith

theorem sq_sum_zero {n : Nat} (e : Fin n → Vec p) (h : ∑ i, sq (e i) = 0) :
    ∀ i, e i = 0 := by
  intro i
  apply (sq_zero _).mp
  exact le_antisymm ((Finset.single_le_sum (f := fun i => sq (e i))
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq h) (sq_nonneg _)

theorem macro_bound (a : Fin 3 → Vec p) (b : Fin 13 → Vec p) (E : ℤ)
    (h : 40*(∑ i, sq (a i)) + 90*(∑ i, sq (b i)) ≤ 100*E) :
    sq ((∑ i, a i)+(∑ i, b i)) ≤ 32*E ∧
      (E = 0 → (∀ i, a i = 0) ∧ (∀ i, b i = 0)) := by
  have hA := sq_sum_le a
  have hB := sq_sum_le b
  have hAB := sq_add_bound (∑ i, a i) (∑ i, b i)
  have hD : sq ((∑ i, a i)+(∑ i, b i)) ≤ 2*(3*(∑ i, sq (a i))+13*(∑ i, sq (b i))) := by
    norm_num at hA hB
    linarith
  have h0 := Reach285.macro_step_arith
    (Finset.sum_nonneg (fun i _ => sq_nonneg (a i)))
    (Finset.sum_nonneg (fun i _ => sq_nonneg (b i))) h hD
  exact ⟨h0.1,fun he => ⟨sq_sum_zero a (h0.2 he).1,sq_sum_zero b (h0.2 he).2⟩⟩

/-- Data of the two connection arcs, after the ordinary parent step
at entrance and before the ordinary parent step at exit. -/
structure Ends (p H : Nat) where
  PL : Vec p
  PR : Vec p
  TL : ℤ
  TR : ℤ
  VL : Vec p
  VR : Vec p
  YL : Digit p H
  YR' : Digit p H
  vR : Digit p H

namespace Ends
variable (a : Ends p H)

def YR : Vec p := vec a.YR' + scale 16 (vec a.vR)
def childL : Vec p := scale (Q H) a.PL + vec a.YL
def childR : Vec p := scale (Q H) a.PR + a.YR
def timeL : ℤ := R H*Q H*a.TL+2*R H*ip a.VL (vec a.YL)
def timeR : ℤ := R H*Q H*a.TR+2*R H*ip a.VR a.YR+16*sq (vec a.vR)
def err (V : Vec p) : Vec p := a.PR-a.PL-V
def Z (V : Vec p) : ℤ := sq (a.VL-V)+sq (a.VR-V)
def J (V : Vec p) : ℤ := ip (a.VR-V) a.YR-ip (a.VL-V) (vec a.YL)
def parentE (V : Vec p) : ℤ := energy 1 V a.PL a.PR (a.TR-a.TL)
def childE (W : Vec p) : ℤ := energy 16 W a.childL a.childR (a.timeR-a.timeL)

/-- Equation (9), cleared of denominators. The trial digit v and the
actual exit direction vR need not be equal. -/
theorem equation9 (V v : Vec p) :
    R H*Q H*a.parentE V =
      a.childE (scale (R H) V+v) +
        2*ip v (scale (Q H) (a.err V)+a.YR-vec a.YL) -
        16*(sq v+sq (vec a.vR))-2*R H*a.J V := by
  simp only [parentE,childE,energy,childL,childR,timeL,timeR,err,J,
    sq_add,sq_scale,ip_add_left,ip_add_right,ip_sub_left,ip_sub_right,
    ip_scale_left,ip_scale_right,Q]
  rw [ip_symm v V]
  ring

theorem child_error (V v : Vec p) :
    a.childR-a.childL-scale 16 (scale (R H) V+v) =
      scale (Q H) (a.err V)+a.YR-vec a.YL-scale 16 v := by
  funext i
  simp [childL,childR,err,scale,Q]
  ring

theorem YR_range (i : Fin p) : 0 ≤ a.YR i ∧ a.YR i ≤ 17*(H:ℤ) := by
  have h1 := digit_range a.YR' i
  have h2 := digit_range a.vR i
  simp [YR,scale]
  omega

theorem smallYL (i : Fin p) : 100*|vec a.YL i| ≤ Q H := by
  rw [abs_of_nonneg (digit_range _ _).1]
  have := digit_range a.YL i
  unfold Q R
  omega

theorem smallYR (i : Fin p) : 100*|a.YR i| ≤ Q H := by
  rw [abs_of_nonneg (a.YR_range i).1]
  have := a.YR_range i
  unfold Q R
  omega

/-- The use of integer coordinates is essential here. -/
theorem abs_le_square (x : ℤ) : |x| ≤ x*x := by
  rcases le_or_gt 0 x with h|h
  · rw [abs_of_nonneg h]
    by_cases he : x = 0
    · simp [he]
    · have : 1 ≤ x := by omega
      nlinarith
  · rw [abs_of_neg h]
    have : x ≤ -1 := by omega
    nlinarith

theorem cross_bound (V : Vec p) : 100*|a.J V| ≤ Q H*a.Z V := by
  have one_side (h Y : Vec p) (hy : ∀ i, 100*|Y i| ≤ Q H) :
      100*|ip h Y| ≤ Q H*sq h := by
    unfold ip sq
    have h1 := Finset.abs_sum_le_sum_abs (f := fun i => h i*Y i) (Finset.univ : Finset (Fin p))
    calc
      _ ≤ 100*(∑ i, |h i*Y i|) := by linarith
      _ = ∑ i, |h i| *(100*|Y i|) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [abs_mul]; ring
      _ ≤ ∑ i, Q H*(h i*h i) := by
        apply Finset.sum_le_sum
        intro i _
        have hQ : 0 ≤ Q H := by unfold Q R; positivity
        calc
          _ ≤ |h i| *Q H := mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)
          _ ≤ _ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (abs_le_square (h i)) hQ
      _ = _ := by unfold ip; rw [Finset.mul_sum]
  have hL := one_side (a.VL-V) (vec a.YL) a.smallYL
  have hR := one_side (a.VR-V) a.YR a.smallYR
  have hab := abs_sub_le (ip (a.VR-V) a.YR) 0 (ip (a.VL-V) (vec a.YL))
  simp only [sub_zero,zero_sub,abs_neg] at hab
  unfold J Z
  nlinarith

theorem square_error_bound (V : Vec p) :
    96*(Q H)^2*sq (a.err V) ≤
      100*sq (scale (Q H) (a.err V)+a.YR-vec a.YL) := by
  unfold sq ip
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply,Pi.sub_apply,scale]
  let e := a.err V i
  let z := a.YR i-vec a.YL i
  have hEq : Q H*a.err V i+a.YR i-vec a.YL i = Q H*e+z := by dsimp [e,z]; ring
  rw [hEq]
  change 96*(Q H)^2*(e*e) ≤ 100*((Q H*e+z)*(Q H*e+z))
  have hQ : 0 ≤ Q H := by unfold Q R; positivity
  have hz : 100*|z| ≤ 2*Q H := by
    have h := abs_sub_le (a.YR i) 0 (vec a.YL i)
    simp only [sub_zero,zero_sub,abs_neg] at h
    dsimp [z]
    linarith [a.smallYR i,a.smallYL i]
  have he := abs_le_square e
  have hcross : -(2*Q H*(e*e)) ≤ 100*e*z := by
    calc
      _ ≤ -(2*Q H*|e|) := by nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*Q H by omega)]
      _ ≤ -(100*|e| * |z|) := by nlinarith [mul_le_mul_of_nonneg_right hz (abs_nonneg e)]
      _ = -(100*|e*z|) := by rw [abs_mul]; ring
      _ ≤ _ := by linarith [neg_abs_le (e*z)]
  nlinarith [mul_le_mul_of_nonneg_left hcross hQ, mul_self_nonneg z]

theorem small_direction_energy (hp : p ≤ 128) :
    100*16*sq (vec a.vR) ≤ R H*Q H := by
  have hsq : sq (vec a.vR) ≤ (p:ℤ)*(H:ℤ)^2 := by
    unfold sq ip
    calc
      _ ≤ ∑ _ : Fin p, (H:ℤ)^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := digit_range a.vR i
        nlinarith [mul_le_mul (le_of_lt hi.2) (le_of_lt hi.2) hi.1 (Int.natCast_nonneg H)]
      _ = _ := by simp
  have hn : (p:ℤ) ≤ 128 := by exact_mod_cast hp
  have hmul := mul_le_mul_of_nonneg_right hn (show 0 ≤ (H:ℤ)^2 by positivity)
  unfold Q R
  nlinarith

/-- Integer equation (10). Hypothesis is precisely the child's (8)
at trial velocity R*V; the two actual connection witnesses are arbitrary. -/
theorem virtual_step (hh : 0 < H) (hp : p ≤ 128) (V : Vec p)
    (hchild : sq (a.childR-a.childL-scale 16 (scale (R H) V)) ≤
      32*a.childE (scale (R H) V)) :
    40*sq (a.err V)-4*a.Z V ≤ 100*a.parentE V := by
  have hr := R_pos hh
  have hq := Q_pos hh
  have h := a.equation9 V 0
  have hz : scale (R H) V + (0:Vec p) = scale (R H) V := add_zero _
  rw [hz] at h
  simp only [ip_zero_left,mul_zero,add_zero,sq,zero_add] at h
  change R H*Q H*a.parentE V =
      a.childE (scale (R H) V)-16*sq (vec a.vR)-2*R H*a.J V at h
  have hce := a.child_error V 0
  have hz' : scale 16 (0:Vec p) = 0 := by funext i; simp [scale]
  rw [hz,hz',sub_zero] at hce
  rw [hce] at hchild
  have hsq := a.square_error_bound V
  have hJ := a.cross_bound V
  have hJ' : 100*a.J V ≤ Q H*a.Z V := by linarith [le_abs_self (a.J V)]
  have hJmul := mul_le_mul_of_nonneg_left hJ' hr.le
  have hdir := a.small_direction_energy hp
  have hbound : R H*Q H*(48*sq (a.err V)-1-2*a.Z V) ≤
      R H*Q H*(100*a.parentE V) := by
    simp only [Q] at hchild hsq hJmul hdir h ⊢
    nlinarith only [hchild,hsq,hJmul,hdir,h]
  have hpos : 0 < R H*Q H := mul_pos hr hq
  exact Reach285.virtual_step_arith (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    ((mul_le_mul_iff_of_pos_left hpos).mp hbound)

/-- The zero-energy, matching-direction case needed by Lemma 7.
The input hypothesis is the common inner-product fibre property. -/
theorem same_candidate (_hh : 0 < H) (V : Vec p) (he : a.err V = 0)
    (hl : a.VL = V) (hr : a.VR = V) (hparent : a.parentE V = 0)
    (hfibre : ip (vec a.vR) (vec a.YR') = ip (vec a.vR) (vec a.YL))
    (hchild : sq (a.childR-a.childL-scale 16 (scale (R H) V+vec a.vR)) ≤
      32*a.childE (scale (R H) V+vec a.vR)) :
    a.childE (scale (R H) V+vec a.vR) = 0 ∧ a.YR' = a.YL := by
  have hJ : a.J V = 0 := by simp [J,hl,hr,ip_zero_left]
  have hscale : scale (Q H) (0:Vec p) = 0 := by funext i; simp [scale]
  have hip : ip (vec a.vR) (scale (Q H) (a.err V)+a.YR-vec a.YL) =
      16*sq (vec a.vR) := by
    rw [he,hscale,zero_add,YR,ip_sub_right,ip_add_right,ip_scale_right,hfibre]
    unfold sq; ring
  have h := a.equation9 V (vec a.vR)
  rw [hparent,mul_zero,hip,hJ,mul_zero] at h
  have hE : a.childE (scale (R H) V+vec a.vR) = 0 := by linarith
  have hce := a.child_error V (vec a.vR)
  rw [he,hscale,zero_add,YR] at hce
  have hdiff : scale (Q H) (a.err V)+a.YR-vec a.YL-scale 16 (vec a.vR) =
      vec a.YR'-vec a.YL := by
    rw [he,hscale,zero_add,YR]
    abel
  rw [a.child_error,hdiff,hE,mul_zero] at hchild
  have hzero : sq (vec a.YR'-vec a.YL) = 0 := le_antisymm hchild (sq_nonneg _)
  exact ⟨hE,vec_injective (sub_eq_zero.mp ((sq_zero _).mp hzero))⟩

end Ends
end
end Reach285.Geo
