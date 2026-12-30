import Reach285.BasePadded

/-! Integer coordinates for v7 pp.10–12. The clock is T = -2C.
Digits and the list of structural descent times are independent of the clock.
The list is ordered from the deepest descent back to the root. -/
namespace Reach285.Geo
noncomputable section
open scoped BigOperators
abbrev Vec (p : Nat) := Fin p → ℤ
abbrev Digit (p H : Nat) := Fin p → Fin H

def vec {p H : Nat} (x : Digit p H) : Vec p := fun i => (x i).val

def scale {p : Nat} (k : ℤ) (x : Vec p) : Vec p := fun i => k*x i

def ip {p : Nat} (x y : Vec p) : ℤ := ∑ i, x i*y i

def sq {p : Nat} (x : Vec p) : ℤ := ip x x

variable {p H : Nat}

theorem digit_range (x : Digit p H) (i : Fin p) : 0 ≤ vec x i ∧ vec x i < (H:ℤ) := by
  change 0 ≤ ((x i).val:ℤ) ∧ ((x i).val:ℤ) < (H:ℤ)
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast (x i).isLt⟩

theorem vec_injective : Function.Injective (vec : Digit p H → Vec p) := by
  intro x y h
  funext i
  apply Fin.ext
  have he := congrFun h i
  change ((x i).val:ℤ) = ((y i).val:ℤ) at he
  exact_mod_cast he

theorem sq_nonneg (x : Vec p) : 0 ≤ sq x := by
  unfold sq ip
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem sq_zero (x : Vec p) : sq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi : 0 ≤ x i*x i := mul_self_nonneg _
    have hle : x i*x i ≤ sq x :=
      Finset.single_le_sum (f := fun i => x i*x i) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    rw [h] at hle
    have : x i = 0 := by nlinarith
    exact this
  · rintro rfl
    simp [sq,ip]

theorem ip_add_left (x y z : Vec p) : ip (x+y) z = ip x z + ip y z := by
  simp [ip,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem ip_add_right (x y z : Vec p) : ip x (y+z) = ip x y + ip x z := by
  simp [ip,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem ip_sub_left (x y z : Vec p) : ip (x-y) z = ip x z - ip y z := by
  simp [ip,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem ip_sub_right (x y z : Vec p) : ip x (y-z) = ip x y - ip x z := by
  simp [ip,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem ip_scale_left (k : ℤ) (x y : Vec p) : ip (scale k x) y = k*ip x y := by
  simp [ip,scale,mul_assoc,Finset.mul_sum]

theorem ip_scale_right (k : ℤ) (x y : Vec p) : ip x (scale k y) = k*ip x y := by
  simp [ip,scale,Finset.mul_sum,mul_left_comm]

theorem ip_symm (x y : Vec p) : ip x y = ip y x := by simp [ip,mul_comm]

@[simp]
theorem ip_zero_left (x : Vec p) : ip 0 x = 0 := by simp [ip]
@[simp]
theorem ip_zero_right (x : Vec p) : ip x 0 = 0 := by simp [ip]

theorem sq_add (x y : Vec p) : sq (x+y) = sq x + 2*ip x y + sq y := by
  simp only [sq,ip_add_left,ip_add_right]
  rw [ip_symm y x]
  ring

theorem sq_sub (x y : Vec p) : sq (x-y) = sq x - 2*ip x y + sq y := by
  simp only [sq,ip_sub_left,ip_sub_right]
  rw [ip_symm y x]
  ring

theorem sq_scale (k : ℤ) (x : Vec p) : sq (scale k x) = k^2*sq x := by
  simp only [sq,ip_scale_left,ip_scale_right]
  ring

def R (H : Nat) : ℤ := 65536 * (H:ℤ)
def Q (H : Nat) : ℤ := 16*R H

theorem R_pos (h : 0 < H) : 0 < R H := by unfold R; positivity
theorem Q_pos (h : 0 < H) : 0 < Q H := by unfold Q; have := R_pos h; positivity

structure Frame (p : Nat) where
  P : Vec p
  V : Vec p
  T : ℤ

def root (p : Nat) : Frame p := ⟨0,0,0⟩

def pos (f : Frame p) (j : Nat) : Vec p := f.P + scale j f.V
def clock (f : Frame p) (j : Nat) : ℤ := f.T + (j:ℤ)*sq f.V

def child (f : Frame p) (j : Nat) (v Y : Digit p H) : Frame p where
  P := scale (Q H) (pos f j) + vec Y
  V := scale (R H) f.V + vec v
  T := R H * Q H * clock f j + 2*R H*ip f.V (vec Y)

theorem pos_next (f : Frame p) (j : Nat) : pos f (j+1) = pos f j + f.V := by
  funext i
  simp [pos,scale]; ring

theorem clock_next (f : Frame p) (j : Nat) :
    clock f (j+1) = clock f j + sq f.V := by simp [clock]; ring

theorem child_pos_start (f : Frame p) (j : Nat) (v Y : Digit p H) :
    pos (child f j v Y) 0 = scale (Q H) (pos f j) + vec Y := by
  funext i; simp [pos,child,scale]

theorem child_pos_end (f : Frame p) (j : Nat) (v Y : Digit p H) :
    pos (child f j v Y) 16 = scale (Q H) (pos f (j+1)) + vec Y + scale 16 (vec v) := by
  rw [pos_next]
  funext i
  simp [pos,child,scale,Q]
  ring

theorem child_clock_start (f : Frame p) (j : Nat) (v Y : Digit p H) :
    clock (child f j v Y) 0 = R H*Q H*clock f j + 2*R H*ip f.V (vec Y) := by
  simp [clock,child]

theorem child_clock_end (f : Frame p) (j : Nat) (v Y : Digit p H) :
    clock (child f j v Y) 16 =
      R H*Q H*clock f (j+1) + 2*R H*ip f.V (vec Y+scale 16 (vec v)) + 16*sq (vec v) := by
  rw [clock_next]
  simp only [clock,child, Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,sq_add,sq_scale,ip_scale_left,ip_add_right,ip_scale_right,Q]
  ring

/-- Uniqueness of a small radix digit holds even for negative integer parents. -/
theorem digit_unique {r a b x y : ℤ} (hr : 0 < r)
    (hx : 0 ≤ x ∧ x < r) (hy : 0 ≤ y ∧ y < r)
    (h : r*a+x = r*b+y) : a = b ∧ x = y := by
  have he (a x : ℤ) (hx : 0 ≤ x ∧ x < r) : (r*a+x) % r = x := by
    rw [Int.add_emod,Int.mul_emod_right,zero_add,Int.emod_emod]
    exact Int.emod_eq_of_lt hx.1 hx.2
  have hh := congrArg (fun t => t % r) h
  rw [he a x hx,he b y hy] at hh
  refine ⟨?_,hh⟩
  exact mul_left_cancel₀ hr.ne' (by omega : r*a = r*b)

theorem decode_digits {r : ℤ} (hr : (H:ℤ) ≤ r) (hh : 0 < H)
    {a b : Vec p} {x y : Digit p H}
    (he : scale r a + vec x = scale r b + vec y) :
    a = b ∧ x = y := by
  have hp : 0 < r := lt_of_lt_of_le (by exact_mod_cast hh) hr
  have h (i : Fin p) := digit_unique hp
    ⟨(digit_range x i).1,(digit_range x i).2.trans_le hr⟩
    ⟨(digit_range y i).1,(digit_range y i).2.trans_le hr⟩
    (congrFun he i)
  exact ⟨funext fun i => (h i).1, vec_injective (funext fun i => (h i).2)⟩

theorem decode_child (hh : 0 < H) {f g : Frame p} {j i : Nat}
    {v w Y Z : Digit p H} (hV : (child f j v Y).V = (child g j w Z).V)
    (hP : pos (child f j v Y) i = pos (child g j w Z) i) :
    f.V = g.V ∧ pos f j = pos g j ∧ v = w ∧ Y = Z := by
  have hR : (H:ℤ) ≤ R H := by unfold R; omega
  have hQ : (H:ℤ) ≤ Q H := by unfold Q R; omega
  have hv := decode_digits hR hh hV
  unfold pos at *
  rw [hV,add_left_inj] at hP
  have hy := decode_digits hQ hh hP
  exact ⟨hv.1,hy.1,hv.2,hy.2⟩

/-- The structural descent list fixes all left/right groups externally;
only the direction and candidate digits belong to a history. -/
abbrev Hist (p H : Nat) : List Nat → Type
  | [] => Unit
  | _ :: js => Hist p H js × (Digit p H × Digit p H)

def frame : (js : List Nat) → Hist p H js → Frame p
  | [], _ => root p
  | j::js, h => child (frame js h.1) j h.2.1 h.2.2

theorem lemma5 (hh : 0 < H) (js : List Nat) (i : Nat)
    (x y : Hist p H js) (hV : (frame js x).V = (frame js y).V)
    (hP : pos (frame js x) i = pos (frame js y) i) : x = y := by
  induction js generalizing i with
  | nil => exact Subsingleton.elim _ _
  | cons j js ih =>
    rcases x with ⟨x,v,Y⟩
    rcases y with ⟨y,w,Z⟩
    have hd := decode_child hh hV hP
    have he := ih j x y hd.1 hd.2.1
    cases he
    have hv : v = w := hd.2.2.1
    have hy : Y = Z := hd.2.2.2
    subst w
    subst Z
    rfl

theorem lemma5_clock (hh : 0 < H) (js : List Nat) (i : Nat)
    (x y : Hist p H js) (hV : (frame js x).V = (frame js y).V)
    (hP : pos (frame js x) i = pos (frame js y) i) :
    clock (frame js x) i = clock (frame js y) i := by
  rw [lemma5 hh js i x y hV hP]

theorem adjacent_decode (hh : 0 < H) (js : List Nat) (j : Nat)
    (x y : Hist p H js) (hV : (frame js x).V = (frame js y).V)
    (hP : pos (frame js y) (j+1) = pos (frame js x) j + (frame js x).V) :
    x = y ∧ clock (frame js y) (j+1) = clock (frame js x) j + sq (frame js x).V := by
  rw [pos_next,← hV,add_left_inj] at hP
  have he := lemma5 hh js j x y hV hP.symm
  subst y
  exact ⟨rfl,clock_next _ _⟩

end
end Reach285.Geo
