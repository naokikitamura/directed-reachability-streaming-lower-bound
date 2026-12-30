import Reach285.GraphShape

/-! The actual vertex quotient of v7: the key is (place, position, clock),
not the velocity and not the logical history. -/
namespace Reach285.RecGraph
noncomputable section
open Geo
variable {p H t : Nat}
abbrev Dir (H : Nat) := Digit 128 H

def atTime (f : Frame p) (j : Nat) : Frame p where
  P := pos f j
  V := f.V
  T := Geo.clock f j

-- p is 128 throughout the actual recursive graph.
def descendA (hh : 0 < H) (S : Fibres 128 H t) (f : Frame 128) (j : Nat) (k : Fin t) :
    Frame 128 := child f j (zeroDigit hh) (S.pick (zeroDigit hh) k)

def descendB (S : Fibres 128 H t) (f : Frame 128) (g : Dir H) (k : Fin t) :
    Frame 128 := child f 6 g (S.pick g k)

def actual (hh : 0 < H) (S : Fibres 128 H t) :
    (s : Shape) → Frame 128 → Logical (Dir H) t s → Frame 128
  | .leaf _, f, x => atTime f (BasePadded.stage x)
  | .fork _ _, f, .inl x => atTime f x.time
  | .fork A _, f, .inr (.inl (_,k,x)) => actual hh S A (descendA hh S f 2 k) x
  | .fork _ B, f, .inr (.inr (.inl (g,k,x))) => actual hh S B (descendB S f g k) x
  | .fork A _, f, .inr (.inr (.inr (_,k,x))) => actual hh S A (descendA hh S f 10 k) x

def key (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (x : Logical (Dir H) t s) : Place (Dir H) s × Vec 128 × ℤ :=
  (place s x,(actual hh S s f x).P,(actual hh S s f x).T)

abbrev Physical (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128) :=
  Set.range (key hh S s f)

def physical (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (x : Logical (Dir H) t s) : Physical hh S s f := ⟨key hh S s f x,⟨x,rfl⟩⟩

instance physicalFinite (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128) :
    Fintype (Physical hh S s f) :=
  Fintype.ofFinite _

theorem physical_eq_iff (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (x y : Logical (Dir H) t s) :
    physical hh S s f x = physical hh S s f y ↔
      place s x = place s y ∧
      (actual hh S s f x).P = (actual hh S s f y).P ∧
      (actual hh S s f x).T = (actual hh S s f y).T := by
  change _ ↔ _
  simp [physical,Subtype.ext_iff,key]

theorem actual_start (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128) :
    actual hh S s f (start s) = atTime f 0 := by cases s <;> rfl

theorem actual_finish (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128) :
    actual hh S s f (finish s) = atTime f 16 := by cases s <;> rfl

theorem pos_cancel {f g : Frame p} {j : Nat} (hv : f.V = g.V)
    (hp : pos f j = pos g j) : f.P = g.P := by
  unfold pos at hp
  rwa [hv,add_left_inj] at hp

theorem decode_child_initial (hh : 0 < H) {f g : Frame 128} {j : Nat}
    {v w Y Z : Dir H} (hv : (child f j v Y).V = (child g j w Z).V)
    (hp : (child f j v Y).P = (child g j w Z).P) :
    f.P = g.P ∧ f.V = g.V ∧ v = w ∧ Y = Z := by
  have hPos : pos (child f j v Y) 0 = pos (child g j w Z) 0 := by
    rw [child_pos_start,child_pos_start]
    exact hp
  have h := decode_child hh hv hPos
  exact ⟨pos_cancel h.1 h.2.1,h.1,h.2.2⟩

/-- Lemma 5 for the actual recursive shape, with arbitrary initial frames.
The initial clocks need not agree for the position/digit decoding. -/
theorem logical_decode (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f g : Frame 128)
    (x y : Logical (Dir H) t s) (hs : place s x = place s y)
    (hv : (actual hh S s f x).V = (actual hh S s g y).V)
    (hp : (actual hh S s f x).P = (actual hh S s g y).P) :
    x = y ∧ f.P = g.P ∧ f.V = g.V := by
  induction s generalizing f g with
  | leaf n =>
    change x = y at hs
    subst y
    exact ⟨rfl,pos_cancel hv hp,hv⟩
  | fork A B ia ib =>
    rcases x with x|⟨a,k,x⟩|⟨a,k,x⟩|⟨a,k,x⟩ <;>
      rcases y with y|⟨b,l,y⟩|⟨b,l,y⟩|⟨b,l,y⟩ <;>
      simp only [place,Sum.inl.injEq,Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl,
        Prod.mk.injEq] at hs
    · subst y
      exact ⟨rfl,pos_cancel hv hp,hv⟩
    · obtain ⟨hab,hxy⟩ := hs
      subst b
      have h := ia (descendA hh S f 2 k) (descendA hh S g 2 l) x y hxy hv hp
      have hd := decode_child_initial hh h.2.2 h.2.1
      have hkl := S.injective _ hd.2.2.2
      have he := h.1
      subst y
      subst l
      exact ⟨rfl,hd.1,hd.2.1⟩
    · have h := ib (descendB S f a k) (descendB S g b l) x y hs hv hp
      have hd := decode_child_initial hh h.2.2 h.2.1
      have hab : a = b := hd.2.2.1
      subst b
      have hkl := S.injective _ hd.2.2.2
      have he := h.1
      subst l
      subst y
      exact ⟨rfl,hd.1,hd.2.1⟩
    · obtain ⟨hab,hxy⟩ := hs
      subst b
      have h := ia (descendA hh S f 10 k) (descendA hh S g 10 l) x y hxy hv hp
      have hd := decode_child_initial hh h.2.2 h.2.1
      have hkl := S.injective _ hd.2.2.2
      have he := h.1
      subst y
      subst l
      exact ⟨rfl,hd.1,hd.2.1⟩

theorem physical_decode (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (x y : Logical (Dir H) t s) (h : physical hh S s f x = physical hh S s f y)
    (hv : (actual hh S s f x).V = (actual hh S s f y).V) : x = y := by
  have he := (physical_eq_iff hh S s f x y).mp h
  exact (logical_decode hh S s f f x y he.1 hv he.2.1).1

theorem actual_bound (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (q : Nat)
    (f : Frame 128) (hf : Good H q f) (x : Logical (Dir H) t s) :
    let d := q+depth s (place s x)
    (∀ i, 0 ≤ (actual hh S s f x).P i ∧ (actual hh S s f x).P i+R H^d ≤ Q H^d) ∧
    0 ≤ (actual hh S s f x).T ∧ (actual hh S s f x).T+(R H^d)^2 ≤ (R H*Q H)^d := by
  induction s generalizing q f with
  | leaf n =>
    exact ⟨hf.2.1 _ (BasePadded.stage_le x),hf.2.2 _ (BasePadded.stage_le x)⟩
  | fork A B ia ib =>
    rcases x with x|⟨g,k,x⟩|⟨g,k,x⟩|⟨g,k,x⟩
    · have h : x.time ≤ 16 := by cases x <;> simp [Parent.time]
      exact ⟨hf.2.1 _ h,hf.2.2 _ h⟩
    · have h := ia (q+1) (descendA hh S f 2 k) (good_child hh (by decide) hf _ _) x
      simpa only [place,depth,actual,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
    · have h := ib (q+1) (descendB S f g k) (good_child hh (by decide) hf _ _) x
      simpa only [place,depth,actual,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
    · have h := ia (q+1) (descendA hh S f 10 k) (good_child hh (by decide) hf _ _) x
      simpa only [place,depth,actual,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

end
end Reach285.RecGraph
