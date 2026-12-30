import Reach285.GraphCoordinates

/-! Finite cardinality of the actual quotient. The bound is on all
possible coordinates at a place, not on the number of its histories. -/
namespace Reach285.RecGraph
noncomputable section
open Geo
open scoped BigOperators Classical
variable {H t : Nat}

def rn (H : Nat) : Nat := 65536*H
def qn (H : Nat) : Nat := 16*rn H
def F (H : Nat) : Nat := qn H^128 * (rn H*qn H)
def d (H : Nat) : Nat := H^128

theorem R_cast (H : Nat) : R H = (rn H:ℤ) := by simp [R,rn]
theorem Q_cast (H : Nat) : Q H = (qn H:ℤ) := by simp [Q,qn,R_cast]

abbrev Box (H q : Nat) := (Fin 128 → Fin (qn H^q)) × Fin ((rn H*qn H)^q)

theorem card_box (H q : Nat) : Fintype.card (Box H q) = F H^q := by
  simp [Box,F,mul_pow,← pow_mul,Nat.mul_comm q 128]

def boxOf (H q : Nat) (P : Vec 128) (T : ℤ)
    (hP : ∀ i, 0 ≤ P i ∧ P i < Q H^q) (hT : 0 ≤ T ∧ T < (R H*Q H)^q) : Box H q :=
  (fun i => ⟨(P i).toNat, by
    have h := (hP i).2
    rw [Q_cast,← Nat.cast_pow] at h
    have he := Int.toNat_of_nonneg (hP i).1
    exact_mod_cast (show ((P i).toNat:ℤ) < ((qn H^q:Nat):ℤ) by rwa [he])⟩,
    ⟨T.toNat, by
      have h := hT.2
      rw [R_cast,Q_cast,← Nat.cast_mul,← Nat.cast_pow] at h
      have he := Int.toNat_of_nonneg hT.1
      exact_mod_cast (show (T.toNat:ℤ) < (((rn H*qn H)^q:Nat):ℤ) by rwa [he])⟩)

theorem boxOf_injective {q : Nat} {P P' : Vec 128} {T T' : ℤ}
    (hP : ∀ i, 0 ≤ P i ∧ P i < Q H^q) (hT : 0 ≤ T ∧ T < (R H*Q H)^q)
    (hP' : ∀ i, 0 ≤ P' i ∧ P' i < Q H^q) (hT' : 0 ≤ T' ∧ T' < (R H*Q H)^q)
    (h : boxOf H q P T hP hT = boxOf H q P' T' hP' hT') : P = P' ∧ T = T' := by
  constructor
  · funext i
    have he := congrArg (fun v : Box H q => (v.1 i).val) h
    have he' := congrArg (fun n : Nat => (n:ℤ)) he
    change ((P i).toNat:ℤ) = ((P' i).toNat:ℤ) at he'
    rwa [Int.toNat_of_nonneg (hP i).1,Int.toNat_of_nonneg (hP' i).1] at he'
  · have he := congrArg (fun v : Box H q => v.2.val) h
    have he' := congrArg (fun n : Nat => (n:ℤ)) he
    change (T.toNat:ℤ) = (T'.toNat:ℤ) at he'
    rwa [Int.toNat_of_nonneg hT.1,Int.toNat_of_nonneg hT'.1] at he'

def weight (H : Nat) (s : Shape) (q : Nat) : Nat :=
  ∑ x : Place (Dir H) s, F H^(q+depth s x)

theorem actual_strict_bound (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (q : Nat) (hf : Good H q f) (x : Physical hh S s f) :
    let j := q+depth s x.val.1
    (∀ i, 0 ≤ x.val.2.1 i ∧ x.val.2.1 i < Q H^j) ∧
    0 ≤ x.val.2.2 ∧ x.val.2.2 < (R H*Q H)^j := by
  obtain ⟨x,⟨v,rfl⟩⟩ := x
  change (∀ i, 0 ≤ (actual hh S s f v).P i ∧ (actual hh S s f v).P i < Q H^(q+depth s (place s v))) ∧
    0 ≤ (actual hh S s f v).T ∧ (actual hh S s f v).T < (R H*Q H)^(q+depth s (place s v))
  have hb := actual_bound hh S s q f hf v
  dsimp only at hb
  have hr : 0 < R H^(q+depth s (place s v)) := pow_pos (R_pos hh) _
  exact ⟨fun i => ⟨(hb.1 i).1, by linarith [(hb.1 i).2]⟩,
    hb.2.1, by nlinarith [hb.2.2]⟩

def physicalBox (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (q : Nat) (hf : Good H q f) (x : Physical hh S s f) :
    Σ a : Place (Dir H) s, Box H (q+depth s a) :=
  ⟨x.val.1,boxOf H _ x.val.2.1 x.val.2.2
    (actual_strict_bound hh S s f q hf x).1 (actual_strict_bound hh S s f q hf x).2⟩

theorem physicalBox_injective (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (q : Nat) (hf : Good H q f) : Function.Injective (physicalBox hh S s f q hf) := by
  rintro ⟨⟨a,P,T⟩,ha⟩ ⟨⟨b,P',T'⟩,hb⟩ h
  have he := congrArg Sigma.fst h
  change a = b at he
  subst b
  have hs := Sigma.mk.inj_iff.mp h
  have hbox : boxOf H (q+depth s a) P T _ _ = boxOf H (q+depth s a) P' T' _ _ := eq_of_heq hs.2
  have he' := boxOf_injective _ _ _ _ hbox
  rcases he' with ⟨rfl,rfl⟩
  rfl

theorem physical_card (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (f : Frame 128)
    (q : Nat) (hf : Good H q f) : Fintype.card (Physical hh S s f) ≤ weight H s q := by
  have h := Fintype.card_le_of_injective _ (physicalBox_injective hh S s f q hf)
  rw [Fintype.card_sigma] at h
  simpa only [weight,card_box] using h

theorem weight_leaf (H n q : Nat) : weight H (.leaf n) q = (4*n+13)*F H^q := by
  unfold weight
  change (∑ _ : BasePadded.Node n, F H^q) = _
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_congr (BasePadded.label n)]
  simp

theorem parent_card_le (hh : 0 < H) : Fintype.card (Parent (Dir H)) ≤ 17*d H := by
  let code : Parent (Dir H) → Fin 17 × Dir H := fun x =>
    (⟨x.time,by cases x <;> simp [Parent.time]⟩,match x with
    | .l1 g | .l4 g | .l5 g | .r8 g | .r9 g | .r12 g => g
    | _ => zeroDigit hh)
  have hinj : Function.Injective code := by
    intro x y he
    have ht := congrArg (fun w : Fin 17 × Dir H => w.1.val) he
    have hg := congrArg Prod.snd he
    change x.time = y.time at ht
    cases x <;> cases y <;> simp [Parent.time,code] at ht hg ⊢
    all_goals exact hg
  simpa [Dir,digit_card,d] using Fintype.card_le_of_injective code hinj

theorem weight_fork (H : Nat) (A B : Shape) (q : Nat) :
    weight H (.fork A B) q =
      Fintype.card (Parent (Dir H))*F H^q +
        (d H*weight H A (q+1)+weight H B (q+1)+d H*weight H A (q+1)) := by
  unfold weight
  change ∑ x : Parent (Dir H) ⊕ ((Dir H × Place (Dir H) A) ⊕
    (Place (Dir H) B ⊕ (Dir H × Place (Dir H) A))), F H^(q+depth (.fork A B) x) = _
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,depth,Nat.add_zero,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Dir,digit_card,d,Nat.add_assoc,Nat.add_comm]
  simp only [Nat.cast_id]

def Fits (H : Nat) : Shape → Nat → Prop
  | .leaf n,W => 4*n+13 ≤ W
  | .fork A B,W => 32*d H ≤ W ∧ Fits H A (W/(64*d H*F H)) ∧ Fits H B (W/(64*F H))

theorem budget_arith (d F W : Nat) (hW : 32*d ≤ W) :
    17*d + F*(2*d*(W/(64*d*F)) + W/(64*F)) ≤ W := by
  have ha := Nat.div_mul_le_self W (64*d*F)
  have hb := Nat.div_mul_le_self W (64*F)
  have ha' : 64*(F*d*(W/(64*d*F))) ≤ W := by
    convert ha using 1 <;> ring
  have hb' : 64*(F*(W/(64*F))) ≤ W := by
    convert hb using 1 <;> ring
  have hc : F*(2*d*(W/(64*d*F)) + W/(64*F)) =
      2*(F*d*(W/(64*d*F))) + F*(W/(64*F)) := by ring
  rw [hc]
  omega

theorem weight_budget (hh : 0 < H) (s : Shape) (q W : Nat) (hf : Fits H s W) :
    weight H s q ≤ F H^q * W := by
  induction s generalizing q W with
  | leaf n =>
    rw [weight_leaf,mul_comm (4*n+13)]
    exact Nat.mul_le_mul_left _ hf
  | fork A B ia ib =>
    obtain ⟨hW,hA,hB⟩ := hf
    have hpa := Nat.mul_le_mul_right (F H^q) (parent_card_le hh)
    have ha := Nat.mul_le_mul_left (d H) (ia (q+1) _ hA)
    have hb := ib (q+1) _ hB
    rw [weight_fork]
    calc
      _ ≤ 17*d H*F H^q + (d H*(F H^(q+1)*(W/(64*d H*F H)))+
        F H^(q+1)*(W/(64*F H))+d H*(F H^(q+1)*(W/(64*d H*F H)))) := by omega
      _ = F H^q*(17*d H+F H*(2*d H*(W/(64*d H*F H))+W/(64*F H))) := by
        rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (budget_arith _ _ _ hW)

theorem fits_leaf_budget (H W : Nat) (h : 26 ≤ W) : Fits H (.leaf (W/8)) W := by
  change 4*(W/8)+13 ≤ W
  omega

/-- Lemma 8's actual root quotient, including the recursive
vertex budget (11); the shape's budget assumptions are explicit. -/
theorem lemma8_root (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (W : Nat)
    (hf : Fits H s W) : Fintype.card (Physical hh S s (root 128)) ≤ W := by
  have h := (physical_card hh S s (root 128) 0 (good_root H)).trans (weight_budget hh s 0 W hf)
  simpa using h

end
end Reach285.RecGraph
