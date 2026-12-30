import Reach285.CoordinateBounds

/-! The fibres specified on v7 p.10. Choose a largest constant-inner-product
fibre for each direction and use the minimum of their sizes. -/
namespace Reach285.Geo
noncomputable section
open scoped Classical BigOperators
variable {p H : Nat}

def zeroDigit (h : 0 < H) : Digit p H := fun _ => ⟨0,h⟩

@[simp]
theorem vec_zeroDigit (h : 0 < H) : vec (zeroDigit (p := p) h) = 0 := rfl

theorem digit_card (p H : Nat) : Fintype.card (Digit p H) = H^p := by simp [Digit]

theorem ip_digit_bound (v Y : Digit p H) : 0 ≤ ip (vec v) (vec Y) ∧
    ip (vec v) (vec Y) ≤ (p:ℤ)*(H:ℤ)^2 := by
  unfold ip
  constructor
  · exact Finset.sum_nonneg (fun i _ => mul_nonneg (digit_range v i).1 (digit_range Y i).1)
  · calc
      _ ≤ ∑ _ : Fin p, (H:ℤ)^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hv := digit_range v i
        have hy := digit_range Y i
        nlinarith only [mul_le_mul hv.2.le hy.2.le hy.1 (Int.natCast_nonneg H)]
      _ = _ := by simp

def fibreIndex (v Y : Digit p H) : Fin (p*H^2+1) :=
  ⟨(ip (vec v) (vec Y)).toNat, by
    have h := (ip_digit_bound v Y).2
    have he := Int.toNat_of_nonneg (ip_digit_bound v Y).1
    have hh : ((ip (vec v) (vec Y)).toNat:ℤ) ≤ ((p*H^2:Nat):ℤ) := by
      push_cast; rwa [he]
    exact Nat.lt_succ_of_le (by exact_mod_cast hh)⟩

theorem fibreIndex_eq (v Y Z : Digit p H) :
    fibreIndex v Y = fibreIndex v Z ↔ ip (vec v) (vec Y) = ip (vec v) (vec Z) := by
  constructor
  · intro h
    have he := congrArg Fin.val h
    change (ip (vec v) (vec Y)).toNat = (ip (vec v) (vec Z)).toNat at he
    have hcast := congrArg (fun n : Nat => (n:ℤ)) he
    rwa [Int.toNat_of_nonneg (ip_digit_bound v Y).1,Int.toNat_of_nonneg (ip_digit_bound v Z).1] at hcast
  · intro h
    apply Fin.ext
    simp [fibreIndex,h]

def fibre (v : Digit p H) (k : Fin (p*H^2+1)) : Finset (Digit p H) :=
  Finset.univ.filter (fun Y => fibreIndex v Y = k)

def bestSize (v : Digit p H) : Nat :=
  Finset.univ.sup (fun k : Fin (p*H^2+1) => (fibre v k).card)

theorem best_exists (v : Digit p H) :
    ∃ k, (fibre v k).card = bestSize v := by
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_eq_sup Finset.univ
    (⟨(0 : Fin (p*H^2+1)),Finset.mem_univ _⟩) (fun k => (fibre v k).card)
  exact ⟨k,hk.symm⟩

theorem best_bound (v : Digit p H) : H^p ≤ (p*H^2+1)*bestSize v := by
  have hsum : H^p = ∑ k : Fin (p*H^2+1), (fibre v k).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fibreIndex v) (s := Finset.univ) (t := Finset.univ)
      (by simp)
    simpa [fibre,digit_card] using h
  rw [hsum]
  calc
    _ ≤ ∑ _ : Fin (p*H^2+1), bestSize v := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact Finset.le_sup (f := fun k => (fibre v k).card) (Finset.mem_univ k)
    _ = _ := by simp

def candidateCount (hh : 0 < H) (p : Nat) : Nat :=
  Finset.univ.inf' ⟨zeroDigit (p := p) hh,Finset.mem_univ _⟩ bestSize

theorem count_le_best (hh : 0 < H) (v : Digit p H) : candidateCount hh p ≤ bestSize v :=
  Finset.inf'_le _ (Finset.mem_univ v)

theorem count_bound (hh : 0 < H) : H^p ≤ (p*H^2+1)*candidateCount hh p := by
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_inf' (f := bestSize)
    (s := Finset.univ) ⟨zeroDigit (p := p) hh,Finset.mem_univ _⟩
  rw [candidateCount,hv]
  exact best_bound v

theorem count_pos (hh : 0 < H) : 0 < candidateCount hh p := by
  have h := count_bound (p := p) hh
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,mul_zero] at h
  have : 0 < H^p := pow_pos hh _
  omega

/-- A common-size family of injective candidate tables. -/
structure Fibres (p H t : Nat) where
  pick : Digit p H → Fin t → Digit p H
  injective : ∀ v, Function.Injective (pick v)
  constant : ∀ v k l, ip (vec v) (vec (pick v k)) = ip (vec v) (vec (pick v l))

def makeFibres (hh : 0 < H) (p : Nat) : Fibres p H (candidateCount hh p) := by
  classical
  let k (v : Digit p H) := (best_exists v).choose
  have hk (v : Digit p H) : (fibre v (k v)).card = bestSize v := (best_exists v).choose_spec
  have le (v : Digit p H) : candidateCount hh p ≤ (fibre v (k v)).card := by
    rw [hk]; exact count_le_best hh v
  let e (v : Digit p H) : Fin (candidateCount hh p) ↪ {x // x ∈ fibre v (k v)} :=
    (Fin.castLEEmb (le v)).trans ((fibre v (k v)).equivFin).symm.toEmbedding
  refine ⟨fun v i => (e v i).val,?_,?_⟩
  · intro v i j h
    exact (e v).injective (Subtype.ext h)
  · intro v i j
    apply (fibreIndex_eq v _ _).mp
    have h1 := (e v i).property
    have h2 := (e v j).property
    simp only [fibre,Finset.mem_filter,Finset.mem_univ,true_and] at h1 h2
    exact h1.trans h2.symm

end
end Reach285.Geo
