import Reach285.InputSize

/-! Relating the two local lists of arcs to the official enumeration.
The order inside either block may be fixed using just that block. -/
namespace Reach285
open AtlasA

variable {n : Nat}

/-- The row indexed by the tail vertex in the official enumeration. -/
def arcRow (g : Graph n) (i : Fin n) : List (Fin n × Fin n) :=
  (List.finRange n).filterMap fun j => if g i j then some (i,j) else none

theorem mem_arcRow {g : Graph n} {i u v : Fin n} :
    (u,v) ∈ arcRow g i ↔ i = u ∧ g i v = true := by
  rw [arcRow, List.mem_filterMap]
  constructor
  · rintro ⟨j, _, hj⟩
    split at hj
    · rename_i h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hj)
      exact ⟨rfl, h⟩
    · contradiction
  · rintro ⟨rfl, h⟩
    exact ⟨v, List.mem_finRange v, if_pos h⟩

theorem mem_arcList {g : Graph n} {u v : Fin n} :
    (u,v) ∈ arcList g ↔ g u v = true := by
  change (u,v) ∈ (List.finRange n).flatMap (arcRow g) ↔ _
  simp [List.mem_finRange, mem_arcRow]

theorem nodup_arcRow (g : Graph n) (i : Fin n) : (arcRow g i).Nodup := by
  unfold arcRow
  refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
  intro j k e hj hk
  by_cases h₁ : g i j = true
  · by_cases h₂ : g i k = true
    · simp only [h₁, h₂, if_true, Option.mem_def, Option.some.injEq] at hj hk
      exact congrArg Prod.snd (hj.trans hk.symm)
    · simp [h₂] at hk
  · simp [h₁] at hj

theorem nodup_arcList (g : Graph n) : (arcList g).Nodup := by
  change ((List.finRange n).flatMap (arcRow g)).Nodup
  refine List.nodup_flatMap.mpr ⟨fun i _ => nodup_arcRow g i, ?_⟩
  refine (List.nodup_finRange n).imp ?_
  rintro i j hne ⟨u,v⟩ hi hj
  exact hne ((mem_arcRow.mp hi).1.trans (mem_arcRow.mp hj).1.symm)

/-- Every arc occurs once precisely when each party avoids duplicates,
no arc has two owners and the two lists describe the entire graph. -/
theorem arcList_split_iff {g : Graph n} {a b : List (Fin n × Fin n)} :
    (a ++ b).Perm (arcList g) ↔
      a.Nodup ∧ b.Nodup ∧ a.Disjoint b ∧
      ∀ u v, g u v = true ↔ (u,v) ∈ a ∨ (u,v) ∈ b := by
  constructor
  · intro h
    obtain ⟨ha,hb,hd⟩ := List.nodup_append'.mp (h.nodup_iff.mpr (nodup_arcList g))
    refine ⟨ha,hb,hd,?_⟩
    intro u v
    rw [← mem_arcList, ← h.mem_iff, List.mem_append]
  · rintro ⟨ha,hb,hd,h⟩
    apply (List.perm_ext_iff_of_nodup (ha.append hb hd) (nodup_arcList g)).mpr
    rintro ⟨u,v⟩
    rw [List.mem_append, mem_arcList, h]

theorem arcList_split {g : Graph n} {a b : List (Fin n × Fin n)}
    (ha : a.Nodup) (hb : b.Nodup) (hd : a.Disjoint b)
    (h : ∀ u v, g u v = true ↔ (u,v) ∈ a ∨ (u,v) ∈ b) :
    (a ++ b).Perm (arcList g) :=
  arcList_split_iff.mpr ⟨ha,hb,hd,h⟩

/-- Each local set can be enumerated independently of the remote set. -/
theorem arcList_split_finset {g : Graph n} {a b : Finset (Fin n × Fin n)}
    (hd : Disjoint a b) (h : ∀ u v, g u v = true ↔ (u,v) ∈ a ∨ (u,v) ∈ b) :
    (a.toList ++ b.toList).Perm (arcList g) := by
  apply arcList_split a.nodup_toList b.nodup_toList
  · intro e he he'
    exact Finset.disjoint_left.mp hd (Finset.mem_toList.mp he) (Finset.mem_toList.mp he')
  · simpa only [Finset.mem_toList] using h

end Reach285
