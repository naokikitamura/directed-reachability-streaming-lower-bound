import Reach285

/-! Independent release check:
The target is expanded explicitly from the versioned official statement,
not imported from the unproved Prove2Me theorem stub. -/
open AtlasA AtlasA.Stream
attribute [local instance] Classical.propDecidable

theorem release_target :
    ¬ (∃ (A : Machine) (C a b : Nat),
      ∀ (n : Nat) (g : Graph n) (s t : Fin n) (es : List (Fin n × Fin n)),
        2 ≤ n → s ≠ t → (∀ i, g i i = false) → es.Perm (arcList g) →
        let args := natListCode [n, s.val, t.val]
        let x := edgeBits es
        resource A args x (C*n*logSize n^a) (C*logSize n^b) true ∧
          finalOutput A args x ∧
          halts A args x (fun y => ∃ b, y = [b]) ∧
          prob A args x (fun y => y = [decide (reachable g s t)]) ≥ 2/3) :=
  solution

#print axioms release_target
