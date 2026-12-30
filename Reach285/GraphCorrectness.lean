import Reach285.ReverseSuccess

/-! At the root only one initial copy is present. Every actual Fin W
walk is a mixed trace of that context. Obtain the two directions of
Lemma 7 and correctness on the exact communication-family support. -/
namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA
open scoped Classical BigOperators
variable {H t : Nat} (hh : 0 < H) (S : Fibres 128 H t) (s : Shape) (W : Nat) (hW : Fits H s W)

def rootCopy (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) : Copy H t s :=
  ⟨root 128,a,b⟩

theorem coherent_singleton (c : Copy H t s) : Coherent ({c} : Set (Copy H t s)) := by
  intro u v hu hv _ _
  exact (Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm

theorem good_singleton (c : Copy H t s) (h : Admissible s c.a c.b) :
    GoodCopies ({c} : Set (Copy H t s)) := by
  intro u hu
  have he := Set.mem_singleton_iff.mp hu
  rwa [he]

theorem decode_mixed (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) (i j : Fin W)
    (h : graph hh S s W hW a b i j = true) :
    MixedStep hh S {rootCopy s a b} (decodeVertex hh S s W hW i).val
      (decodeVertex hh S s W hW j).val := by
  obtain ⟨x,y,hx,rfl,rfl⟩ := of_decide_eq_true h
  rw [decode_on,decode_on]
  rcases hx with (⟨u,v,he,rfl,rfl⟩|⟨u,v,he,rfl,rfl⟩)|⟨u,v,he,rfl,rfl⟩
  · exact ⟨rootCopy s a b,Set.mem_singleton _,u,v,Or.inl he,rfl,rfl⟩
  · exact ⟨rootCopy s a b,Set.mem_singleton _,u,v,Or.inr (Or.inl he),rfl,rfl⟩
  · exact ⟨rootCopy s a b,Set.mem_singleton _,u,v,Or.inr (Or.inr he),rfl,rfl⟩

theorem walk_to_mixed (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (vs : List (Fin W))
    (h : walk (graph hh S s W hW a b) (source hh S s W hW) (sink hh S s W hW) vs) :
    ∃ tr : MixedTrace hh S ({rootCopy s a b} : Set (Copy H t s)),
      tr.geom.run = listRun hh S s W hW vs ∧
      tr.geom.run 0 = startKey s (root 128) ∧ tr.geom.run (length s) = finishKey s (root 128) := by
  obtain ⟨tr,hr,h0,h1⟩ := walk_to_trace hh S s W hW a b vs h
  obtain ⟨hend,hchain⟩ := h
  let l := source hh S s W hW :: vs
  have hstep : ∀ i < vs.length, MixedStep hh S ({rootCopy s a b} : Set (Copy H t s))
      (listRun hh S s W hW vs i) (listRun hh S s W hW vs (i+1)) := by
    intro i hi
    have hi' : i+1 < l.length := by simp [l]; omega
    have he := List.isChain_iff_getElem.mp hchain i hi'
    apply decode_mixed hh S s W hW a b
    change graph hh S s W hW a b (l[i]?.getD (source hh S s W hW))
      (l[i+1]?.getD (source hh S s W hW)) = true
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem hi']
    exact he
  have hlast : listRun hh S s W hW vs vs.length = finishKey s (root 128) := by
    rw [List.getLast?_eq_getElem?] at hend
    simp only [List.length_cons,Nat.add_sub_cancel] at hend
    simp only [listRun,hend,Option.getD_some,sink,decode_on]
    exact key_finish hh S s _
  have h0' : layer s (listRun hh S s W hW vs 0).1 = 0 := by
    rw [← hr,h0]; exact layer_start _
  have hn : layer s (listRun hh S s W hW vs vs.length).1 = length s := by
    rw [hlast]; exact layer_finish _
  have hlen : vs.length = length s := (run_layers _ _ h0' (fun i hi => (hstep i hi).geometry) _ le_rfl).symm.trans hn
  let mtr : MixedTrace hh S ({rootCopy s a b} : Set (Copy H t s)) :=
    ⟨tr,fun i hi => by rw [hr]; exact hstep i (by omega)⟩
  exact ⟨mtr,hr,h0,h1⟩

theorem lemma7_reverse (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (hGood : Admissible s a b) (h : reachable (graph hh S s W hW a b) (source hh S s W hW) (sink hh S s W hW)) :
    Success s a b := by
  obtain ⟨vs,hvs⟩ := h
  obtain ⟨tr,_,h0,h1⟩ := walk_to_mixed hh S s W hW a b vs hvs
  have he : E 16 (rootCopy s a b).f.V (tr.geom.Pt 0) (tr.geom.Pt (length s)) = 0 := by
    simp [rootCopy,Trace.Pt,h0,h1,startKey,finishKey,atPlace,root,pos,Geo.clock,E,energy,Geo.sq]
  exact lemma7_mixed s _ (coherent_singleton s _) (good_singleton s _ hGood) _ (Set.mem_singleton _) tr h0 he

/-- Lemma 7, the reachability equivalence (the unique-path claim is
separate and is not needed for TCS500 #285). -/
theorem lemma7 (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (hGood : Admissible s a b) :
    reachable (graph hh S s W hW a b) (source hh S s W hW) (sink hh S s W hW) ↔ Success s a b :=
  ⟨lemma7_reverse hh S s W hW a b hGood,lemma7_forward hh S s W hW a b⟩

variable (T : InputTree) (hfit : Fits H T.shape W)

theorem input_graph_correct (ht : 0 < t) (z : Bool) (θ : Mark (Dir H) t T)
    (a : Raw (Dir H) t true T.shape) (b : Raw (Dir H) t false T.shape)
    (h : 0 < (inputFamily (G := Dir H) (by change 0 < Fintype.card (Digit 128 H); rw [digit_card]; exact pow_pos hh _) ht T).raw z θ (a,b)) :
    reachable (graph hh S T.shape W hfit a b) (source hh S T.shape W hfit) (sink hh S T.shape W hfit) ↔ z = true := by
  have hs := input_support (G := Dir H) (by change 0 < Fintype.card (Digit 128 H); rw [digit_card]; exact pow_pos hh _) ht T z θ a b h
  exact (lemma7 hh S T.shape W hfit a b hs.1).trans hs.2

end
end Reach285.RecGraph
