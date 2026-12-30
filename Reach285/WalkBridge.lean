import Reach285.MacroEnergy

/-! Convert every walk in the padded Fin W graph into a full geometric
trace. Number of physical edges follows from layering, not from an
assumption that the walk stays in one logical copy. -/
namespace Reach285.RecGraph
noncomputable section
open Geo AtlasA
open scoped Classical
variable {H t : Nat} {hh : 0 < H} {S : Fibres 128 H t} {s : Shape}

theorem run_layers (run : Nat → Key H s) (n : Nat) (h0 : layer s (run 0).1 = 0)
    (hstep : ∀ i < n, Step hh S s (run i) (run (i+1))) :
    ∀ i ≤ n, layer s (run i).1 = i := by
  intro i hi
  induction i with
  | zero => exact h0
  | succ i ih =>
    rw [(hstep i (by omega)).layer_step,ih (by omega)]

theorem ofRun (run : Nat → Key H s) (n : Nat)
    (h0 : layer s (run 0).1 = 0) (hn : layer s (run n).1 = length s)
    (hstep : ∀ i < n, Step hh S s (run i) (run (i+1))) :
    ∃ tr : Trace hh S s, tr.run = run := by
  have he := run_layers run n h0 hstep
  have hn' : length s = n := hn.symm.trans (he n le_rfl)
  refine ⟨⟨run,?_,?_⟩,rfl⟩
  · intro i hi
    exact he i (by omega)
  · intro i hi
    exact hstep i (by omega)

variable (hh S s) (W : Nat) (hW : Fits H s W)

def source : Fin W := embed hh S s W hW (physical hh S s (root 128) (start s))
def sink : Fin W := embed hh S s W hW (physical hh S s (root 128) (finish s))

theorem source_ne_sink : source hh S s W hW ≠ sink hh S s W hW := by
  intro h
  have hp := (physical_eq_iff hh S s (root 128) _ _).mp ((embed hh S s W hW).injective h)
  rw [place_start,place_finish] at hp
  have he := congrArg (layer s) hp.1
  rw [layer_start,layer_finish] at he
  exact (length_pos s).ne' he.symm

/-- Isolated surplus vertices use an arbitrary default key; they
cannot occur as endpoints of a present graph edge. -/
def decodeVertex (i : Fin W) : Physical hh S s (root 128) :=
  if h : ∃ x, embed hh S s W hW x = i then h.choose else physical hh S s (root 128) (start s)

theorem decode_on (x : Physical hh S s (root 128)) :
    decodeVertex hh S s W hW (embed hh S s W hW x) = x := by
  unfold decodeVertex
  split
  · rename_i h
    exact (embed hh S s W hW).injective h.choose_spec
  · rename_i h
    exact False.elim (h ⟨x,rfl⟩)

theorem decode_step (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s) (i j : Fin W)
    (h : graph hh S s W hW a b i j = true) :
    Step hh S s (decodeVertex hh S s W hW i).val (decodeVertex hh S s W hW j).val := by
  obtain ⟨x,y,hx,rfl,rfl⟩ := of_decide_eq_true h
  rw [decode_on,decode_on]
  exact arc_step hh S s (root 128) a b x y hx

def listRun (vs : List (Fin W)) (i : Nat) : Key H s :=
  (decodeVertex hh S s W hW ((source hh S s W hW :: vs)[i]?.getD (source hh S s W hW))).val

theorem walk_to_trace (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (vs : List (Fin W))
    (h : walk (graph hh S s W hW a b) (source hh S s W hW) (sink hh S s W hW) vs) :
    ∃ tr : Trace hh S s, tr.run = listRun hh S s W hW vs ∧
      tr.run 0 = startKey s (root 128) ∧ tr.run (length s) = finishKey s (root 128) := by
  obtain ⟨hend,hchain⟩ := h
  let l := source hh S s W hW :: vs
  have hstart : listRun hh S s W hW vs 0 = startKey s (root 128) := by
    simp only [listRun,List.getElem?_cons_zero,Option.getD_some,source,decode_on]
    exact key_start hh S s _
  have hlast : listRun hh S s W hW vs vs.length = finishKey s (root 128) := by
    rw [List.getLast?_eq_getElem?] at hend
    simp only [List.length_cons,Nat.add_sub_cancel] at hend
    simp only [listRun,hend,Option.getD_some,sink,decode_on]
    exact key_finish hh S s _
  have hstep : ∀ i < vs.length, Step hh S s (listRun hh S s W hW vs i)
      (listRun hh S s W hW vs (i+1)) := by
    intro i hi
    have hi' : i+1 < l.length := by simp [l]; omega
    have he := List.isChain_iff_getElem.mp hchain i hi'
    apply decode_step hh S s W hW a b
    change graph hh S s W hW a b (l[i]?.getD (source hh S s W hW))
      (l[i+1]?.getD (source hh S s W hW)) = true
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem hi']
    exact he
  have h0 : layer s (listRun hh S s W hW vs 0).1 = 0 := by
    rw [hstart]; exact layer_start _
  have hn : layer s (listRun hh S s W hW vs vs.length).1 = length s := by
    rw [hlast]; exact layer_finish _
  have hlen : vs.length = length s := (run_layers _ _ h0 hstep _ le_rfl).symm.trans hn
  obtain ⟨tr,htr⟩ := ofRun _ _ h0 hn hstep
  exact ⟨tr,htr,by rwa [htr],by rwa [htr,← hlen]⟩

/-- In particular every actual root path has zero parent energy, and
its recovered sixteen virtual/ordinary position differences vanish. -/
theorem root_zero_trace (a : Raw (Dir H) t true s) (b : Raw (Dir H) t false s)
    (vs : List (Fin W))
    (h : walk (graph hh S s W hW a b) (source hh S s W hW) (sink hh S s W hW) vs) :
    ∃ tr : Trace hh S s, tr.run = listRun hh S s W hW vs ∧
      ∀ i < 16, err 0 (tr.virtualPoints i) (tr.virtualPoints (i+1)) = 0 := by
  obtain ⟨tr,hr,h0,h1⟩ := walk_to_trace hh S s W hW a b vs h
  have he : E 16 0 (tr.Pt 0) (tr.Pt (length s)) = 0 := by
    simp [Trace.Pt,h0,h1,startKey,finishKey,atPlace,root,pos,Geo.clock,scale,E,energy,Geo.sq]
  exact ⟨tr,hr,(lemma6 tr 0).2 he⟩

end
end Reach285.RecGraph
