module

public import TruthMines.Core.Distributed.ExecutionCells.PriorityCells

/-!
# Opening a fixed execution coordinate into an edge

Priority-ordered cell cuts and the prism boundary, independently of any protocol semantics.
-/

@[expose] public section

namespace TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {x : Disk P A V S} {p i : P} {s t : S} {T : Finset P} {v : Option (Post A V S)}

namespace Disk

def edge (x : Disk P A V S) (p : P) (s t : S) (v : Option (Post A V S)) :
    Disk P A V S :=
  ⟨x.mem,update x.box p {s,t},update x.act p v⟩

omit [DecidableEq A] in
theorem edge_away (x : Disk P A V S) (h : i ≠ p) (s t : S) (v : Option (Post A V S)) :
    (x.edge p s t v).Same x i := ⟨by simp [edge,h],by simp [edge,h]⟩

omit [DecidableEq A] in
@[simp] theorem edge_box (x : Disk P A V S) (p : P) (s t : S) (v : Option (Post A V S)) :
    (x.edge p s t v).box p = {s,t} := by simp [edge]

omit [DecidableEq A] in
@[simp] theorem edge_act (x : Disk P A V S) (p : P) (s t : S) (v : Option (Post A V S)) :
    (x.edge p s t v).act p = v := by simp [edge]

omit [DecidableEq A] in
theorem edge_cuts (h : s ≠ t) (hp : p ∈ T) (x : Disk P A V S) (v : Option (Post A V S)) :
    (⟨p,s⟩ : Place P S) ∈ (x.edge p s t v).cuts T ∧
      (⟨p,t⟩ : Place P S) ∈ (x.edge p s t v).cuts T := by
  simp [mem_cuts,edge,h,hp]

omit [DecidableEq A] in
theorem edge_out (h : p ∉ T) (x : Disk P A V S) (s t : S) (v : Option (Post A V S)) :
    (x.edge p s t v).cuts T = x.cuts T := by
  ext a
  by_cases e : a.1 = p
  · simp [mem_cuts,e,h]
  simp only [mem_cuts,(edge_away x e s t v).1]

theorem edge_low (hs : x.box p = {s}) (hn : x.act p = none)
    (ht : s ≠ t) (hv : Post.fire t v = none) :
    (x.edge p s t v).cut ⟨p,t⟩ = x := by
  have he : ({s,t} : Finset S).erase t = {s} := by
    ext z
    simp [mem_erase]
    grind
  have hb : update x.box p {s} = x.box := by rw [← hs,update_eq_self]
  have ha : update x.act p none = x.act := by rw [← hn,update_eq_self]
  simp only [cut,edge,hit,Box.cut,update_self,hv,Post.none_apply,Post.none_trim,he,
    update_idem,hb,ha]

theorem edge_cut (a : Place P S) (hne : a.1 ≠ p)
    (hv : Post.trim (x.hit a) v = v) :
    (x.edge p s t v).cut a = (x.cut a).edge p s t v := by
  have h : (x.edge p s t v).hit a = x.hit a := by simp [hit,edge,hne]
  have ht : (fun i => Post.trim (x.hit a) (update x.act p v i)) =
      update (fun i => Post.trim (x.hit a) (x.act i)) p v := by
    funext j
    by_cases hj : j = p
    · simp [hj,hv]
    simp [hj]
  simp only [cut,h]
  simp only [edge,Box.cut,update_of_ne hne,ht,update_comm hne]

theorem edge_bd (hp : p ∈ T) (hs : x.box p = {s}) (hn : x.act p = none)
    (ht : s ≠ t) (hv : Post.fire t v = none)
    (high : ∀ a ∈ x.cuts T, Post.trim (x.hit a) v = v) :
    bd T (x.edge p s t v) =
      pt x + pt ((x.edge p s t v).cut ⟨p,s⟩) +
        bind (bd T x) (fun y => pt (y.edge p s t v)) := by
  have he : T.erase p ∪ {p} = T := by rw [union_singleton,insert_erase hp]
  have hd : Disjoint (T.erase p) {p} := disjoint_singleton_right.mpr (notMem_erase p T)
  have heq : x.cuts (T.erase p) = x.cuts T := by
    ext a
    by_cases ha : a.1 = p
    · simp [mem_cuts,ha,hs]
    simp [mem_cuts,ha]
  rw [← he,bd_union hd,he,add_comm]
  congr 1
  · rw [bd_sum,sum_singleton,edge_box,card_pair ht,ite_eq_left (by decide : 1 < 2),
      sum_insert (by simpa using ht : s ∉ ({t} : Finset S)),sum_singleton,
      edge_low hs hn ht hv,add_comm]
  · unfold bd
    rw [edge_out (notMem_erase p T),heq,sum_bind]
    refine sum_congr rfl fun a ha => ?_
    have hn' : a.1 ≠ p := fun e => by
      have := (mem_cuts.mp ha).2.1
      simp [e,hs] at this
    rw [edge_cut a hn' (high _ ha),pt_bind]

end Disk

end TruthMines.Core.Distributed.ExecutionCells.Space
