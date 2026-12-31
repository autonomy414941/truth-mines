module

public import TruthMines.Results.Interference.Homology

/-!
# Deletion and coning on simplex chains

Selecting just the terms containing a given vertex and removing it
commutes with the augmented mod-two boundary. Applying this twice
will detect exactly the simplices added by allowing a new pair.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space (Ch On pt bind cancel pt_bind zero_bind sum_bind bind_bind)

variable {E : Type} [DecidableEq E] {n : ℕ} {s : Finset E}

namespace Simplex

variable {i j : E}

def take (i : E) (s : Finset E) : Ch (Finset E) :=
  if i ∈ s then pt (s.erase i) else 0

def cone (i : E) (s : Finset E) : Ch (Finset E) :=
  if i ∈ s then 0 else pt (insert i s)

theorem take_del (i : E) (s : Finset E) :
    bind (del s) (take i) = bind (take i s) del := by
  by_cases h : i ∈ s
  · rw [del,sum_bind,← sum_erase_add _ _ h,pt_bind,take,ite_eq_right (notMem_erase i s),
      add_zero,take,ite_eq_left h,pt_bind,del]
    refine sum_congr rfl fun j hj => ?_
    have hi := mem_erase_of_ne_of_mem (mem_erase.mp hj).1.symm h
    rw [pt_bind,take,ite_eq_left hi,erase_right_comm]
  rw [take,ite_eq_right h,zero_bind]
  apply (del_on (s := s) (Q := fun a => i ∉ a)
    (fun _ _ g => h (mem_erase.mp g).2)).vanish
  intro a ha
  exact ite_eq_right ha

theorem cone_del (i : E) (s : Finset E) :
    bind (cone i s) del + bind (del s) (cone i) = pt s := by
  by_cases h : i ∈ s
  · rw [cone,ite_eq_left h,zero_bind,zero_add,del,sum_bind,← sum_erase_add _ _ h,pt_bind,
      cone,ite_eq_right (notMem_erase i s),insert_erase h,add_eq_right]
    apply sum_eq_zero
    intro j hj
    exact ite_eq_left (mem_erase_of_ne_of_mem (mem_erase.mp hj).1.symm h)
  rw [cone,ite_eq_right h,pt_bind,del,sum_insert h,erase_insert h,del,sum_bind,add_assoc]
  have e : (∑ j ∈ s, bind (pt (s.erase j)) (cone i)) =
      ∑ j ∈ s, pt ((insert i s).erase j) := by
    refine sum_congr rfl fun j hj => ?_
    have ne : i ≠ j := fun e => h (e ▸ hj)
    rw [pt_bind,cone,ite_eq_right (fun g => h (mem_erase.mp g).2),erase_insert_of_ne ne]
  rw [e,cancel,add_zero]

theorem fill_cone {K : Finset E → Prop} (i : E)
    (h : ∀ a, K a → K (insert i a)) (n : ℕ) : Fills K n := by
  intro z hz hb
  refine ⟨bind z (cone i),hz.subst ?_,?_⟩
  · intro s hs
    rw [cone]
    split
    · exact .zero
    next hi => exact .atom ⟨h s hs.1,by rw [card_insert_of_notMem hi,hs.2]⟩
  have he := hz.cong (F := fun s => bind (cone i s) del + bind (del s) (cone i))
    (G := pt) (fun s _ => cone_del i s)
  rw [hz.distrib,← bind_bind,← bind_bind z del,hb,zero_bind,add_zero] at he
  exact he

def pair (i j : E) (s : Finset E) := bind (take i s) (take j)

theorem pair_eq (ne : i ≠ j) (s : Finset E) : pair i j s =
    if i ∈ s ∧ j ∈ s then pt ((s.erase i).erase j) else 0 := by
  by_cases hi : i ∈ s
  · simp [pair,take,hi,ne.symm]
  simp [pair,take,hi]

theorem pair_del (i j : E) (s : Finset E) :
    bind (del s) (pair i j) = bind (pair i j s) del := by
  unfold pair
  rw [← bind_bind,take_del,bind_bind,bind_bind]
  have h : On (fun _ => True) (take i s) := by
    unfold take; split
    · exact .atom trivial
    exact .zero
  exact h.cong (fun a _ => take_del j a)

theorem del_pair {K : Finset E → Prop} {z : Ch (Finset E)}
    (h : On K z) (i j : E) :
    bind (bind z del) (pair i j) = bind (bind z (pair i j)) del := by
  rw [bind_bind,bind_bind]
  exact h.cong fun a _ => pair_del i j a

end Simplex

end TruthMines.Results.Interference
