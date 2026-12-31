module

public import TruthMines.Results.Interference.Link

/-!
# Edge deletion and explosion for flag complexes

The mod-two chain proof uses the edge step in Meshulam's game. If an
old cycle fills after allowing a pair, the part of its filling using the
pair projects to a cycle on their common link. Lift a filling on that
link to cancel the new part without changing the boundary.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space (Ch On pt bind cancel pt_bind add_bind zero_bind bind_bind)

namespace Graph

variable {E : Type} [DecidableEq E] {n : ℕ} {s A : Finset E}
  {i j : E} {C : E → E → Prop}

open Simplex
open TruthMines.Core.Distributed.ExecutionCells.Space (keep)

def attach (i j : E) (s : Finset E) := pt (insert i (insert j s))

private theorem original {z : Ch (Finset E)}
    (h : On (Layer (Clique A (allow C i j)) n) z) (ne : i ≠ j)
    (drop : bind z (pair i j) = 0) : On (Layer (Clique A C) n) z := by
  let contains (s : Finset E) := i ∈ s ∧ j ∈ s
  have he : keep contains z = 0 := by
    have eq : keep contains z = bind (bind z (pair i j)) (attach i j) := by
      rw [bind_bind]
      apply h.cong
      intro s _
      rw [pair_eq ne]
      by_cases g : contains s
      · obtain ⟨hi,hj⟩ := g
        simp only [contains,hi,hj,and_self,ite_true,pt_bind,attach]
        rw [insert_erase (mem_erase_of_ne_of_mem ne.symm hj),insert_erase hi]
      simp only [contains] at g
      simp only [contains,g,ite_false,zero_bind]
    rw [eq,drop,zero_bind]
  have rest := h.rest contains
  rw [he,add_zero] at rest
  exact rest.mono fun _ hx => ⟨hx.1.1.restore hx.2,hx.1.2⟩

private theorem del_layer {z : Ch (Finset E)} (h : On (Layer (Clique A C) (n+1)) z) :
    On (Layer (Clique A C) n) (bind z del) := by
  apply h.subst
  intro s hs
  exact del_on fun i hi => ⟨hs.1.sub (erase_subset ..),by rw [card_erase_of_mem hi,hs.2]; omega⟩

theorem deletion (g : GraphLaw C) (hi : i ∈ A) (hj : j ∈ A) (conflict : ¬ C i j)
    (deleted : Fills (Clique A (allow C i j)) (n+1))
    (exploded : Fills (Clique (link A C i j) C) n) :
    Fills (Clique A C) (n+1) := by
  intro z hz hb
  have ne := g.distinct conflict
  obtain ⟨w,hw,he⟩ := deleted z (hz.mono fun _ h => ⟨h.1.weaken i j,h.2⟩) hb
  have drop : bind z (pair i j) = 0 := by
    apply hz.vanish
    intro s hs
    rw [pair_eq ne,ite_eq_right (fun h => conflict (hs.1.2 i h.1 j h.2))]
  have proj : On (Layer (Clique (link A C i j) C) n) (bind w (pair i j)) := by
    apply hw.subst
    intro s hs
    rw [pair_eq ne]
    split
    next h => exact .atom (extracted hs ne h.1 h.2)
    exact .zero
  obtain ⟨v,hv,hv'⟩ := exploded _ proj (by rw [← del_pair hw,he,drop])
  let t := bind v (attach i j)
  have ht : On (Layer (Clique A (allow C i j)) (n+1+1+1)) t :=
    hv.subst (fun _ hs => .atom (restored g conflict hi hj hs))
  have lift : bind t (pair i j) = v := by
    unfold t
    rw [bind_bind]
    apply hv.cong (G := pt)
    intro s hs
    obtain ⟨ni,nj⟩ := g.avoids conflict hs.1
    rw [attach,pt_bind,pair_eq ne,ite_eq_left (by simp),
      erase_insert (by simp [ne,ni]),erase_insert nj]
  refine ⟨w + bind t del,original (hw.add (del_layer ht)) ne ?_,?_⟩
  · rw [add_bind,del_pair ht,lift,hv',cancel]
  rw [add_bind,bind_bind,ht.vanish (fun x _ => del_square x),add_zero,he]

end Graph

end TruthMines.Results.Interference
