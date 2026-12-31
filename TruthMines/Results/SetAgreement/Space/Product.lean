module

public import TruthMines.Results.SetAgreement.Space.Faces
public import TruthMines.Core.Distributed.ExecutionCells.Product

/-!
# Products with vertical factors

An inner team supplies a bank and its factors. All other factors are
taken from a surrounding cell. When the exterior workers have no
active posts, the boundary separates into inner and exterior cuts.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.RegisterDisk

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space.Disk

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y z : Disk P A V S}
  {i : P} {a : Place P S} {R T U : Finset P}

theorem cut_outside (g : W.Good M) (h : W.Fit M x)
    (hs : R ⊆ W.team) (hv : ∀ i ∈ W.team, i ∉ R → x.act i = none)
    (ha : a ∈ x.cuts R) (hi : i ∉ R) : (x.cut a).Same x i := by
  by_cases ht : i ∈ W.team
  · have hn : i ≠ a.1 := fun e => hi (e.symm ▸ (mem_cuts.mp ha).1)
    exact ⟨cut_away hn,by rw [cut_other hn,hv i ht hi,Post.trim_none]⟩
  exact (h.out_cut g (cuts_mono hs x ha) ht).trans (h.outside _ ht).symm

theorem graft_cut_in (g : W.Good M) (h : W.Fit M (graft R x y))
    (hs : R ⊆ W.team) (hv : ∀ i ∈ W.team, i ∉ R → x.act i = none)
    (ha : a ∈ y.cuts R) : (graft R x y).cut a = graft R x (y.cut a) := by
  have hi := (mem_cuts.mp ha).1
  refine ext_same (cut_mem (a := a) (y := y) rfl (graft_in hi x y)) fun j => ?_
  by_cases hj : j ∈ R
  · exact (same_cut (graft_in hi x y) (graft_in hj x y)).trans (graft_in hj _ _).symm
  have hf : ∀ i ∈ W.team, i ∉ R → (graft R x y).act i = none :=
    fun k hk he => (graft_out he _ _).2.trans (hv k hk he)
  have he := cuts_same (R := R) (fun _ h => graft_in h x y)
  exact ((cut_outside g h hs hf (he.symm ▸ ha) hj).trans (graft_out hj x y)).trans
    (graft_out hj _ _).symm

theorem bd_graft (g : W.Good M) (h : W.Fit M (graft R x y))
    (hs : R ⊆ W.team) (hv : ∀ i ∈ W.team, i ∉ R → x.act i = none) :
    bd W.team (graft R x y) =
      bind (bd R y) (fun z => pt (graft R x z)) +
      ∑ a ∈ x.cuts (W.team \ R), pt (graft R (x.cut a) y) := by
  have he := bd_union (T := W.team \ R) (U := R) sdiff_disjoint (graft R x y)
  rw [sdiff_union_of_subset hs] at he
  rw [he,add_comm]
  congr 1
  · unfold bd
    rw [cuts_same (R := R) (fun _ h => graft_in h x y),sum_bind]
    exact sum_congr rfl fun _ ha => congrArg pt (graft_cut_in g h hs hv ha)
  unfold bd
  rw [cuts_same (R := W.team \ R) (fun _ hi => graft_out (mem_sdiff.mp hi).2 x y)]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ht,hn⟩ := mem_sdiff.mp (mem_cuts.mp ha).1
  rw [graft_cut_out hn (hv _ ht hn)]

end TruthMines.Results.SetAgreement.Space.RegisterDisk
