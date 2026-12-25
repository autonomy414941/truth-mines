module

public import TruthMines.Results.Pestov.Ordering

/-! # Matching two orderings on a strip of levels

Start at the identity on the upper levels and descend, lifting a
permutation of the parents to the unique permutation of children
that carries one labeling to the other. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Results.Pestov

def liftLayer (x y : Orders) (n : ℕ) (p : Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun k := child x n (p (k/2)) (label y n k)
  invFun k := child y n (p.symm (k/2)) (label x n k)
  left_inv k := by simp
  right_inv k := by simp

def matchLayer (x y : Orders) (H n : ℕ) : Equiv.Perm ℕ :=
  if _ : n < H then liftLayer x y n (matchLayer x y H (n+1)) else 1
termination_by H - n

def matching (x y : Orders) (H : ℕ) : Tree :=
  ⟨matchLayer x y H, by
    intro n k
    rw [matchLayer]
    split
    · exact child_parent _ _ _ _
    · rw [matchLayer, dite_eq_right (by omega)]
      rfl⟩

theorem matching_spec (x y : Orders) (H n k : ℕ) (h : n < H) :
    pull x (matching x y H) (n,k) = y (n,k) := by
  change label x n (matchLayer x y H n (2*k)) = y (n,k)
  rw [matchLayer, dite_eq_left h]
  exact (label_child _ _ _ _).trans (label_left y n k)

theorem pull_dense (x : Orders) : DenseRange (pull x) := by
  intro y
  rw [mem_closure_iff_nhds]
  intro U hu
  obtain ⟨F, hF⟩ := finite_control hu
  let H := F.sup Prod.fst + 1
  refine ⟨pull x (matching x y H), hF _ ?_, _, rfl⟩
  intro v hv
  exact matching_spec x y H v.1 v.2
    (Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hv))

end TruthMines.Results.Pestov
