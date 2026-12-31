module

/-! # Indexed binary term trees

Pure kernel data and the lookup preservation theorem, used by the
column-minor checker without importing any polynomial algebra.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Verification.IndexedBinaryTree

/-- Balanced indexed binary tree for `O(log m)` random access without deep linear recursion. -/
inductive BTree (α : Type) where
  | empty : BTree α
  | leaf : α → BTree α
  | node : Nat → BTree α → BTree α → BTree α

/-- Looks up index `idx` in `BTree α`, returning `dflt` if out of bounds. -/
def BTree.getD {α : Type} (dflt : α) (t : BTree α) (idx : Nat) : α :=
  match t with
  | .empty => dflt
  | .leaf v => if idx == 0 then v else dflt
  | .node leftSz l r =>
    if idx < leftSz then l.getD dflt idx else r.getD dflt (idx - leftSz)

/-- Checks predicate `p` at every leaf of `BTree α`. -/
def BTree.all {α : Type} (p : α → Bool) : BTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node _ l r => l.all p && r.all p

theorem BTree.all_getD {α : Type} (p : α → Bool) (dflt : α) (hdflt : p dflt = true)
    (t : BTree α) (hall : t.all p = true) (idx : Nat) :
    p (t.getD dflt idx) = true := by
  induction t generalizing idx with
  | empty => simpa [BTree.getD] using hdflt
  | leaf v =>
    simp only [BTree.all] at hall
    unfold BTree.getD
    split
    · exact hall
    · exact hdflt
  | node leftSz l r ihl ihr =>
    simp only [BTree.all, Bool.and_eq_true] at hall
    unfold BTree.getD
    split
    · exact ihl hall.1 idx
    · exact ihr hall.2 (idx - leftSz)

end TruthMines.Core.Verification.IndexedBinaryTree
