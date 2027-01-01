module

public import TruthMines.Core.Verification.IndexedBinaryTree

/-! # Kernel checker for binary Macaulay minor certificates

The row payload may be an exponent tuple itself or a tuple paired with its
checked packed key. The column payload may likewise carry a precomputed key.
Both encodings share the same balanced trees, index checks, and XOR traversal.
The correctness of the lookup and column payload is proved in the soundness
module; neither cached keys nor claimed column powers are trusted.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Verification.ColumnMinorChecker

open TruthMines.Core.Verification.IndexedBinaryTree

universe u v w

/-- Row data in descending key order, with each node carrying its row index. -/
inductive RowBST (P : Type u) where
  | empty : RowBST P
  | branch : P → Nat → RowBST P → RowBST P → RowBST P

/-- Balanced, indexed column tree. The final two leaf fields ground the index and power of two. -/
inductive ColTree (P : Type u) where
  | leaf : Nat → P → Nat → Nat → ColTree P
  | node : ColTree P → ColTree P → ColTree P

variable {P : Type u} {Key : Type v} {M : Type w}

/-- Look up a key using a descending-order comparison. -/
def RowBST.find? (cmp : Key → Key → Ordering) (key : P → Key)
    (t : RowBST P) (k : Key) : Option Nat :=
  match t with
  | .empty => none
  | .branch p idx l r =>
    match cmp k (key p) with
    | .eq => some idx
    | .gt => l.find? cmp key k
    | .lt => r.find? cmp key k

/-- Validate the contiguous index interval, the strict key bounds, and every row payload. -/
def RowBST.validRange (cmp : Key → Key → Ordering) (key : P → Key)
    (valid : P → Bool) (lo hi : Nat) (upper lower : Option Key) : RowBST P → Bool
  | .empty => lo == hi
  | .branch p idx l r =>
    lo ≤ idx && idx < hi && valid p &&
    (match upper with | none => true | some u => cmp (key p) u == .lt) &&
    (match lower with | none => true | some w => cmp w (key p) == .lt) &&
    RowBST.validRange cmp key valid lo idx upper (some (key p)) l &&
    RowBST.validRange cmp key valid (idx + 1) hi (some (key p)) lower r

/-- Extract the full row payload at an index. The default is used outside the validated interval. -/
def RowBST.atIdx (zero : P) : RowBST P → Nat → P
  | .empty, _ => zero
  | .branch p idx l r, i =>
    if i = idx then p else if i < idx then l.atIdx zero i else r.atIdx zero i

/-- List of column payloads in order, after projecting their mathematical data. -/
def ColTree.toList (view : P → M) : ColTree P → List (Nat × M)
  | .leaf f p _ _ => [(f, view p)]
  | .node l r => l.toList view ++ r.toList view

/-- XOR of the bit masks selected by the actual term lookup. -/
def xorTerms (bTree : BTree Nat) (lookup : P → Option Nat) : List P → Nat → Nat
  | [], acc => acc
  | p :: ps, acc =>
    let next := match lookup p with
      | none => acc
      | some idx => acc ^^^ bTree.getD 0 idx
    xorTerms bTree lookup ps next

/-- Verify every leaf, grounding its index and power of two, without flattening the tree. -/
def verifyColTree (valid : Nat → P → Bool) (value : Nat → P → Nat)
    (colIdx curPow2 : Nat) : ColTree P → Option (Nat × Nat)
  | .leaf f p expIdx expPow2 =>
    if colIdx == expIdx && curPow2 == expPow2 && valid f p then
      if value f p == expPow2 then some (expIdx + 1, 2 * expPow2) else none
    else none
  | .node l r =>
    match verifyColTree valid value colIdx curPow2 l with
    | none => none
    | some (midIdx, midPow2) => verifyColTree valid value midIdx midPow2 r

/-- Full certificate check, using the encoding's explicit degree and row-validation conditions. -/
def verifyMinorCert (m : Nat) (ready rowsOk : Bool) (valid : Nat → P → Bool)
    (value : Nat → P → Nat) (cTree : ColTree P) : Bool :=
  ready && rowsOk &&
  match verifyColTree valid value 0 1 cTree with
  | none => false
  | some (endIdx, _) => endIdx == m

end TruthMines.Core.Verification.ColumnMinorChecker
