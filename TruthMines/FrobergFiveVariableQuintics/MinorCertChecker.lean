/-!
# Pure-Kernel Binary-Search-Tree `GF(2)` Minor Certificate Checker

Defines the dependency-free computable data structures (`Mon5`, `BTree`, `RowBST`, `ColTree`) and
boolean verifier `verifyMinorCert` used to certify maximal nonsingular `GF(2)` square submatrices
of Artinian-projected Macaulay multiplication matrices for quintic forms in five variables via
pure-kernel `decide`. Soundness and lifting to `MvPolynomial (Fin 5) K` are proved in
`ArtinianMinorEngine.lean`.
-/

set_option autoImplicit false

namespace TruthMines.FrobergFiveVariableQuintics

/-- Five-variable exponent tuple `(a_0, a_1, a_2, a_3, a_4)`. -/
abbrev Mon5 := Nat × Nat × Nat × Nat × Nat

/-- Lexicographic comparison on `Mon5`. -/
def cmpMon5 (a b : Mon5) : Ordering :=
  match compare a.1 b.1 with
  | .eq => match compare a.2.1 b.2.1 with
    | .eq => match compare a.2.2.1 b.2.2.1 with
      | .eq => match compare a.2.2.2.1 b.2.2.2.1 with
        | .eq => compare a.2.2.2.2 b.2.2.2.2
        | o => o
      | o => o
    | o => o
  | o => o

/-- Checks that `m` lies in the Artinian quotient basis `A_j` (`∀ i, m_i ≤ 4` and `∑ m_i = j`). -/
def isArtinianDeg (j : Nat) (m : Mon5) : Bool :=
  m.1 ≤ 4 && m.2.1 ≤ 4 && m.2.2.1 ≤ 4 && m.2.2.2.1 ≤ 4 && m.2.2.2.2 ≤ 4 &&
  m.1 + m.2.1 + m.2.2.1 + m.2.2.2.1 + m.2.2.2.2 == j

/-- Checks that `m` has total degree `j`. -/
def isHomogDeg (j : Nat) (m : Mon5) : Bool :=
  m.1 + m.2.1 + m.2.2.1 + m.2.2.2.1 + m.2.2.2.2 == j

/-- Componentwise addition of exponent 5-tuples. -/
def addMon5 (a b : Mon5) : Mon5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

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

/-- Balanced binary search tree mapping pivot row monomials (in descending lex order) to `0..m-1`. -/
inductive RowBST where
  | empty : RowBST
  | branch : Mon5 → Nat → RowBST → RowBST → RowBST

/-- Looks up `k` in a descending-lex `RowBST`. -/
def RowBST.find? (t : RowBST) (k : Mon5) : Option Nat :=
  match t with
  | .empty => none
  | .branch mon idx l r =>
    match cmpMon5 k mon with
    | .eq => some idx
    | .gt => l.find? k
    | .lt => r.find? k

/-- Validates that a `RowBST` covers contiguous indices `[lo, hi)`, is strictly descending in
`cmpMon5` within `(lower, upper)`, and every pivot row monomial belongs to `A_j`. -/
def RowBST.validRange (j : Nat) (lo hi : Nat) (upper lower : Option Mon5) : RowBST → Bool
  | .empty => lo == hi
  | .branch mon idx l r =>
    lo ≤ idx && idx < hi && isArtinianDeg j mon &&
    (match upper with | none => true | some u => cmpMon5 mon u == .lt) &&
    (match lower with | none => true | some w => cmpMon5 w mon == .lt) &&
    l.validRange j lo idx upper (some mon) &&
    r.validRange j (idx + 1) hi (some mon) lower

/-- Balanced tree of `m` selected Macaulay columns `(formIdx, multMonomial, colIdx, twoPowCol)`. -/
inductive ColTree where
  | leaf : Nat → Mon5 → Nat → Nat → ColTree
  | node : ColTree → ColTree → ColTree

/-- Computes the `GF(2)` bitmask XOR of `bTree[r]` over all terms `t` of a form with `u + t = mon_r`. -/
def xorFormTerms (bTree : BTree Nat) (bst : RowBST) (u : Mon5) : List Mon5 → Nat → Nat
  | [], acc => acc
  | t :: ts, acc =>
    let next := match bst.find? (addMon5 u t) with
      | none => acc
      | some idx => acc ^^^ bTree.getD 0 idx
    xorFormTerms bTree bst u ts next

/-- Traverses `ColTree`, grounding `(colIdx, 2^colIdx)` against `(expIdx, expPow2)` at each leaf so
intermediate pairs remain depth-`1` literals under `whnf`. -/
def verifyColTree (s jSub : Nat) (forms : BTree (List Mon5)) (bTree : BTree Nat) (bst : RowBST)
    (colIdx curPow2 : Nat) : ColTree → Option (Nat × Nat)
  | .leaf fIdx u expIdx expPow2 =>
    if colIdx == expIdx && curPow2 == expPow2 && fIdx < s && isHomogDeg jSub u then
      let terms := forms.getD [] fIdx
      if xorFormTerms bTree bst u terms 0 == expPow2 then
        some (expIdx + 1, 2 * expPow2)
      else none
    else none
  | .node l r =>
    match verifyColTree s jSub forms bTree bst colIdx curPow2 l with
    | none => none
    | some (midIdx, midPow2) => verifyColTree s jSub forms bTree bst midIdx midPow2 r

/-- Full certificate check for an `m × m` nonsingular `GF(2)` Macaulay submatrix at `(s, j)`. -/
def verifyMinorCert (s j m : Nat) (forms : BTree (List Mon5))
    (bTree : BTree Nat) (bst : RowBST) (cTree : ColTree) : Bool :=
  5 ≤ j &&
  forms.all (fun ts => ts.all (isHomogDeg 5)) &&
  bst.validRange j 0 m none none &&
  match verifyColTree s (j - 5) forms bTree bst 0 1 cTree with
  | none => false
  | some (endIdx, _) => endIdx == m

end TruthMines.FrobergFiveVariableQuintics
