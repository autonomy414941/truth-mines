module

public import TruthMines.Core.Verification.ExponentTuple
public import TruthMines.Core.Verification.ColumnMinorChecker

/-! # Quintic certificate payload encoding

The common certificate trees and checker are in `Core.Verification.ColumnMinorChecker`.
This file preserves the fixed literal layout and descending lexicographic comparison used by the existing
5-variable, degree-5 certificate data.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.FrobergFiveVariableQuintics

open TruthMines.Core.Verification.IndexedBinaryTree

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

abbrev isArtinianDeg (j : Nat) (m : Mon5) : Bool :=
  TruthMines.Core.Verification.ExponentTuple.isArtinianDeg 4 5 j m

abbrev isHomogDeg (j : Nat) (m : Mon5) : Bool :=
  TruthMines.Core.Verification.ExponentTuple.isHomogDeg 4 j m

abbrev addMon5 (a b : Mon5) : Mon5 := TruthMines.Core.Verification.ExponentTuple.add 4 a b

abbrev RowBST := TruthMines.Core.Verification.ColumnMinorChecker.RowBST Mon5
abbrev ColTree := TruthMines.Core.Verification.ColumnMinorChecker.ColTree Mon5

namespace RowBST

abbrev empty : RowBST := TruthMines.Core.Verification.ColumnMinorChecker.RowBST.empty
abbrev branch (mon : Mon5) (idx : Nat) (l r : RowBST) : RowBST :=
  TruthMines.Core.Verification.ColumnMinorChecker.RowBST.branch mon idx l r

abbrev find? (t : RowBST) (k : Mon5) : Option Nat :=
  TruthMines.Core.Verification.ColumnMinorChecker.RowBST.find? cmpMon5 id t k

abbrev validRange (j lo hi : Nat) (upper lower : Option Mon5) (t : RowBST) : Bool :=
  TruthMines.Core.Verification.ColumnMinorChecker.RowBST.validRange cmpMon5 id (isArtinianDeg j) lo hi upper lower t

abbrev atIdx (t : RowBST) (i : Nat) : Mon5 :=
  TruthMines.Core.Verification.ColumnMinorChecker.RowBST.atIdx (0, 0, 0, 0, 0) t i

end RowBST

namespace ColTree

abbrev leaf (fIdx : Nat) (u : Mon5) (expIdx expPow2 : Nat) : ColTree :=
  TruthMines.Core.Verification.ColumnMinorChecker.ColTree.leaf fIdx u expIdx expPow2

abbrev node (l r : ColTree) : ColTree := TruthMines.Core.Verification.ColumnMinorChecker.ColTree.node l r

abbrev toList (t : ColTree) : List (Nat × Mon5) :=
  TruthMines.Core.Verification.ColumnMinorChecker.ColTree.toList id t

end ColTree

abbrev xorFormTerms (bTree : BTree Nat) (bst : RowBST) (u : Mon5)
    (ts : List Mon5) (acc : Nat) : Nat :=
  TruthMines.Core.Verification.ColumnMinorChecker.xorTerms bTree (fun t => bst.find? (addMon5 u t)) ts acc

def verifyColTree (s jSub : Nat) (forms : BTree (List Mon5))
    (bTree : BTree Nat) (bst : RowBST) (colIdx curPow2 : Nat) (cTree : ColTree) :
    Option (Nat × Nat) :=
  TruthMines.Core.Verification.ColumnMinorChecker.verifyColTree (fun f u => f < s && isHomogDeg jSub u)
    (fun f u => xorFormTerms bTree bst u (forms.getD [] f) 0) colIdx curPow2 cTree

/-- Original full certificate check with the encoding-specific degree and key conditions. -/
def verifyMinorCert (s j m : Nat) (forms : BTree (List Mon5))
    (bTree : BTree Nat) (bst : RowBST) (cTree : ColTree) : Bool :=
  TruthMines.Core.Verification.ColumnMinorChecker.verifyMinorCert m
    (5 ≤ j && forms.all (fun ts => ts.all (isHomogDeg 5))) (bst.validRange j 0 m none none)
    (fun f u => f < s && isHomogDeg (j - 5) u)
    (fun f u => xorFormTerms bTree bst u (forms.getD [] f) 0) cTree

end TruthMines.FrobergFiveVariableQuintics
