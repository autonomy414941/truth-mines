module

public import TruthMines.Results.ThreeAdic.Parity
public import TruthMines.Results.ThreeAdic.Differences

/-!
# Two auxiliary polynomials in the squared argument

Each entry gives a coefficient list, starting with the constant term,
and an exponent. The simple factors are separated so that the residual
products admit a Bézout identity modulo two.
-/

@[expose] public section

namespace TruthMines.Results.ThreeAdic

open TruthMines.Results.ThreeAdic.Dense Core.NumberTheory.TotallyPadic

def auxiliary (a b c d : ℕ) (s : List ℤ) : List ℤ :=
  times (factors [([0,1], a), ([1,-1], b), ([1,2], c), ([2,1], d)]) s

def residual1 : List ℤ :=
  factors [([5,-1,5], 1),
    ([81,198,328,394,454,392,254,86], 1),
    ([18,4,20,-3,20,4,18], 1),
    ([9,8,0,3,7], 1),
    ([81,162,254,307,339,362,301,201,113,67], 1),
    ([9,8,19,21,13,11], 1),
    ([81,189,251,306,339,338,333,219,131], 1)]

def cert1 : List ℤ := auxiliary 32 23 7 6 residual1

def residual2 : List ℤ :=
  factors [([9,-7,9,3,13], 1),
    ([81,171,259,277,312,322,301,237,166,61], 1),
    ([27,51,67,77,54,29,19], 1),
    ([9,14,15,9,7], 2),
    ([9,5,15,9,16], 2),
    ([9,5,6,3,1,3], 1),
    ([81,90,106,118,106,128,71,29], 2),
    ([81,144,136,100,67,26,-10,-58], 1),
    ([3,4,4,4,3], 1),
    ([243,270,417,514,593,663,874,986,945,691,365], 1),
    ([81,144,244,334,355,341,242,140,63], 1)]

def cert2 : List ℤ := auxiliary 47 38 9 9 residual2

set_option maxRecDepth 8192 in
theorem residual_ne {x : A} (hx : IsIntegral ℤ x) :
    atPoint x residual1 ≠ 0 ∨ atPoint x residual2 ≠ 0 := by
  apply no_common hx _ _
    [1,1,1,0,0,0,1,1,0,0,0,0,1,0,1,1,1,1,1,1,1,1,0,1,0,1,1,1,0,1,1,1,0,0,0,
     1,0,0,0,1,0,0,1,0,1,1,0,1,0,1,1,1,1,0,0,0,0,1,1,1,1,1,1,0,1,1,1,1,0,0,1,0,1,0,1,0,1]
    [1,0,1,0,0,0,1,1,1,0,0,0,1,0,0,1,1,0,0,0,0,0,1,0,1,0,1,0,1,1]
  decide +kernel

set_option maxRecDepth 8192 in
theorem cert1_size : cert1.length = 109+1 ∧ 0 < mass cert1 ∧
    3^(2*109+1) * mass cert1 ^ 4 ≤ 3^(4*91) := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem cert1_test : test cert1 91 109 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem cert2_size : cert2.length = 186+1 ∧ 0 < mass cert2 ∧
    3^(2*186+1) * mass cert2 ^ 4 ≤ 3^(4*157) := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem cert2_test : test cert2 157 186 := by
  decide +kernel

end TruthMines.Results.ThreeAdic
