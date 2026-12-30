module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Rat.Defs
public import TruthMines.Core.Combinatorics.DifferencePacking

/-!
# Statements for Difference Triangle Sets and HOSC Memory Limits

Core extremal predicates (`dtsMaxScope`, `IsOptimalScopeDTS`, `IsSimultaneousOptimalDTS`,
`hoscEncodingMemoryRatio`) over `TruthMines.Core.Combinatorics.DifferencePacking` and the two
headline claims:
* `Claim.simultaneousOptimalK4Order9_holds`: resolution of the open `(9, 4)` simultaneous
  optimality problem of Shehadeh et al. (2025),
* `Claim.zeroExcessK3Records16To30AndHosc1086_holds`: eleven new zero-excess perfect `(L, 3)`-DTSs
  (`16 ≤ L ≤ 30`) and the improved `5 / 6 + 1 / 1086` HOSC `M = 3` encoding memory limit.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open TruthMines.Core.Combinatorics.DifferencePacking

namespace TruthMines.Results.DifferenceTriangleSets

/-- Maximum ruler top mark `max_{r} (A r).scope` of an `(n, k)`-ruler family (`0` when `n = 0`). -/
def dtsMaxScope {n k : Nat} (A : Fin n → NormalizedRuler k) : Nat :=
  Finset.univ.sup (fun r : Fin n => (A r).scope)

/-- `A` is a minimum-scope (optimal) `(n, k)`-Difference Triangle Set. -/
def IsOptimalScopeDTS {n k : Nat} (A : Fin n → NormalizedRuler k) : Prop :=
  IsDifferenceTriangleSet A ∧
    ∀ B : Fin n → NormalizedRuler k, IsDifferenceTriangleSet B → dtsMaxScope A ≤ dtsMaxScope B

/-- `A` is an `(n, k)`-Difference Triangle Set that simultaneously minimizes both the maximum
ruler length (`dtsMaxScope`) and the sum of ruler lengths (`dtsSumOfLengths`) among all
`(n, k)`-DTSs. -/
def IsSimultaneousOptimalDTS {n k : Nat} (A : Fin n → NormalizedRuler k) : Prop :=
  IsOptimalScopeDTS A ∧
    ∀ B : Fin n → NormalizedRuler k, IsDifferenceTriangleSet B →
      dtsSumOfLengths A ≤ dtsSumOfLengths B

/-- Exact rational Higher-Order Staircase Code (HOSC) encoding memory ratio
`(∑_{r=0}^{n-1} (A r).scope) / (baseGolombScope * n^2)` at fixed sidelength `S`. -/
def hoscEncodingMemoryRatio {n k : Nat} (baseGolombScope : Nat)
    (A : Fin n → NormalizedRuler k) : Rat :=
  (dtsSumOfLengths A : Rat) / ((baseGolombScope : Rat) * (n : Rat) ^ 2)

/-- Resolution of the open `(L = 9, M = 4)` simultaneous-optimality case of Shehadeh et al. (2025). -/
def Claim.simultaneousOptimalK4Order9_holds : Prop :=
  ∃ A : Fin 9 → NormalizedRuler 4,
    IsSimultaneousOptimalDTS A ∧
    dtsMaxScope A = 91 ∧
    dtsSumOfLengths A = 743 ∧
    hoscEncodingMemoryRatio 11 A = (743 : Rat) / 891 ∧
    IsOpticalOrthogonalCode 183 5 (fun r => rulerCodeword 183 (A r))

/-- Eleven new zero-excess perfect `(L, 3)`-DTSs (`16 ≤ L ≤ 30`) and the improved
`5 / 6 + 1 / 1086` infinite-family HOSC `M = 3` encoding memory limit. -/
def Claim.zeroExcessK3Records16To30AndHosc1086_holds : Prop :=
  (∀ L ∈ ({16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 30} : Finset Nat),
    ∃ A : Fin L → NormalizedRuler 3,
      IsPerfectDTS A ∧
      IsSimultaneousOptimalDTS A ∧
      dtsMaxScope A = 6 * L ∧
      dtsSumOfLengths A = 5 * L ^ 2 + L ∧
      IsCyclicDifferenceFamily (12 * L + 1)
        (fun r i => (((A r).marks i : Nat) : ZMod (12 * L + 1))) ∧
      IsOpticalOrthogonalCode (12 * L + 1) 4
        (fun r => rulerCodeword (12 * L + 1) (A r))) ∧
  (∃ (L : Nat → Nat) (A : (m : Nat) → Fin (L m) → NormalizedRuler 3),
    StrictMono L ∧
    (∀ m : Nat, IsPerfectDTS (A m) ∧ IsOptimalScopeDTS (A m) ∧ dtsMaxScope (A m) = 6 * L m) ∧
    (∀ m : Nat,
      (dtsSumOfLengths (A m) : Rat) =
        ((5 : Rat) + 1 / 181) * (L m : Rat) ^ 2 + ((1 : Rat) - 30 / 181) * (L m : Rat)) ∧
    (∀ m : Nat,
      hoscEncodingMemoryRatio 6 (A m) =
        (5 : Rat) / 6 + (1 : Rat) / 1086 + (151 : Rat) / (1086 * (L m : Rat))) ∧
    (∀ m : Nat, 1 ≤ m → hoscEncodingMemoryRatio 6 (A m) < (5 : Rat) / 6 + (1 : Rat) / 546) ∧
    (∀ ε : Rat, 0 < ε → ∃ M : Nat, ∀ m : Nat, M ≤ m →
      hoscEncodingMemoryRatio 6 (A m) < (5 : Rat) / 6 + (1 : Rat) / 1086 + ε))

end TruthMines.Results.DifferenceTriangleSets
