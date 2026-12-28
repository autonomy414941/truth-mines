module

public import TruthMines.Results.CoveringCodeBounds.IdentityColumns

/-!
# Radius four and five over 6 and 10 symbols

Each pair of check matrices defines a code as the kernel of
`splitSyndromeHom`. The binary matrix starts with an identity block.
The last columns of the ternary and quinary matrices form reversed
identity blocks. Each base-`p` column is encoded most significant digit first.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

@[expose] public section

namespace TruthMines.Results.CoveringCodeBounds.Paired

open Syndrome (Columns)

def senaryFourBinary : Columns 2 6 9 :=
  ⟨#v[32, 16, 8, 4, 2, 1, 46, 35, 31].get⟩

def senaryFourTernary : Columns 3 5 9 :=
  ⟨#v[29, 147, 116, 178, 1, 3, 9, 27, 81].get⟩

theorem senaryRadiusFour : HasExactCoveringCode 6 9 4 648 :=
  hasExactCoveringCode_of_rows senaryFourBinary senaryFourTernary
    (by decide) (by decide) (by decide) (by decide) 4
    (List.sublistsLen 4 (List.finRange 9)) (by decide) (by decide +kernel)

def senaryFiveBinary : Columns 2 6 10 :=
  ⟨#v[32, 16, 8, 4, 2, 1, 28, 38, 45, 63].get⟩

def senaryFiveTernary : Columns 3 7 10 :=
  ⟨#v[695, 1164, 827, 1, 3, 9, 27, 81, 243, 729].get⟩

/-- These 123 of the 252 possible supports suffice for the bitmap. -/
def senaryFiveSupports : List (List (Fin 10)) :=
  [[0,1,2,3,5], [0,1,2,4,8], [0,1,2,6,9], [0,1,3,4,5], [0,1,3,4,6], [0,1,3,5,7],
   [0,1,3,5,9], [0,1,3,6,8], [0,1,4,5,7], [0,1,4,6,7], [0,1,4,6,8], [0,1,4,6,9],
   [0,1,4,7,9], [0,1,5,6,9], [0,1,6,7,8], [0,1,6,7,9], [0,2,3,4,5], [0,2,3,4,6],
   [0,2,3,5,7], [0,2,3,5,9], [0,2,3,7,9], [0,2,3,8,9], [0,2,4,5,7], [0,2,4,5,8],
   [0,2,4,5,9], [0,2,4,6,7], [0,2,4,6,8], [0,2,4,6,9], [0,2,4,7,9], [0,2,5,6,7],
   [0,2,5,6,8], [0,2,5,6,9], [0,2,5,7,9], [0,2,5,8,9], [0,2,6,7,8], [0,3,4,5,6],
   [0,3,4,5,7], [0,3,4,6,7], [0,3,4,6,9], [0,3,4,7,8], [0,3,4,7,9], [0,3,5,6,9],
   [0,3,5,7,9], [0,3,6,8,9], [0,3,7,8,9], [0,4,5,6,7], [0,4,5,7,8], [0,4,5,7,9],
   [0,4,5,8,9], [0,4,6,7,8], [0,4,6,7,9], [0,4,7,8,9], [0,5,6,8,9], [0,5,7,8,9],
   [0,6,7,8,9], [1,2,3,4,5], [1,2,3,4,7], [1,2,3,4,9], [1,2,3,5,7], [1,2,4,5,8],
   [1,2,4,6,7], [1,2,4,6,8], [1,2,4,7,9], [1,2,5,6,8], [1,2,5,7,8], [1,2,6,7,8],
   [1,2,6,7,9], [1,3,4,5,6], [1,3,4,5,7], [1,3,4,5,8], [1,3,4,5,9], [1,3,4,6,7],
   [1,3,4,6,8], [1,3,4,7,9], [1,3,5,6,7], [1,3,5,6,8], [1,3,5,7,8], [1,3,5,7,9],
   [1,3,6,7,8], [1,3,6,7,9], [1,3,7,8,9], [1,4,5,6,7], [1,4,5,6,8], [1,4,5,6,9],
   [1,4,5,7,9], [1,5,6,7,8], [2,3,4,5,6], [2,3,4,6,8], [2,3,4,7,8], [2,3,5,6,7],
   [2,3,5,6,8], [2,3,5,7,8], [2,3,5,8,9], [2,3,6,7,8], [2,3,6,8,9], [2,3,7,8,9],
   [2,4,5,6,8], [2,4,5,6,9], [2,4,6,7,8], [2,4,6,7,9], [2,4,6,8,9], [2,4,7,8,9],
   [2,5,6,7,8], [2,5,6,7,9], [2,5,6,8,9], [2,6,7,8,9], [3,4,5,6,8], [3,4,5,7,8],
   [3,4,5,8,9], [3,4,6,7,8], [3,4,6,7,9], [3,4,6,8,9], [3,4,7,8,9], [3,5,6,7,9],
   [3,5,6,8,9], [3,5,7,8,9], [3,6,7,8,9], [4,5,6,7,8], [4,5,6,7,9], [4,5,6,8,9],
   [4,5,7,8,9], [4,6,7,8,9], [5,6,7,8,9]]

theorem senaryRadiusFive : HasExactCoveringCode 6 10 5 432 :=
  hasExactCoveringCode_of_rows senaryFiveBinary senaryFiveTernary
    (by decide) (by decide) (by decide) (by decide) 5
    senaryFiveSupports (by decide) (by decide +kernel)

def denaryFourBinary : Columns 2 5 8 :=
  ⟨#v[16, 8, 4, 2, 1, 6, 29, 8].get⟩

def denaryFourQuinary : Columns 5 5 8 :=
  ⟨#v[236, 843, 359, 1, 5, 25, 125, 625].get⟩

theorem denaryRadiusFour : HasExactCoveringCode 10 8 4 1000 :=
  hasExactCoveringCode_of_rows denaryFourBinary denaryFourQuinary
    (by decide) (by decide) (by decide) (by decide) 4
    (List.sublistsLen 4 (List.finRange 8)) (by decide) (by decide +kernel)

/-- Append one fixed symbol, allowing one more error. -/
theorem denaryRadiusFive : HasCoveringBound 10 9 5 1000 :=
  hasCoveringBound_succLengthRadius (by decide) denaryRadiusFour.hasCoveringBound

def denaryLength10Binary : Columns 2 7 10 :=
  ⟨#v[64, 32, 16, 8, 4, 2, 1, 60, 79, 55].get⟩

def denaryLength10Quinary : Columns 5 6 10 :=
  ⟨#v[1530, 4736, 12216, 13638, 1, 5, 25, 125, 625, 3125].get⟩

/-- These 136 of the 252 possible supports suffice for the bitmap. -/
def denaryLength10Supports : List (List (Fin 10)) :=
  [[0,1,2,4,5], [0,1,2,4,6], [0,1,2,4,7], [0,1,2,5,6], [0,1,2,5,7], [0,1,2,7,8],
   [0,1,3,5,6], [0,1,3,5,8], [0,1,3,5,9], [0,1,3,6,8], [0,1,3,6,9], [0,1,3,8,9],
   [0,1,4,5,7], [0,1,4,5,8], [0,1,4,6,7], [0,1,4,6,8], [0,1,4,7,8], [0,1,4,7,9],
   [0,1,4,8,9], [0,1,5,6,7], [0,1,5,6,9], [0,1,5,7,8], [0,1,5,7,9], [0,1,6,7,9],
   [0,1,6,8,9], [0,1,7,8,9], [0,2,3,4,5], [0,2,3,4,6], [0,2,3,7,9], [0,2,4,5,6],
   [0,2,4,5,7], [0,2,4,5,8], [0,2,4,5,9], [0,2,4,6,7], [0,2,4,6,8], [0,2,4,6,9],
   [0,2,5,7,8], [0,2,5,7,9], [0,2,6,7,9], [0,3,4,5,7], [0,3,4,5,9], [0,3,4,6,7],
   [0,3,4,6,9], [0,3,4,7,8], [0,3,4,7,9], [0,3,5,6,7], [0,3,5,6,9], [0,3,5,7,9],
   [0,3,5,8,9], [0,3,6,7,9], [0,3,7,8,9], [0,4,5,6,7], [0,4,5,6,9], [0,4,5,7,9],
   [0,4,5,8,9], [0,4,6,7,9], [0,5,6,7,9], [0,6,7,8,9], [1,2,3,5,8], [1,2,3,5,9],
   [1,2,3,6,8], [1,2,3,6,9], [1,2,4,5,8], [1,2,4,6,7], [1,2,4,6,8], [1,2,4,6,9],
   [1,2,4,7,8], [1,2,5,6,7], [1,2,5,6,8], [1,2,5,7,8], [1,2,6,7,8], [1,2,7,8,9],
   [1,3,4,5,8], [1,3,4,5,9], [1,3,4,6,8], [1,3,4,6,9], [1,3,4,8,9], [1,3,5,6,8],
   [1,3,5,7,8], [1,3,5,8,9], [1,3,6,7,8], [1,3,6,8,9], [1,3,7,8,9], [1,4,5,6,7],
   [1,4,5,6,8], [1,4,5,7,8], [1,4,5,7,9], [1,4,5,8,9], [1,4,6,7,8], [1,4,6,7,9],
   [1,4,6,8,9], [1,4,7,8,9], [1,5,6,7,9], [1,5,7,8,9], [1,6,7,8,9], [2,3,4,5,6],
   [2,3,4,5,8], [2,3,4,5,9], [2,3,4,6,8], [2,3,4,6,9], [2,3,4,8,9], [2,3,5,6,7],
   [2,3,5,6,9], [2,3,5,7,8], [2,3,5,7,9], [2,3,5,8,9], [2,3,6,8,9], [2,3,7,8,9],
   [2,4,5,6,7], [2,4,5,6,8], [2,4,5,6,9], [2,4,5,7,8], [2,4,5,7,9], [2,4,5,8,9],
   [2,4,6,7,8], [2,4,6,7,9], [2,4,6,8,9], [2,4,7,8,9], [2,5,6,7,8], [2,5,6,7,9],
   [2,5,6,8,9], [2,5,7,8,9], [2,6,7,8,9], [3,4,5,6,7], [3,4,5,6,8], [3,4,5,6,9],
   [3,4,5,7,8], [3,4,5,8,9], [3,4,6,7,8], [3,4,6,8,9], [3,4,7,8,9], [3,5,6,8,9],
   [3,6,7,8,9], [4,5,6,7,8], [4,5,6,8,9], [4,6,7,8,9]]

theorem denaryLength10 : HasExactCoveringCode 10 10 5 5000 :=
  hasExactCoveringCode_of_rows denaryLength10Binary denaryLength10Quinary
    (by decide) (by decide) (by decide) (by decide) 5
    denaryLength10Supports (by decide) (by decide +kernel)

end TruthMines.Results.CoveringCodeBounds.Paired
