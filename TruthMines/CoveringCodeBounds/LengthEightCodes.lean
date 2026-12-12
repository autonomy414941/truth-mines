import TruthMines.CoveringCodeBounds.PairedSyndromes

/-!
# Five covering codes of length eight

Each pair of block matrices gives a code by taking the kernel of `joint`.
The columns below are base-`p` integers, padded on the left to the height
of the matrix. Each inner vector supplies the columns of one coordinate.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace TruthMines.CoveringCodeBounds.Paired

def twelvePairsLeft : Check 3 1 3 8 :=
  blocks #v[#v[7], #v[4], #v[4], #v[9], #v[4], #v[22], #v[19], #v[21]]

def twelvePairsRight : Check 2 2 6 8 :=
  blocks #v[#v[46, 25], #v[14, 9], #v[18, 49], #v[2, 1],
            #v[38, 29], #v[22, 61], #v[46, 25], #v[46, 25]]

theorem twelvePairs : HasExactCoveringCode 12 8 2 248832 :=
  hasExactCoveringCode_of_bitmap twelvePairsLeft twelvePairsRight 2 248832 (by decide)
    (List.sublistsLen 2 (List.finRange 8)) (by decide) (by decide +kernel)

def tenTriplesLeft : Check 2 1 4 8 :=
  blocks #v[#v[4], #v[2], #v[3], #v[14], #v[15], #v[8], #v[7], #v[3]]

def tenTriplesRight : Check 5 1 4 8 :=
  blocks #v[#v[476], #v[330], #v[241], #v[431], #v[105], #v[501], #v[355], #v[251]]

theorem tenTriples : HasExactCoveringCode 10 8 3 10000 :=
  hasExactCoveringCode_of_bitmap tenTriplesLeft tenTriplesRight 3 10000 (by decide)
    (List.sublistsLen 3 (List.finRange 8)) (by decide) (by decide +kernel)

def twelveTriplesLeft : Check 3 1 4 8 :=
  blocks #v[#v[70], #v[48], #v[28], #v[37], #v[30], #v[1], #v[36], #v[7]]

def twelveTriplesRight : Check 2 2 8 8 :=
  blocks #v[#v[170, 85], #v[50, 33], #v[142, 73], #v[194, 129],
            #v[210, 177], #v[40, 20], #v[122, 229], #v[58, 37]]

theorem twelveTriples : HasExactCoveringCode 12 8 3 20736 :=
  hasExactCoveringCode_of_bitmap twelveTriplesLeft twelveTriplesRight 3 20736 (by decide)
    (List.sublistsLen 3 (List.finRange 8)) (by decide) (by decide +kernel)

def twentyTriplesLeft : Check 2 2 7 8 :=
  blocks #v[#v[4, 112], #v[98, 16], #v[88, 79], #v[14, 16],
            #v[15, 91], #v[8, 104], #v[7, 52], #v[19, 63]]

def twentyTriplesRight : Check 5 1 4 8 :=
  blocks #v[#v[476], #v[330], #v[241], #v[330], #v[105], #v[231], #v[355], #v[251]]

theorem twentyTriples : HasExactCoveringCode 20 8 3 320000 :=
  hasExactCoveringCode_of_bitmap twentyTriplesLeft twentyTriplesRight 3 320000 (by decide)
    (List.sublistsLen 3 (List.finRange 8)) (by decide) (by decide +kernel)

def eighteenTriplesLeft : Check 2 1 3 8 :=
  blocks #v[#v[4], #v[2], #v[6], #v[1], #v[5], #v[3], #v[7], #v[4]]

def eighteenTriplesRight : Check 3 2 8 8 :=
  blocks #v[#v[5376, 5923], #v[516, 172], #v[1002, 4465], #v[3834, 3168],
            #v[5997, 3889], #v[1704, 2269], #v[1416, 4843], #v[3702, 2935]]

/-- Restricting to these 31 triples reduces the cost of checking the
ternary component, which has 729 scalar assignments per triple. -/
def eighteenSupports : List (List (Fin 8)) :=
  [[0,1,3], [0,1,4], [0,2,3], [0,2,4], [0,2,5], [0,2,6], [0,3,5], [0,3,6],
   [0,4,5], [0,4,6], [1,2,3], [1,2,4], [1,2,5], [1,2,6], [1,3,4], [1,3,6],
   [1,3,7], [1,4,5], [1,4,7], [1,5,6], [1,5,7], [1,6,7], [2,3,4], [2,3,5],
   [2,4,6], [2,5,6], [2,5,7], [2,6,7], [3,4,6], [3,5,6], [4,5,6]]

theorem eighteenTriples : HasExactCoveringCode 18 8 3 209952 :=
  hasExactCoveringCode_of_bitmap eighteenTriplesLeft eighteenTriplesRight 3 209952 (by decide)
    eighteenSupports (by decide) (by decide +kernel)

end TruthMines.CoveringCodeBounds.Paired
