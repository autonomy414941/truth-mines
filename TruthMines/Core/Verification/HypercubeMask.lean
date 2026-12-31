module

/-!
# Pure-kernel hypercube edge masks and common incidence tables

The bit operations are the original bitwise-free Nat arithmetic recursions.
The ordered Q₂/Q₃/Q₄ edge-index tables use the same canonical labeling
in both existing flag certificates. This file imports no Mathlib.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Verification.HypercubeMask

/-! ## Bitwise-Free Mask Primitives -/

/-- Extract bit `i` of a `Nat` mask using pure GMP `Nat.div`/`Nat.mod`/`Nat.pow`. -/
def bit (m i : Nat) : Nat :=
  Nat.mod (Nat.div m (Nat.pow 2 i)) 2

/-- Sum bits of `m` over a list of edge indices. -/
def popcountList (m : Nat) : List Nat → Nat
  | [] => 0
  | e :: rest => Nat.add (bit m e) (popcountList m rest)

/-- Popcount of the low `len` bits of `m`. -/
def popcountN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => Nat.add (Nat.mod m 2) (popcountN n (Nat.div m 2))

/-- Extract a submask from `m` along an ordered list of edge indices. -/
def extractMaskGo (m : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | pow2, e :: rest =>
    Nat.add (Nat.mul (bit m e) pow2) (extractMaskGo m (Nat.mul pow2 2) rest)

def extractMask (m : Nat) (es : List Nat) : Nat :=
  extractMaskGo m 1 es

/-- Permute bit positions of a mask according to an edge permutation list `ep` (`i ↦ ep[i]`). -/
def permMaskGo (m : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | idx, ni :: rest =>
    Nat.add (Nat.mul (bit m idx) (Nat.pow 2 ni)) (permMaskGo m (Nat.add idx 1) rest)

def permMask (m : Nat) (ep : List Nat) : Nat :=
  permMaskGo m 0 ep

/-- Check whether every edge in `es` is present in `m`. -/
def hasAllEdges (m : Nat) : List Nat → Bool
  | [] => true
  | e :: rest => if Nat.beq (bit m e) 1 then hasAllEdges m rest else false

/-- Scatter consecutive bits of a source mask into the listed destination bit positions. -/
def scatterBitsGo (src : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | idx, dst :: rest =>
    Nat.add (Nat.mul (bit src idx) (Nat.pow 2 dst)) (scatterBitsGo src (Nat.add idx 1) rest)


def q3Edges : List (Nat × Nat) := [(0, 1), (2, 3), (4, 5), (6, 7), (0, 2), (1, 3), (4, 6), (5, 7), (0, 4), (1, 5), (2, 6), (3, 7)]

def q2InQ3 : List Nat := [0, 1, 4, 5]

def extInQ3 : List Nat := [2, 3, 6, 7, 8, 9, 10, 11]

def q3FaceExtEdges : List (List Nat × List Nat) := [([4, 6, 8, 10], [5, 7, 9, 11, 0, 1, 2, 3]), ([5, 7, 9, 11], [4, 6, 8, 10, 0, 1, 2, 3]), ([0, 2, 8, 9], [1, 3, 10, 11, 4, 5, 6, 7]), ([1, 3, 10, 11], [0, 2, 8, 9, 4, 5, 6, 7]), ([0, 1, 4, 5], [2, 3, 6, 7, 8, 9, 10, 11]), ([2, 3, 6, 7], [0, 1, 4, 5, 8, 9, 10, 11])]

def q3Q1Pairs : List (Nat × List Nat × List Nat) := [(0, [4, 5, 1], [8, 9, 2]), (1, [4, 5, 0], [10, 11, 3]), (2, [6, 7, 3], [8, 9, 0]), (3, [6, 7, 2], [10, 11, 1]), (4, [0, 1, 5], [8, 10, 6]), (5, [0, 1, 4], [9, 11, 7]), (6, [2, 3, 7], [8, 10, 4]), (7, [2, 3, 6], [9, 11, 5]), (8, [0, 2, 9], [4, 6, 10]), (9, [0, 2, 8], [5, 7, 11]), (10, [1, 3, 11], [4, 6, 8]), (11, [1, 3, 10], [5, 7, 9])]

def q4FacetEdges : List (List Nat) := [[8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30], [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31], [0, 2, 4, 6, 16, 17, 20, 21, 24, 25, 28, 29], [1, 3, 5, 7, 18, 19, 22, 23, 26, 27, 30, 31], [0, 1, 4, 5, 8, 9, 12, 13, 24, 25, 26, 27], [2, 3, 6, 7, 10, 11, 14, 15, 28, 29, 30, 31], [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19], [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23]]

def pairings24 : List (Nat × Nat × Nat × Nat) := [(0, 0, 2, 0), (0, 1, 3, 0), (1, 0, 2, 1), (1, 1, 3, 1), (0, 2, 4, 0), (0, 3, 5, 0), (1, 2, 4, 1), (1, 3, 5, 1), (0, 4, 6, 0), (0, 5, 7, 0), (1, 4, 6, 1), (1, 5, 7, 1), (2, 2, 4, 2), (2, 3, 5, 2), (3, 2, 4, 3), (3, 3, 5, 3), (2, 4, 6, 2), (2, 5, 7, 2), (3, 4, 6, 3), (3, 5, 7, 3), (4, 4, 6, 4), (4, 5, 7, 4), (5, 4, 6, 5), (5, 5, 7, 5)]

def loToSide : List (List (Nat × Nat)) := [[(4, 0), (6, 1), (8, 4), (10, 5)], [(5, 0), (7, 1), (9, 4), (11, 5)], [(0, 0), (2, 1), (8, 4), (9, 5)], [(1, 0), (3, 1), (10, 4), (11, 5)], [(0, 0), (1, 1), (4, 4), (5, 5)], [(2, 0), (3, 1), (6, 4), (7, 5)]]

def hiToSide : List (List (Nat × Nat)) := [[(4, 2), (6, 3), (8, 6), (10, 7)], [(5, 2), (7, 3), (9, 6), (11, 7)], [(0, 2), (2, 3), (8, 6), (9, 7)], [(1, 2), (3, 3), (10, 6), (11, 7)], [(0, 2), (1, 3), (4, 6), (5, 7)], [(2, 2), (3, 3), (6, 6), (7, 7)]]

def pilToSide : List (List (Nat × Nat)) := [[(0, 8), (2, 9), (4, 10), (6, 11)], [(1, 8), (3, 9), (5, 10), (7, 11)], [(0, 8), (1, 9), (4, 10), (5, 11)], [(2, 8), (3, 9), (6, 10), (7, 11)], [(0, 8), (1, 9), (2, 10), (3, 11)], [(4, 8), (5, 9), (6, 10), (7, 11)]]


def q2TypeOfList : List Nat := [0, 1, 1, 2, 1, 3, 3, 4, 1, 3, 3, 4, 2, 4, 4, 5]

def q2IsoOfList : List Nat := [0, 0, 4, 0, 1, 0, 3, 0, 5, 2, 6, 2, 1, 1, 3, 0]

def q2AutEdgePerms : List (List Nat) := [[0, 1, 2, 3], [2, 3, 0, 1], [0, 1, 3, 2], [3, 2, 0, 1], [1, 0, 2, 3], [2, 3, 1, 0], [1, 0, 3, 2], [3, 2, 1, 0]]

def q2ExtPerms : List (List Nat) := [[0, 1, 2, 3, 4, 5, 6, 7], [2, 3, 0, 1, 4, 6, 5, 7], [0, 1, 3, 2, 5, 4, 7, 6], [3, 2, 0, 1, 5, 7, 4, 6], [1, 0, 2, 3, 6, 7, 4, 5], [2, 3, 1, 0, 6, 4, 7, 5], [1, 0, 3, 2, 7, 6, 5, 4], [3, 2, 1, 0, 7, 5, 6, 4]]

def q2IsoOf (m2 : Nat) : Nat := q2IsoOfList.getD m2 0

def extPerm (g em : Nat) : Nat := permMask em (q2ExtPerms.getD g [])

def q2Perm (g m2 : Nat) : Nat := permMask m2 (q2AutEdgePerms.getD g [])


/-- Side-facet contribution from a `Q₃` mask `m` (or 8-bit pillar mask) along a list of `(src, dst)` pairs. -/
def sideContrib (m : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (src, dst) :: rest =>
    Nat.add (Nat.mul (bit m src) (Nat.pow 2 dst)) (sideContrib m rest)


/-- Signed integer dot product of two equal-length integer lists. -/
def listDotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + listDotInt xs ys


def q2FacesQ3 : List (List Nat) := [[4, 6, 8, 10], [5, 7, 9, 11], [0, 2, 8, 9], [1, 3, 10, 11], [0, 1, 4, 5], [2, 3, 6, 7]]

def q3GenEdgePerms : List (List Nat) := [[4, 5, 6, 7, 0, 1, 2, 3, 8, 10, 9, 11], [0, 2, 1, 3, 8, 9, 10, 11, 4, 5, 6, 7], [0, 1, 2, 3, 5, 4, 7, 6, 9, 8, 11, 10]]

end TruthMines.Core.Verification.HypercubeMask
