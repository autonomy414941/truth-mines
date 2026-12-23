module

public import TruthMines.SevenMonodromy.Reflections

/-!
# The three integral forms and a common monodromy representation

The polarization is kept in a separate hyperbolic plane. The moving summand
of the K3 lattice is therefore two hyperbolic planes and two negative E₈
lattices. Root numbers 0 to 6 are consecutive along the long chain in each
copy of E₈. Root 7 meets root 2.

The six-dimensional lattice uses three pairs of coefficients in the basis
1, u of the integers of ℚ(√21), where u = (5 + √21)/2. The forms are the
traces of the same ternary form scaled by 1, 1+u, and u(1+u).
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


/-- Negative of the Cartan matrix of type E₈, with the trivalent vertex at 2. -/
def negativeE8 (i j : ℕ) : ℤ :=
  if i = j then -2
  else if (i = 7 ∧ j = 2) ∨ (i = 2 ∧ j = 7) ∨
      (i < 7 ∧ j < 7 ∧ (i+1 = j ∨ j+1 = i)) then 1 else 0

/-- The lattice perpendicular to a fixed copy of U in the integral K3 lattice. -/
def k3 : Sq 20 := Matrix.of fun i j =>
  if i.val < 4 ∨ j.val < 4 then
    if (i.val < 2 ∧ j.val < 2 ∧ i.val ≠ j.val) ∨
        (2 ≤ i.val ∧ i.val < 4 ∧ 2 ≤ j.val ∧ j.val < 4 ∧ i.val ≠ j.val)
      then 1 else 0
  else if i.val < 12 ∧ j.val < 12 then negativeE8 (i.val - 4) (j.val - 4)
  else if 12 ≤ i.val ∧ 12 ≤ j.val then negativeE8 (i.val - 12) (j.val - 12)
  else 0

theorem k3_symm : k3ᵀ = k3 := by
  apply Entries.ext
  decide +kernel

def unit : Rect 6 6 := Entries.read 6 6
  [[0, -1, 0, 0, 0, 0],
   [1, 5, 0, 0, 0, 0],
   [0, 0, 0, -1, 0, 0],
   [0, 0, 1, 5, 0, 0],
   [0, 0, 0, 0, 0, -1],
   [0, 0, 0, 0, 1, 5]]


def untwisted : Rect 6 6 := Entries.read 6 6
  [[-14, -56, 0, 0, -7, -28],
   [-56, -266, 0, 0, -28, -133],
   [0, 0, 6, 36, 2, 5],
   [0, 0, 36, 174, 5, 23],
   [-7, -28, 2, 5, -4, -10],
   [-28, -133, 5, 23, -10, -46]]

def atSeven : Rect 6 6 := Entries.read 6 6
  [[-70, -322, 0, 0, -35, -161],
   [-322, -1540, 0, 0, -161, -770],
   [0, 0, 42, 210, 7, 28],
   [0, 0, 210, 1008, 28, 133],
   [-35, -161, 7, 28, -14, -56],
   [-161, -770, 28, 133, -56, -266]]

def otherSeven : Rect 6 6 := Entries.read 6 6
  [[-322, -1540, 0, 0, -161, -770],
   [-1540, -7378, 0, 0, -770, -3689],
   [0, 0, 210, 1008, 28, 133],
   [0, 0, 1008, 4830, 133, 637],
   [-161, -770, 28, 133, -56, -266],
   [-770, -3689, 133, 637, -266, -1274]]


def local0 : Rect 6 6 := Entries.read 6 6
  [[-1, 0, 0, 0, 0, 0],
   [0, -1, 0, 0, 0, 0],
   [0, 0, -1, 0, 0, 0],
   [0, 0, 0, -1, 0, 0],
   [1, -1, -1, 0, 1, 0],
   [1, 6, 0, -1, 0, 1]]

def local1 : Rect 6 6 := Entries.read 6 6
  [[-1, 0, 0, 0, -1, 0],
   [0, -1, 0, 0, 0, -1],
   [0, 0, 1, 0, 0, 0],
   [0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 1]]

def local2 : Rect 6 6 := Entries.read 6 6
  [[3, 10, -2, -8, 1, 4],
   [-10, -47, 8, 38, -4, -19],
   [2, 12, -3, -10, 2, 5],
   [-12, -58, 10, 47, -5, -23],
   [0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 1]]

def local3 : Rect 6 6 := Entries.read 6 6
  [[3, 10, -2, -8, 2, 4],
   [-10, -47, 8, 38, -4, -18],
   [3, 14, -1, -11, 0, 5],
   [-14, -67, 11, 54, -5, -25],
   [1, 4, 0, -3, -1, 1],
   [-4, -19, 3, 15, -1, -6]]

def local4 : Rect 6 6 := Entries.read 6 6
  [[1, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0],
   [1, 3, 0, -2, 1, 1],
   [-3, -14, 2, 10, -1, -4],
   [1, 8, 0, -5, 0, 2],
   [-8, -39, 5, 25, -2, -10]]



end TruthMines.SevenMonodromy
