module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Reflections

/-!
# Integral coordinates for the mixed quaternionic Shimura curve

Use three pairs of coefficients in the quadratic integer ring with
u² = 1 + u.  The basis is (3,3u), (1+u,2u), (1,u).  The second Gram
matrix uses the totally positive multiplier 3 + 2u of norm eleven.
The three finite generators are reflections over this ring.  The
remaining generator is inverse to their product.

A fixed hyperbolic plane carries the polarization. The orthogonal
complement consists of two hyperbolic planes and two negative E₈ lattices.
-/

@[expose] public section

namespace TruthMines.MixedRamification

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

def unitTwice : Rect 6 6 := Entries.read 6 6
  [[0, 2, 0, 0, 0, 0],
   [2, 2, 0, 0, 0, 0],
   [0, 0, 2, 4, 0, 0],
   [0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 2],
   [0, 0, 0, 0, 2, 2]]

def source : Rect 6 6 := Entries.read 6 6
  [[-6, 0, -3, -6, -3, -3],
   [0, -6, -6, -6, -3, -6],
   [-3, -6, -2, -2, -1, -2],
   [-6, -6, -2, -4, -2, -2],
   [-3, -3, -1, -2, -2, 0],
   [-3, -6, -2, -2, 0, -2]]

def partner : Rect 6 6 := Entries.read 6 6
  [[-18, -12, -21, -30, -15, -21],
   [-12, -30, -36, -42, -21, -36],
   [-21, -36, -12, -14, -7, -12],
   [-30, -42, -14, -20, -10, -14],
   [-15, -21, -7, -10, -6, -4],
   [-21, -36, -12, -14, -4, -10]]

def local1 : Rect 6 6 := Entries.read 6 6
  [[-1, 0, -1, -2, -1, -1],
   [0, -1, -2, -2, -1, -2],
   [0, 0, 1, 0, 0, 0],
   [0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 1]]

def local2 : Rect 6 6 := Entries.read 6 6
  [[1, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0],
   [0, -6, -1, 0, 0, -2],
   [-3, 0, 0, -1, -1, 0],
   [0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 1]]

def local3 : Rect 6 6 := Entries.read 6 6
  [[1, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0],
   [0, 0, 0, 1, 0, 0],
   [-3, -3, -1, -2, -1, 0],
   [-3, -6, -2, -2, 0, -1]]

end TruthMines.MixedRamification
