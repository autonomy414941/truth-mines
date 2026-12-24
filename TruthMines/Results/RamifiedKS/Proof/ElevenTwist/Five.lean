module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Forms

/-!
# Five order-two points and their common two-sheeted cover

The periods of the distinguished four-space have two independent
parameters. The positive polarization need not extend to a fixed
hyperbolic plane, so we work on all twenty-two integral coordinates.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Tangent

def lattice : Sq 22 := Matrix.of fun i j =>
  if i.val < 2 ∨ j.val < 2 then
    if i.val < 2 ∧ j.val < 2 ∧ i.val ≠ j.val then 1 else 0
  else k3 ⟨i.val-2,by omega⟩ ⟨j.val-2,by omega⟩

theorem symmetric : latticeᵀ = lattice := by
  apply Entries.ext
  decide +kernel

def firstGram : Rect 8 8 := Entries.read 8 8
  [[-6, -4, -3, -2, -17, -26, -5, -7],
   [-4, -10, -2, -5, -26, -43, -7, -12],
   [-3, -2, -2, 0, -8, -9, -3, -2],
   [-2, -5, 0, -2, -9, -17, -2, -5],
   [-17, -26, -8, -9, -16, -18, -8, -9],
   [-26, -43, -9, -17, -18, -34, -9, -17],
   [-5, -7, -3, -2, -8, -9, -6, -4],
   [-7, -12, -2, -5, -9, -17, -4, -10]]

def secondGram : Rect 8 8 := Entries.read 8 8
  [[-26, -32, -13, -16, -103, -164, -29, -45],
   [-32, -58, -16, -29, -164, -267, -45, -74],
   [-13, -16, -6, -4, -42, -61, -13, -16],
   [-16, -29, -4, -10, -61, -103, -16, -29],
   [-103, -164, -42, -61, -84, -122, -42, -61],
   [-164, -267, -61, -103, -122, -206, -61, -103],
   [-29, -45, -13, -16, -42, -61, -26, -32],
   [-45, -74, -16, -29, -61, -103, -32, -58]]

def turn1 : Rect 8 8 := Entries.read 8 8
  [[-1, 0, -1, 0, -3, -4, -1, -1],
   [0, -1, 0, -1, -4, -7, -1, -2],
   [0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 1]]

def turn2 : Rect 8 8 := Entries.read 8 8
  [[1, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0],
   [-3, -2, -1, 0, -8, -9, -3, -2],
   [-2, -5, 0, -1, -9, -17, -2, -5],
   [0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 1]]

def turn3 : Rect 8 8 := Entries.read 8 8
  [[1, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0],
   [-1, -1, -1, 0, -1, 0, -1, 0],
   [-1, -2, 0, -1, 0, -1, 0, -1],
   [0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 1]]

def turn4 : Rect 8 8 := Entries.read 8 8
  [[-1, -4, -1, -2, -3, -4, -1, -2],
   [-4, -5, -2, -3, -4, -7, -2, -3],
   [4, 10, 3, 5, 8, 9, 2, 5],
   [10, 14, 5, 8, 9, 17, 5, 7],
   [0, -2, 0, -1, -1, -1, 0, -1],
   [-2, -2, -1, -1, -1, -2, -1, -1],
   [0, 0, 0, 0, 0, 0, 1, 0],
   [0, 0, 0, 0, 0, 0, 0, 1]]

def turn5 : Rect 8 8 := Entries.read 8 8
  [[1, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, 1, 0, 0, 0, 0, 0],
   [0, 0, 0, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 1, 0, 0],
   [-1, -1, -1, 0, -2, -1, -1, 0],
   [-1, -2, 0, -1, -1, -3, 0, -1]]

structure Action (B : Rect 22 8) (P : Rect 22 1) (r : Sq 8) (R : Sq 22) : Prop where
  order : R * R = 1
  form : Rᵀ * lattice * R = lattice
  action : R * B = B * r
  fixed : R * P = P

structure Good (B : Rect 22 8) (P : Rect 22 1) (r : Sq 8) (R : Sq 22) : Prop extends
    Action B P r R where
  weyl : Weyl lattice R
  roots : ∃ (k : ℕ) (V : Rect 22 k), OrthogonalRoots lattice R V

theorem good_of_roots {B : Rect 22 8} {P : Rect 22 1} {r : Sq 8} {R : Sq 22}
    {k : ℕ} {V : Rect 22 k} (h : OrthogonalRoots lattice R V) (a : R * B = B * r)
    (g : R * P = P) : Good B P r R :=
  ⟨⟨h.involution,h.isometry symmetric,a,g⟩,h.weyl,k,V,h⟩

structure Marked (G : Sq 8) (B : Rect 22 8) (P : Rect 22 1)
    (S T X Y Z : Sq 22) : Prop where
  injective : Function.Injective B.mulVec
  embedding : Bᵀ * lattice * B = G
  positive : 0 < (Pᵀ * lattice * P) 0 0
  perpendicular : Bᵀ * lattice * P = 0
  first : Good B P turn1 S
  second : Good B P turn2 T
  third : Action B P turn3 X
  fourth : Good B P turn4 Y
  extra : Good B P turn5 Z
  vertex : (S * T * X * Y) ^ 2 = 1

def Realized (G : Sq 8) : Prop := ∃ B P S T X Y Z, Marked G B P S T X Y Z

end Tangent

end Bend

end

end TruthMines.ElevenTwist
