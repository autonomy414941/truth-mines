module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Lattice
public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.TraceForms

/-!
# A ternary subspace of the four-space, over both polarizations

The four axes use the pair 1,(1+√5)/2. The ternary axes use 1,√5.
The integral inclusion respects multiplication by √5 and realizes
both trace forms. The last computation is over every characteristic
zero field, so that it also identifies both local Clifford algebras.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


def squareRoot : Rect 8 8 := Entries.read 8 8
  [[-1, 2, 0, 0, 0, 0, 0, 0],
   [2, 1, 0, 0, 0, 0, 0, 0],
   [0, 0, -1, 2, 0, 0, 0, 0],
   [0, 0, 2, 1, 0, 0, 0, 0],
   [0, 0, 0, 0, -1, 2, 0, 0],
   [0, 0, 0, 0, 2, 1, 0, 0],
   [0, 0, 0, 0, 0, 0, -1, 2],
   [0, 0, 0, 0, 0, 0, 2, 1]]

def sections : Rect 8 6 := Entries.read 8 6
  [[0, 2, 2, -4, 0, 4],
   [1, 1, -1, 3, 2, 2],
   [-1, 1, 0, 2, -1, 7],
   [0, -2, 1, 1, 3, 1],
   [-1, 3, 1, -1, 1, -5],
   [1, -1, 0, 2, -2, 0],
   [1, -5, 1, -5, -2, 0],
   [-2, 0, -2, 0, -1, -5]]

def resonant : Rect 6 6 := Entries.read 6 6
  [[-18, 26, -12, 0, -1, -59],
   [26, -90, 0, -60, -59, -5],
   [-12, 0, -14, 38, -2, -74],
   [0, -60, 38, -70, -74, -10],
   [-1, -59, -2, -74, -50, -2],
   [-59, -5, -74, -10, -2, -250]]

def cleared : Rect 6 6 := Entries.read 6 6
  [[-46, 14, -48, -60, -63, -241],
   [14, -230, -60, -240, -241, -315],
   [-48, -60, -18, 82, -82, -306],
   [-60, -240, 82, -90, -306, -410],
   [-63, -241, -82, -306, -202, -258],
   [-241, -315, -306, -410, -258, -1010]]

private def change : Rect 6 6 := Entries.read 6 6
  [[-2394000, -560700, -2767940, -11321436, 445740, 430772],
   [-598500, 441000, -46340, -5727036, 9654090, 86522],
   [2394000, 1836450, 3767330, 5659122, 21260145, -1195919],
   [119700, 34650, 182350, 448350, -2096175, 70025],
   [-359100, -661500, -1115520, 1185912, 1029420, -5124],
   [0, -567000, -495600, 2840040, -5890950, 284370]]

theorem linearity : squareRoot * sections = sections * root := by
  apply Entries.ext
  rw [product_eval,product_eval]
  decide +kernel

theorem restrict : sectionsᵀ * eight * sections = resonant := by
  apply Entries.ext
  rw [product_eval,product_eval]
  decide +kernel

theorem restrict_scaled : sectionsᵀ * scaled * sections = cleared := by
  apply Entries.ext
  rw [product_eval,product_eval]
  decide +kernel

private theorem congruence :
    changeᵀ * resonant * change = (1436400 : ℤ)^2 • normal 66 (-3135) := by
  apply Entries.ext
  rw [Entries.product_eval,Entries.product_eval]
  decide +kernel

theorem diagonalize (K : Type) [Field K] [CharZero K] :
    Nonempty ((form K (normal 66 (-3135))).IsometryEquiv (form K resonant)) := by
  apply isometry K (by norm_num : (1436400 : ℤ) ≠ 0) congruence
  rw [normal,scalar_diagonal,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

end Bend

end

end TruthMines.ElevenTwist
