module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Operators

/-!
# The ternary norm type at the prime over eleven

With u = √5, d = (9+u)/2 and π = 4+u, the initial rational form is
the trace of d·diag(πu,πu,−1) in the three copies of the basis 1,u.
The second rational form uses πd. The operators and all changes
of basis below are on the underlying rational six-space.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification TruthMines.MixedRamification.KS
open scoped TensorProduct
open Matrix
open scoped Matrix


def initial : Rect 6 6 := Entries.read 6 6
  [[65, 205, 0, 0, 0, 0],
   [205, 325, 0, 0, 0, 0],
   [0, 0, 65, 205, 0, 0],
   [0, 0, 205, 325, 0, 0],
   [0, 0, 0, 0, -9, -5],
   [0, 0, 0, 0, -5, -45]]

def target : Rect 6 6 := Entries.read 6 6
  [[465, 1145, 0, 0, 0, 0],
   [1145, 2325, 0, 0, 0, 0],
   [0, 0, 465, 1145, 0, 0],
   [0, 0, 1145, 2325, 0, 0],
   [0, 0, 0, 0, -41, -65],
   [0, 0, 0, 0, -65, -205]]

def root : Rect 6 6 := Entries.read 6 6
  [[0, 5, 0, 0, 0, 0],
   [1, 0, 0, 0, 0, 0],
   [0, 0, 0, 5, 0, 0],
   [0, 0, 1, 0, 0, 0],
   [0, 0, 0, 0, 0, 5],
   [0, 0, 0, 0, 1, 0]]

private def cols : Rect 6 6 := Entries.read 6 6
  [[342, -2736, 861, -63099, 17220, 0],
   [0, 0, -273, 20007, -5460, 0],
   [2736, 342, -1107, -49077, -22140, 0],
   [0, 0, 351, 15561, 7020, 0],
   [0, 0, -2600, 0, 3575, 7410],
   [0, 0, 4680, 0, -6435, 0]]

private theorem congruence :
    colsᵀ * initial * cols = (22230 : ℤ)^2 • normal 418 (-55) := by
  apply Entries.ext
  rw [Entries.product_eval,Entries.product_eval]
  decide +kernel

theorem diagonalize (K : Type) [Field K] [CharZero K] :
    Nonempty ((form K (normal 418 (-55))).IsometryEquiv (form K initial)) := by
  apply isometry K (by norm_num : (22230 : ℤ) ≠ 0) congruence
  rw [normal,scalar_diagonal,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ]

end

end TruthMines.ElevenTwist
