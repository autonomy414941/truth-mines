import TruthMines.FanSubfieldObstruction.GlynnPackedMatrices
import TruthMines.FanSubfieldObstruction.GlynnSplit.Checks

namespace TruthMines.FanSubfieldObstruction.GlynnBoundary

open Matrix GlynnPacked GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem read_basis : ∀ d k, read (packedBasis d) k = basisEntry d k := by
  check_rows

theorem read_mixed (h : Fin 10 → F9) (s : Fin 210) (k : Fin 77) :
    read (packedMixed h s) k = mixed h s k := by
  simp only [packedMixed,read_product,read_basis,mixed,mul_comm]

private theorem read_unit (i j : Fin 77) :
    GlynnPacked.read (packedUnit i) j = (1 : Matrix (Fin 77) (Fin 77) F9) i j := by
  rw [Matrix.one_apply]
  revert i j
  decide +kernel

private theorem packed_factor (a : Fin 10 → F9) (A : Fin 210 → Row 77) (Q : Fin 77 → Row 77)
    (P : Matrix (Fin 77) (Fin 210) F9) (l : Fin 77 → F9)
    (hA : ∀ s, A s = packedMixed a s) (hP : ∀ j, product (P j) A = scale (l j) (Q j)) :
    P * mixed a = diagonal l * (Matrix.of (fun j => read (Q j))) := by
  apply Matrix.ext
  intro j k
  rw [Matrix.diagonal_mul,Matrix.mul_apply]
  calc
    _ = ∑ s, P j s * read (A s) k := Finset.sum_congr rfl fun s _ =>
      congrArg (P j s * ·) ((read_mixed a s k).symm.trans (congrArg (fun v => read v k) (hA s).symm))
    _ = read (product (P j) A) k := (read_product (P j) A k).symm
    _ = read (scale (l j) (Q j)) k := congrArg (fun v => read v k) (hP j)
    _ = _ := read_scale (l j) (Q j) k

/-- Replay all matrix equations of a split certificate by 77 simultaneous
column operations per packed row. Cached matrices are checked against the
actual mixed height residuals. -/
def splitOfPacked (a b : Fin 10 → F9)
    (A B : Fin 210 → Row 77) (Q : Fin 77 → Row 77)
    (P : Matrix (Fin 77) (Fin 210) F9) (undo : Matrix (Fin 77) (Fin 77) F9)
    (l r : Fin 77 → F9)
    (hA : ∀ s, A s = packedMixed a s) (hB : ∀ s, B s = packedMixed b s)
    (hP : ∀ j, product (P j) A = scale (l j) (Q j))
    (hR : ∀ j, product (P j) B = scale (r j) (Q j))
    (hU : ∀ j, product (undo j) Q = packedUnit j)
    (hn : ∀ j, l j ≠ 0 ∨ r j ≠ 0) :
    SplitRowCertificate (mixed a) (mixed b) where
  combine := P
  rows := fun j => read (Q j)
  left := l
  right := r
  left_eq := packed_factor a A Q P l hA hP
  right_eq := packed_factor b B Q P r hB hR
  nonzero := hn
  independent := Matrix.det_ne_zero_of_left_inverse (B := undo) (by
    apply Matrix.ext
    intro j k
    exact (read_product (undo j) Q k).symm.trans
      ((congrArg (fun v => read v k) (hU j)).trans (read_unit j k)))

end TruthMines.FanSubfieldObstruction.GlynnBoundary
