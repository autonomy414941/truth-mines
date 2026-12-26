module

public import TruthMines.Results.AlphabetReduction.Encoding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pull the arbitrary outside preparation through the physical tester. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AlphabetReduction

open Finset Matrix TruthMines.Core TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.Quantum
open scoped Classical MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {A B Q E R D T : Type}
  [Fintype A] [Fintype B] [Fintype Q] [Fintype E] [Fintype R] [Fintype D] [Fintype T]

variable {W : Matrix B R ℂ}

/-- Pull a local measurement back to the unprocessed reference. -/
def pull (M : FinitePOVM Bool (Q × B)) (W : Matrix B R ℂ)
    (h : Wᴴ * W = 1) : FinitePOVM Bool (Q × R) where
  effect y := let U := (1 : Matrix Q Q ℂ) ⊗ₖ W; Uᴴ * M.effect y * U
  positive y := (M.positive y).conjTranspose_mul_mul_same _
  complete := by
    simp only [← Matrix.sum_mul, ← Matrix.mul_sum, M.complete, Matrix.mul_one,
      conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, h,
      one_kronecker_one]

theorem pull_trace (M : FinitePOVM Bool (Q × B)) (h : Wᴴ * W = 1)
    (X : Matrix (Q × R) E ℂ) :
    let U := (1 : Matrix Q Q ℂ) ⊗ₖ W
    (M.effect true * ((U * X) * (U * X)ᴴ)).trace =
      ((pull M W h).effect true * (X * Xᴴ)).trace := by
  dsimp only [pull]
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [trace_mul_comm (A := (1 ⊗ₖ W)ᴴ)]
  simp only [Matrix.mul_assoc]

omit [Fintype B] [Fintype E] in
theorem outside_unfold (Y : Matrix (Q × E) R ℂ) (W : Matrix B R ℂ) :
    unfoldState (Y * Wᵀ) = ((1 : Matrix Q Q ℂ) ⊗ₖ W) * unfoldState Y := by
  ext ⟨q,b⟩ e
  simp [unfoldState, mul_apply, Fintype.sum_prod_type, one_apply, mul_comm]

namespace Tester

variable (H : Tester A B Q E T) (C : Code D A R)

/-- Encoding viewed just before a given tester measurement. -/
def view (i : T) : Code D (Q × E) R := C.read (H.read i) (H.iso i)

theorem basis_view (i : T) (W : Matrix B R ℂ) (x : D) :
    unfoldState (H.read i * C.basis W x) =
      ((1 : Matrix Q Q ℂ) ⊗ₖ W) * (H.view C i).col x := by
  change unfoldState (H.read i * (C.pre x * Wᵀ)) = _
  rw [← Matrix.mul_assoc, outside_unfold, Code.col, view, Code.read_pre]

theorem view_energy (h : Wᴴ * W = 1) (x : D) :
    H.energy (C.basis W x) = H.weight.mean fun i =>
      ((pull (H.test i) W h).outcomeLaw ((H.view C i).out x)).w true := by
  apply Law.congr
  intro i _
  simp only [basis_view, pull_trace _ h, FinitePOVM.outcomeLaw, Code.out, Code.cross]

theorem encode_view (i : T) (W : Matrix B R ℂ) (ξ : D → ℂ) :
    unfoldState (H.read i * C.encode W ξ) =
      ((1 : Matrix Q Q ℂ) ⊗ₖ W) * ∑ x, ξ x • (H.view C i).col x := by
  rw [Code.encode, Matrix.mul_sum, Matrix.mul_sum]
  simp only [Matrix.mul_smul, ← basis_view]
  ext p e
  simp only [unfoldState, of_apply, Matrix.sum_apply, Matrix.smul_apply]

theorem encode_energy (h : Wᴴ * W = 1) (ξ : D → ℂ) :
    H.energy (C.encode W ξ) = H.weight.mean fun i =>
      let Y := ∑ x, ξ x • (H.view C i).col x
      (((pull (H.test i) W h).effect true * (Y * Yᴴ)).trace).re := by
  apply Law.congr
  intro i _
  simp only [encode_view, pull_trace _ h]

end Tester

end TruthMines.Results.AlphabetReduction
