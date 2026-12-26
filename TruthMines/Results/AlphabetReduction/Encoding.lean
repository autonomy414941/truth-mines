module

public import TruthMines.Results.AlphabetReduction.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The data isometry and its shared reference. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.AlphabetReduction

open Finset Matrix TruthMines.Core TruthMines.Core.InformationTheory
open TruthMines.Core.InformationTheory.Quantum
open scoped Classical MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {A B Q E R D T : Type}
  [Fintype A] [Fintype B] [Fintype Q] [Fintype E] [Fintype R] [Fintype D] [Fintype T]

namespace Code

/-- Keep the other side of the shared state untouched. -/
def pre (C : Code D A R) (x : D) : Matrix A R ℂ :=
  C.V.submatrix id (fun r => (x,r)) * diagonal (fun r => (C.s r : ℂ))

theorem pre_apply (C : Code D A R) (x : D) (a : A) (r : R) :
    C.pre x a r = C.V a (x,r) * C.s r := by
  rw [pre, mul_diagonal]
  rfl

def ref (C : Code D A R) : Matrix R R ℂ := diagonal (fun r => ((C.s r : ℂ)^2))

theorem pre_iso (C : Code D A R) (x : D) :
    (C.pre x)ᴴ * C.pre x = C.ref := by
  ext i j
  have h := congrArg (fun M : Matrix (D × R) (D × R) ℂ => M (x,i) (x,j)) C.iso
  simp only [mul_apply, conjTranspose_apply, one_apply, Prod.mk.injEq, true_and] at h
  simp only [mul_apply, conjTranspose_apply, pre_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  calc
    _ = ((∑ a, star (C.V a (x,i)) * C.V a (x,j)) * C.s i) * C.s j := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply sum_congr rfl
      intro a _
      rw [Complex.star_def]
      ring
    _ = _ := by
      rw [h, ref, diagonal_apply]
      by_cases he : i = j <;> simp [he, pow_two]

theorem ref_trace (C : Code D A R) : C.ref.trace = 1 := by
  rw [ref, trace_diagonal]
  exact_mod_cast C.unit

theorem unit_basis (C : Code D A R) {W : Matrix B R ℂ} (hw : Wᴴ * W = 1) (x : D) :
    UnitState (C.basis W x) := by
  have hw' : Wᵀ * (Wᵀ)ᴴ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one,
      Matrix.transpose_conjTranspose, Matrix.conjTranspose_transpose] using congrArg Matrix.transpose hw
  change ((C.pre x * Wᵀ)ᴴ * (C.pre x * Wᵀ)).trace = _
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (C.pre x)ᴴ,
    trace_mul_comm, Matrix.mul_assoc, hw', Matrix.mul_one, pre_iso, ref_trace]

/-- Apply the fixed data readout of one term. -/
def read (C : Code D A R) (U : Matrix (Q × E) A ℂ) (h : Uᴴ * U = 1) :
    Code D (Q × E) R where
  V := U * C.V
  iso := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h, Matrix.one_mul, C.iso]
  s := C.s
  pos := C.pos
  unit := C.unit

theorem read_pre (C : Code D A R) (U : Matrix (Q × E) A ℂ) (h : Uᴴ * U = 1) (x : D) :
    (C.read U h).pre x = U * C.pre x := by
  ext a r
  simp only [mul_apply, pre_apply, read, Finset.sum_mul, mul_assoc]

variable (C : Code D (Q × E) R)

def col (x : D) : Matrix (Q × R) E ℂ := unfoldState (C.pre x)

def cross (x y : D) : Matrix (Q × R) (Q × R) ℂ :=
  C.col x * (C.col y)ᴴ

theorem marginal (x : D) : partialTraceLeft (C.cross x x) = C.ref := by
  ext i j
  have ht := congrArg (fun M : Matrix R R ℂ => M j i) (C.pre_iso x)
  rw [← show C.ref j i = C.ref i j by
    by_cases h : i = j <;> simp [ref, h, eq_comm]]
  rw [← ht]
  simp only [partialTraceLeft_apply, cross, col, unfoldState, mul_apply,
    conjTranspose_apply, of_apply, Fintype.sum_prod_type, mul_comm]

def out (x : D) : DensityMatrix (Q × R) where
  mat := C.cross x x
  posSemidef := posSemidef_self_mul_conjTranspose _
  trace_one := by rw [← trace_partialTraceLeft, marginal, ref_trace]

end Code

end TruthMines.Results.AlphabetReduction
