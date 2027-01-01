module

public import TruthMines.Core.LinearAlgebra.PauliOperators
public import TruthMines.Results.Depolarizing.Kernels
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# Pauli words

We use the Hermitian Pauli basis in the order I, X, Y, Z. The resolution
of the identity on the space of matrices is proved entrywise so that no
restriction on an output observable is needed.
-/
noncomputable section

namespace TruthMines.Results.Depolarizing

open Set MeasureTheory
open scoped ComplexConjugate BigOperators
open Matrix
open scoped ComplexOrder Matrix

theorem letter_star (a : Letter) (i j : Bit) : star (letter a j i) = letter a i j :=
  congrFun (congrFun (Core.LinearAlgebra.pauliMatrix_conjTranspose a) i) j

theorem letter_sq (a : Letter) (i j : Bit) :
    (∑ k, letter a i k * letter a k j) = if i = j then 1 else 0 := by
  change (Core.LinearAlgebra.pauliMatrix a * Core.LinearAlgebra.pauliMatrix a) i j = _
  rw [Core.LinearAlgebra.pauliMatrix_sq, Matrix.one_apply]

set_option maxHeartbeats 800000 in
theorem letter_swap (a b : Letter) (i j : Bit) :
    (∑ k, letter b i k * letter a k j) =
    (localSign a b : ℂ) * ∑ k, letter a i k * letter b k j := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, letter, Core.LinearAlgebra.pauliMatrix, localSign, Complex.I_mul_I]

theorem local_basis (i j k l : Bit) :
    (∑ a, star (letter a k l) / 2 * letter a i j) =
      (if k = i then 1 else 0 : ℂ) * (if l = j then 1 else 0) := by
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  change (∑ a : Fin 4, star (Core.LinearAlgebra.pauliMatrix a k l) * Core.LinearAlgebra.pauliMatrix a i j) / 2 = _
  rw [Core.LinearAlgebra.pauliMatrix_complete_entry]
  by_cases hk : k = i <;> by_cases hl : l = j <;> norm_num [hk, hl]

variable {ι : Type*} [Fintype ι]

@[simp] theorem pauli_star (P : Word ι) : (pauli P)ᴴ = pauli P := by
  ext i j
  simp [pauli, star_prod, letter_star]

variable [DecidableEq ι]

theorem pauli_mul (P Q : Word ι) (i j : Bits ι) :
    (pauli P * pauli Q) i j =
      ∏ a, ∑ k, letter (P a) (i a) k * letter (Q a) k (j a) := by
  rw [Fintype.prod_sum (κ := fun _ => Bit)]
  simp [Matrix.mul_apply, pauli, Finset.prod_mul_distrib]

@[simp] theorem pauli_sq (P : Word ι) : pauli P * pauli P = 1 := by
  ext i j
  simp only [pauli_mul, letter_sq, Fintype.prod_boole, Matrix.one_apply, funext_iff]

theorem pauli_swap (P Q : Word ι) :
    pauli Q * pauli P = (sign P Q : ℂ) • (pauli P * pauli Q) := by
  ext i j
  rw [pauli_mul, Matrix.smul_apply, smul_eq_mul, pauli_mul]
  simp only [sign, Complex.ofReal_prod, ← Finset.prod_mul_distrib, letter_swap (P _) (Q _)]

def dual (P : Word ι) (k l : Bits ι) := ∏ a, star (letter (P a) (k a) (l a)) / 2

theorem basis_resolution (i j k l : Bits ι) :
    (∑ P : Word ι, dual P k l * pauli P i j) =
    (if k = i then 1 else 0 : ℂ) * (if l = j then 1 else 0) := by
  simp only [dual, pauli, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Letter)
    (fun a P => star (letter P (k a) (l a)) / 2 * letter P (i a) (j a))]
  simp only [local_basis, Finset.prod_mul_distrib, Fintype.prod_boole, funext_iff]

theorem pauli_span (Z : Block ι) : ∃ c : Word ι → ℂ, Z = ∑ P, c P • pauli P := by
  use fun P => ∑ k, ∑ l, Z k l * dual P k l
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  conv_rhs =>
    rw [Finset.sum_comm]
    enter [2,k]
    rw [Finset.sum_comm]
  simp [← Finset.mul_sum, basis_resolution]

end TruthMines.Results.Depolarizing
