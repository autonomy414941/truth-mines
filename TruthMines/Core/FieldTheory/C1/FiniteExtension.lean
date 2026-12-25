/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.Basic
public import TruthMines.Core.FieldTheory.C1.CiFiniteExtension
public import TruthMines.Core.Algebra.Polynomial.HomogeneousDeterminant
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Finite extensions of C1 fields

Gille--Szamuely, *Central Simple Algebras and Galois Cohomology*,
Lemma 6.2.4. This classical C1 result is now the i=1 specialization
of the general Lang--Nagata algebraic-extension theorem, using the
actual basis-coordinate forms and the homogeneous-system theorem.
-/

@[expose] public noncomputable section
open MvPolynomial
open TruthMines.Core.Algebra.Polynomial

namespace TruthMines.Core.FieldTheory.C1

universe u v w z
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
/-- C1 is preserved under every finite field extension, including
inseparable extensions. -/
theorem IsC1Field.finiteExtension (h : IsC1Field K) [FiniteDimensional K L] : IsC1Field L :=
  isCiField_one.mp ((isCiField_one.mpr h).finiteExtension)

end TruthMines.Core.FieldTheory.C1
