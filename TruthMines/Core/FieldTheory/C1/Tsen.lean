/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.RationalFunction
public import TruthMines.Core.FieldTheory.C1.LangNagata
public import TruthMines.Core.FieldTheory.C1.FiniteExtension
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Tsen's theorem

Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*,
first edition, Theorem 6.2.8 and Lemma 6.2.4. Every function field
in one variable over an algebraically closed field is C1. Both
the actual Mathlib function-field predicate and the intrinsic
finitely generated transcendence-degree-one formulation are included.
-/

@[expose] public noncomputable section
open MvPolynomial

namespace TruthMines.Core.FieldTheory.C1

universe u v
variable {K : Type u} [Field K] {F : Type v} [Field F]

/-- The C1 property is invariant under an actual field isomorphism. -/
theorem IsC1Field.of_ringEquiv (h : IsC1Field K) (e : K ≃+* F) : IsC1Field F :=
  isCiField_one.mp ((isCiField_one.mpr h).of_ringEquiv e)

/-- Tsen's theorem for the native Mathlib function field: every
finite extension of k(t) over algebraically closed k is C1,
with no separability assumption on the function field. -/
theorem isC1Field_functionField [IsAlgClosed K] [Algebra (RatFunc K) F]
    [FunctionField K F] : IsC1Field F :=
  (isC1Field_ratFunc (K:=K)).finiteExtension

/-- Tsen's theorem in the intrinsic form: a field of finite type
as a field extension and of transcendence degree one over an
algebraically closed field is C1. The rational parameter is
obtained from an actual transcendence basis. -/
theorem isC1Field_of_trdeg_one (K F : Type u) [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] [Algebra.EssFiniteType K F] (htr : Algebra.trdeg K F = 1) :
    IsC1Field F :=
  isCiField_one.mp (isCiField_of_isAlgClosed_trdeg (K := K) (F := F) htr)

end TruthMines.Core.FieldTheory.C1
