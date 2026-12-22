/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Operator
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Specification

/-!
# Reduction of the spherical eigenvalue calculation to the identity

The true Hecke sum is an endomorphism of the actual fixed space. The
existing Casselman evaluation isomorphism then makes the single
normalized value at the identity sufficient.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

private theorem scalarOnLine {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (E : V ≃ₗ[ℂ] ℂ) (T : V →ₗ[ℂ] V) (f : V) (z : ℂ)
    (hf : E f = 1) (hz : E (T f) = z) (w : V) : T w = z • w := by
  have hscale (c : ℂ) : E (c • f) = c := by rw [map_smul,hf,smul_eq_mul,mul_one]
  have hTf : T f = z • f := E.injective (hz.trans (hscale z).symm)
  have hw : w = E w • f := E.injective (hscale (E w)).symm
  calc
    _ = T (E w • f) := congrArg T hw
    _ = E w • T f := T.map_smul _ _
    _ = E w • (z • f) := congrArg (E w • ·) hTf
    _ = z • (E w • f) := smul_comm (E w) z f
    _ = _ := congrArg (z • ·) hw.symm

private theorem sphericalEvaluationEquiv_valueAt (v : Arith.FinPlace K) (α : Fin n → ℂˣ)
    (f : UnramifiedSphericalSpace v α) :
    sphericalEvaluationEquiv v α f = f.valueAt v α 1 := rfl

/-- The normalized value at identity determines the actual Hecke operator
on any vector of the normalized unramified spherical line. -/
theorem sphericalHeckeOperator_apply_of_normalized_value (v : Arith.FinPlace K)
    (a : FinitePlaceGL n v) (α : Fin n → ℂˣ) (z : ℂ)
    (h : sphericalDoubleCosetValue v a α (normalizedSphericalVector v α) 1 = z)
    (w : UnramifiedSphericalSpace v α) :
    sphericalHeckeOperator (V := UnramifiedPrincipalSeriesSpace v α) v a
      (unramifiedPrincipalSeries v α) w = z • w := by
  let T := sphericalHeckeOperator (n := n) (V := UnramifiedPrincipalSeriesSpace v α) v a
      (unramifiedPrincipalSeries v α)
  let f := normalizedSphericalVector v α
  have h₁ : sphericalEvaluationEquiv v α f = 1 :=
    (sphericalEvaluationEquiv v α).apply_symm_apply 1
  have hT : sphericalEvaluationEquiv v α (T f) = z := calc
    _ = UnramifiedSphericalSpace.valueAt v α (T f) 1 := sphericalEvaluationEquiv_valueAt v α (T f)
    _ = sphericalDoubleCosetValue v a α f 1 := sphericalHeckeOperator_valueAt v a α f 1
    _ = z := h
  let S := sphericalInvariants (n := n) (V := UnramifiedPrincipalSeriesSpace v α) v
    (unramifiedPrincipalSeries v α)
  exact scalarOnLine (V := ↥S) (sphericalEvaluationEquiv v α) T f z h₁ hT w

/-- A calculation on the normalized identity value proves the equality on
the entire spherical line and at every group element. -/
theorem minusculeSphericalEigenvalue_of_identity (v : Arith.FinPlace K) (α : Fin n → ℂˣ)
    (h : ∀ I : Finset (Fin n),
      sphericalDoubleCosetValue v (minusculeDiagonal v I) α (normalizedSphericalVector v α) 1 =
        (residueCardSqrt v : ℂ) ^ (I.card*(n-I.card)) * minusculeEulerCoefficient α I.card) :
    MinusculeSphericalEigenvalue v α := by
  intro I w g
  let a := minusculeDiagonal v I
  let z : ℂ := (residueCardSqrt v : ℂ) ^ (I.card*(n-I.card)) * minusculeEulerCoefficient α I.card
  let T := sphericalHeckeOperator (n := n) (V := UnramifiedPrincipalSeriesSpace v α) v a
      (unramifiedPrincipalSeries v α)
  change sphericalDoubleCosetValue v a α w g = z * w.valueAt v α g
  have hTw : T w = z • w :=
    sphericalHeckeOperator_apply_of_normalized_value v a α z (h I) w
  have h₀ : UnramifiedSphericalSpace.valueAt v α (T w) g = sphericalDoubleCosetValue v a α w g :=
    sphericalHeckeOperator_valueAt v a α w g
  have h₁ : (z • w).valueAt v α g = z * w.valueAt v α g := rfl
  rw [← h₀,hTw,h₁]

end

end TruthMines.Core.NumberTheory.Automorphic
