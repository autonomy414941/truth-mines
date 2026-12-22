/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.IdentitySum
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.IdentityReduction

/-!
# The minuscule spherical Satake eigenvalues of GL(n)

At an actual finite place of a number field, with the integer subgroup
of volume one, the double coset of `diag(π,…,π,1,…,1)` with `r`
uniformizers has eigenvalue `q^(r(n-r)/2) e_r(α)` in normalized
unramified principal series. Here `e_r` is the signed coefficient of
the native inverse Euler polynomial. No coset decomposition,
spherical vector, or residue-field cardinality is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open TruthMines.Core.NumberTheory.Arith
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The full minuscule eigenvalue formula for the native spherical operator,
for every finite place, minuscule rank, vector on the spherical line and
evaluation point. The Satake coefficients are those of the shared inverse
Euler polynomial, including repeated inducing values. -/
theorem minusculeSphericalEigenvalue (v : FinPlace K) (α : Fin n → ℂˣ) :
    MinusculeSphericalEigenvalue v α :=
  minusculeSphericalEigenvalue_of_identity v α (minusculeSphericalEigenvalue_identity v α)

/-- The minuscule spherical operator itself acts by the Satake eigenvalue on
the true hyperspecial fixed space of normalized unramified principal series. -/
theorem sphericalHeckeOperator_minuscule_apply (v : FinPlace K) (α : Fin n → ℂˣ)
    (I : Finset (Fin n)) (w : UnramifiedSphericalSpace v α) :
    sphericalHeckeOperator (V := UnramifiedPrincipalSeriesSpace v α) v (minusculeDiagonal v I)
      (unramifiedPrincipalSeries v α) w =
    ((residueCardSqrt v : ℂ)^(I.card*(n-I.card)) * minusculeEulerCoefficient α I.card) • w :=
  sphericalHeckeOperator_apply_of_normalized_value v (minusculeDiagonal v I) α _
    (minusculeSphericalEigenvalue_identity v α I) w

end

end TruthMines.Core.NumberTheory.Automorphic
