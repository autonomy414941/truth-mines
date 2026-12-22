/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Cosets

/-!
# Exact statement of the finite-place minuscule Satake calculation

The target uses the actual spherical vector and the genuine spherical
double-coset sum, with no Hecke eigenvalue or orbit-count hypothesis.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- The unordered inducing characters, using the existing local Euler type. -/
def SatakeParameter.ofInducingValues (α : Fin n → ℂˣ) : SatakeParameter n :=
  ⟨((List.ofFn α : List ℂˣ) : Multiset ℂˣ), by simp⟩

/-- The symmetric factor of the minuscule Hecke eigenvalue, written as the
signed coefficient of the actual inverse local Euler polynomial. -/
def minusculeEulerCoefficient (α : Fin n → ℂˣ) (r : ℕ) : ℂ :=
  (-1 : ℂ)^r * (SatakeParameter.ofInducingValues α).eulerPolynomial.coeff r

/-- The spherical double-coset sum on normalized unramified induction acts
by the r-th elementary symmetric function of the true uniformizer values,
times the conventional power of the positive residue-cardinality root. -/
def MinusculeSphericalEigenvalue (v : Arith.FinPlace K) (α : Fin n → ℂˣ) : Prop :=
  ∀ (I : Finset (Fin n)) (f : UnramifiedSphericalSpace v α) (g : FinitePlaceGL n v),
    sphericalDoubleCosetValue v (minusculeDiagonal v I) α f g =
      (residueCardSqrt v : ℂ) ^ (I.card*(n-I.card)) *
        minusculeEulerCoefficient α I.card * f.valueAt v α g

end

end TruthMines.Core.NumberTheory.Automorphic
