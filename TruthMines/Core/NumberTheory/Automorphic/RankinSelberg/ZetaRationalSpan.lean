/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.RationalGerm

/-!
# The actual rational local zeta span

Representation of a rational continuation through the injective
germ evaluation of the genuine local integral.
-/
@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix NumberField Topology Polynomial Filter Representation
open _root_.MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset Whittaker

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "G" => FinitePlaceGL (n+1) v
local notation "μ" => leftUnipotentQuotientMeasure (n+1) v
local notation "𝒢" => Filter.Germ (atTop : Filter ℝ) ℂ

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]


/-- Rational functions agreeing eventually with the actual local
integral of one pair of vectors and one Schwartz–Bruhat row test.
The equality is in a genuine germ ring with an injective rational
parameter evaluation. -/
noncomputable def rationalEqualRankZetaSet (v : FinPlace K) {n : ℕ}
    (ρ : Representation ℂ (FinitePlaceGL (n+1) v) V) (ell : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ (FinitePlaceGL (n+1) v) W) (m : W →ₗ[ℂ] ℂ) : Set (RatFunc ℂ) :=
  {F | ∃ (w : V) (z : W) (Φ : (Fin (n+1) → Place.Completion (Place.fin v)) → ℂ),
    IsLocallyConstant Φ ∧ HasCompactSupport Φ ∧
    finitePlaceRationalGerm v F =
      ((fun s : ℝ => equalRankZeta v ρ ell τ m (leftUnipotentQuotientMeasure (n+1) v) w z Φ (s : ℂ)) : 𝒢)}

/-- The ordinary complex linear span, before proving Laurent stability. -/
noncomputable def rationalEqualRankZetaSpan (v : FinPlace K) {n : ℕ}
    (ρ : Representation ℂ (FinitePlaceGL (n+1) v) V) (ell : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ (FinitePlaceGL (n+1) v) W) (m : W →ₗ[ℂ] ℂ) : Submodule ℂ (RatFunc ℂ) :=
  Submodule.span ℂ (rationalEqualRankZetaSet v ρ ell τ m)

/-- Rational continuations on a genuine complex right half-plane.
The numerator is Laurent, the denominator is an ordinary polynomial
nonvanishing on that half-plane, and the actual integral is absolutely
convergent there. The final normalized-generator theorem identifies this set with
the injective real-axis germ description using the adopted rationality theorem. -/
noncomputable def rationalEqualRankZetaComplexSet
    (ρ : Representation ℂ G V) (ell : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ G W) (m : W →ₗ[ℂ] ℂ) : Set (RatFunc ℂ) :=
  {F | ∃ (w : V) (z : W) (Φ : (Fin (n+1) → Fv) → ℂ),
    IsLocallyConstant Φ ∧ HasCompactSupport Φ ∧
    ∃ (A : LaurentPolynomial ℂ) (D : Polynomial ℂ) (R : ℝ),
      D.eval 0 = 1 ∧ F = laurentToRatFunc A / (D : RatFunc ℂ) ∧
      ∀ s : ℂ, R < s.re →
        D.eval (GodementJacquet.spectralUnit v s : ℂ) ≠ 0 ∧
        Integrable (equalRankZetaKernel v ρ ell τ m w z Φ s) μ ∧
        equalRankZeta v ρ ell τ m μ w z Φ s =
          finitePlaceLaurentEvaluate v A s / D.eval (GodementJacquet.spectralUnit v s : ℂ)}

/-- The ordinary complex span of rational continuations on the actual
complex half-plane, rather than a module span over the Laurent ring. -/
noncomputable def rationalEqualRankZetaComplexSpan
    (ρ : Representation ℂ G V) (ell : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ G W) (m : W →ₗ[ℂ] ℂ) : Submodule ℂ (RatFunc ℂ) :=
  Submodule.span ℂ (rationalEqualRankZetaComplexSet v ρ ell τ m)

/-- The eventual absolute convergence required for right translations. -/
def EqualRankEventuallyIntegrable (v : FinPlace K) {n : ℕ}
    (ρ : Representation ℂ (FinitePlaceGL (n+1) v) V) (ell : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ (FinitePlaceGL (n+1) v) W) (m : W →ₗ[ℂ] ℂ) : Prop :=
  ∀ (w : V) (z : W) (Φ : (Fin (n+1) → Place.Completion (Place.fin v)) → ℂ),
    IsLocallyConstant Φ → HasCompactSupport Φ →
      ∀ᶠ s : ℝ in atTop, Integrable (equalRankZetaKernel v ρ ell τ m w z Φ (s : ℂ)) (leftUnipotentQuotientMeasure (n+1) v)

/-- A common Laurent denominator for the actual rational continuations.
The adopted `exists_equalRank_rationality` supplies this property, not an analytic axiom. -/
def EqualRankCommonLaurentDenominator (v : FinPlace K) {n : ℕ}
    (ρ : Representation ℂ (FinitePlaceGL (n+1) v) V) (ell : V →ₗ[ℂ] ℂ)
    (τ : Representation ℂ (FinitePlaceGL (n+1) v) W) (m : W →ₗ[ℂ] ℂ)
    (D : Polynomial ℂ) : Prop :=
  ∀ (w : V) (z : W) (Φ : (Fin (n+1) → Place.Completion (Place.fin v)) → ℂ),
    IsLocallyConstant Φ → HasCompactSupport Φ →
      ∃ a : LaurentPolynomial ℂ,
        finitePlaceRationalGerm v (laurentToRatFunc a / (D : RatFunc ℂ)) =
          ((fun s : ℝ => equalRankZeta v ρ ell τ m (leftUnipotentQuotientMeasure (n+1) v) w z Φ (s : ℂ)) : 𝒢)

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
