module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# Smooth reduction and the classical Tamagawa index of a Weierstrass curve

Over a discrete valuation ring the smooth locus of the minimal reduction
determines the local Tamagawa index in the genuine group of points.
For a number field the local definition uses Mathlib's adic completion
at the given finite place. These are the definitions previously used in
the cyclic-cubic BSD package.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

section LocalAndGlobalTamagawa

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {L : Type*} [Field L] [Algebra R L] [IsFractionRing R L]

/-- The set of `L`-rational points on an `R`-minimal Weierstrass model `W_loc` whose projective
reduction modulo the maximal ideal of `R` lies in the smooth locus of `W_loc.reduction R`:
- the point at infinity `0`;
- formal-group points `Point.some x y h` with `x ∉ range (algebraMap R L)` (negative valuation,
  reducing projectively to `[0 : 1 : 0] = 0`); and
- `R`-integral affine points `(x₀, y₀) ∈ R²` whose residue class `(x̄₀, ȳ₀)` is nonsingular on
  `(W_loc.reduction R).toAffine`. -/
def nonsingularReductionSet (W_loc : WeierstrassCurve L) [WeierstrassCurve.IsMinimal R W_loc] :
    Set W_loc.toAffine.Point :=
  {P | match P with
    | 0 => True
    | Point.some x y _ =>
        (¬ ∃ x₀ : R, algebraMap R L x₀ = x) ∨
        ∃ (x₀ y₀ : R), algebraMap R L x₀ = x ∧ algebraMap R L y₀ = y ∧
          (W_loc.reduction R).toAffine.Nonsingular
            (IsLocalRing.residue R x₀) (IsLocalRing.residue R y₀)}

/-- The local nonsingular-reduction subgroup `W_{loc, 0}(L) ≤ W_loc(L)`. -/
def nonsingularReductionSubgroup (W_loc : WeierstrassCurve L) [WeierstrassCurve.IsMinimal R W_loc] :
    AddSubgroup W_loc.toAffine.Point :=
  AddSubgroup.closure (nonsingularReductionSet R W_loc)

end LocalAndGlobalTamagawa

section NumberFieldTamagawa

variable {K : Type} [Field K] [NumberField K]

/-- Local Tamagawa number `c_v(W/K) = [W(K_v) : W_0(K_v)]` of `W : WeierstrassCurve K` at a finite
place `v : HeightOneSpectrum (𝓞 K)`, computed on the `v.adicCompletionIntegers K`-minimal model
`(W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)`. -/
def numberFieldLocalTamagawa (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  letI W_v := (W.baseChange (v.adicCompletion K)).minimal (v.adicCompletionIntegers K)
  (nonsingularReductionSubgroup (v.adicCompletionIntegers K) W_v).index

/-- Global Tamagawa product `∏'_{v : HeightOneSpectrum (𝓞 K)} c_v(W/K)` over all prime ideals of
`𝓞 K`. -/
def numberFieldGlobalTamagawa (W : WeierstrassCurve K) : ℕ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K), numberFieldLocalTamagawa W v

end NumberFieldTamagawa

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
