module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.CanonicalHeight
public import TruthMines.Results.MultiplicativeBsdRegulator.Statement.Defs
public import TruthMines.Results.UniversalBsdRegulatorAndPeriods.Statement.Defs
public import TruthMines.Results.NumberFieldBsdRegulatorAndPeriods.Statement.Defs

/-!
# Statements for `TruthMines.Results.NumberFieldBsdRegulatorAndPeriods`

Declares the five headline `Claim.*` propositions for four-tuple algebraic independence and
number-field canonical height / BSD regulator transcendence.
-/

@[expose] public section
noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Results.MultiplicativeBsdRegulator
open TruthMines.Results.UniversalBsdRegulatorAndPeriods (realPeriod)

namespace TruthMines.Results.NumberFieldBsdRegulatorAndPeriods

/-- Four-tuple algebraic independence over `ℚ` of
`(realPeriod W, complexPeriod W, π, numberFieldBsdRegulator (C • (W.baseChange K)) P)`. -/
def Claim.algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator_variableChange.{u} : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime],
    1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖ →
    ∀ (K : Type u) [Field K] [NumberField K] [DecidableEq K] (C : VariableChange K)
      {r : ℕ}, 0 < r →
    ∀ {P : Fin r → (C • (W.baseChange K)).toAffine.Point}, LinearIndependent ℤ P →
      AlgebraicIndependent ℚ
        ![realPeriod W, complexPeriod W, Real.pi,
          numberFieldBsdRegulator (C • (W.baseChange K)) P]

/-- Specialization of `algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator_variableChange`
to `C = 1`. -/
def Claim.algebraicIndependent_realPeriod_complexPeriod_pi_numberFieldBsdRegulator.{u} : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime],
    1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖ →
    ∀ (K : Type u) [Field K] [NumberField K] [DecidableEq K] {r : ℕ}, 0 < r →
    ∀ {P : Fin r → (W.baseChange K).toAffine.Point}, LinearIndependent ℤ P →
      AlgebraicIndependent ℚ
        ![realPeriod W, complexPeriod W, Real.pi,
          numberFieldBsdRegulator (W.baseChange K) P]

/-- Transcendence over `ℚ` of `numberFieldBsdRegulator E P` for curves over arbitrary number fields
with non-integral rational `j`-invariant. -/
def Claim.transcendental_numberFieldBsdRegulator_of_rat_j_multiplicative.{u} : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic] (j₀ : ℚ),
    E.j = algebraMap ℚ K j₀ →
    ∀ (p : ℕ) [Fact p.Prime], 1 < ‖(j₀ : ℚ_[p])‖ →
    ∀ {r : ℕ}, 0 < r →
    ∀ {P : Fin r → E.toAffine.Point}, LinearIndependent ℤ P →
      Transcendental ℚ (numberFieldBsdRegulator E P)

/-- Transcendence over `ℚ` of `numberFieldNeronTateHeight E P` for curves over arbitrary number
fields with non-integral rational `j`-invariant. -/
def Claim.transcendental_numberFieldNeronTateHeight_of_rat_j_multiplicative.{u} : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic] (j₀ : ℚ),
    E.j = algebraMap ℚ K j₀ →
    ∀ (p : ℕ) [Fact p.Prime], 1 < ‖(j₀ : ℚ_[p])‖ →
    ∀ {P : E.toAffine.Point}, ¬ IsOfFinAddOrder P →
      Transcendental ℚ (numberFieldNeronTateHeight E P)

/-- Explicit rank-`2` witness on Cremona `37a1` over `ℚ(√-5)`. -/
def Claim.cremona37a1_imagQuadratic_rank2_periods_and_regulator_independent : Prop :=
  NumberField.InfinitePlace.nrRealPlaces ImagQuadQSqrtNeg5 = 0 ∧
    NumberField.InfinitePlace.nrComplexPlaces ImagQuadQSqrtNeg5 = 1 ∧
      AlgebraicIndependent ℚ
        ![realPeriod curve37a1, complexPeriod curve37a1, Real.pi,
          numberFieldBsdRegulator (curve37a1.baseChange ImagQuadQSqrtNeg5) cremona37a1ImagQuadPair]

end TruthMines.Results.NumberFieldBsdRegulatorAndPeriods
end
