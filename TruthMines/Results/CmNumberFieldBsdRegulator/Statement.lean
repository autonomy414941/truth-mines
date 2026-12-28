module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Heights.CanonicalHeight
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
public import TruthMines.Results.UniversalBsdRegulatorAndPeriods.Statement.Defs
public import TruthMines.Results.NumberFieldBsdRegulatorAndPeriods.Statement.Defs
public import TruthMines.Results.CmNumberFieldBsdRegulator.Statement.Defs

/-!
# Statements for `TruthMines.Results.CmNumberFieldBsdRegulator`

Declares the ten headline `Claim.*` propositions for `j ∈ {0, 1728}` CM elliptic curves over
arbitrary number fields, including the `ℚ(i)` and `ℚ(∛2)` non-vacuity witnesses.
-/

@[expose] public section
noncomputable section

open Complex WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.EllipticArithmetic
open TruthMines.Results.UniversalBsdRegulatorAndPeriods (realPeriod)
open TruthMines.Results.NumberFieldBsdRegulatorAndPeriods (shortCharZero_isElliptic_of_rat)

namespace TruthMines.Results.CmNumberFieldBsdRegulator

def Claim.algebraicIndependent_cm_shortIntegral_periods_and_regulator : Prop :=
  ∀ (L : IntermediateField ℚ ℂ) [NumberField L] [IsGalois ℚ L],
    I ∈ L → ∀ {ω₃ : L}, ω₃ ^ 2 + ω₃ + 1 = 0 →
    ∀ (isJ0 : Bool) (A B : ℤ) [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic],
    cmShortCond isJ0 A B →
    ∀ {r : ℕ}, 0 < r →
    ∀ {P₀ : Fin r → (shortWeierstrassCurve (A : L) (B : L)).toAffine.Point},
    LinearIndependent ℤ P₀ →
      AlgebraicIndependent ℚ
        ![realPeriod (shortWeierstrassCurve (A : ℚ) (B : ℚ)),
          Real.pi,
          numberFieldBsdRegulator (shortWeierstrassCurve (A : L) (B : L)) P₀]

def Claim.algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm_variableChange.{u} : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
    (W.j = 0 ∨ W.j = 1728) →
    ∀ (K : Type u) [Field K] [NumberField K] [DecidableEq K] (C : VariableChange K)
      {r : ℕ}, 0 < r →
    ∀ {P : Fin r → (C • (W.baseChange K)).toAffine.Point}, LinearIndependent ℤ P →
      AlgebraicIndependent ℚ
        ![realPeriod W, Real.pi, numberFieldBsdRegulator (C • (W.baseChange K)) P]

def Claim.algebraicIndependent_realPeriod_pi_numberFieldBsdRegulator_cm.{u} : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
    (W.j = 0 ∨ W.j = 1728) →
    ∀ (K : Type u) [Field K] [NumberField K] [DecidableEq K] {r : ℕ}, 0 < r →
    ∀ {P : Fin r → (W.baseChange K).toAffine.Point}, LinearIndependent ℤ P →
      AlgebraicIndependent ℚ
        ![realPeriod W, Real.pi, numberFieldBsdRegulator (W.baseChange K) P]

def Claim.algebraicIndependent_realPeriod_pi_mordellWeilRegulator_cm.{u} : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
    (W.j = 0 ∨ W.j = 1728) →
    ∀ (K : Type u) [Field K] [NumberField K] [DecidableEq K] (C : VariableChange K),
    0 < Module.finrank ℤ (C • (W.baseChange K)).toAffine.Point →
      AlgebraicIndependent ℚ
        ![realPeriod W, Real.pi, mordellWeilRegulator (C • (W.baseChange K))]

def Claim.algebraicIndependent_realPeriod_pi_mordellWeilRegulator_baseChange_cm.{u} : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
    (W.j = 0 ∨ W.j = 1728) →
    ∀ (K : Type u) [Field K] [NumberField K] [DecidableEq K],
    0 < Module.finrank ℤ (W.baseChange K).toAffine.Point →
      AlgebraicIndependent ℚ
        ![realPeriod W, Real.pi, mordellWeilRegulator (W.baseChange K)]

def Claim.transcendental_numberFieldBsdRegulator_of_j_zero_or_1728.{u} : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    ∀ {r : ℕ}, 0 < r →
    ∀ {P : Fin r → E.toAffine.Point}, LinearIndependent ℤ P →
      Transcendental ℚ (numberFieldBsdRegulator E P)

def Claim.transcendental_mordellWeilRegulator_of_j_zero_or_1728.{u} : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    0 < Module.finrank ℤ E.toAffine.Point →
      Transcendental ℚ (mordellWeilRegulator E)

def Claim.transcendental_numberFieldNeronTateHeight_of_j_zero_or_1728.{u} : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve K) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    ∀ {P : E.toAffine.Point}, ¬ IsOfFinAddOrder P →
      Transcendental ℚ (numberFieldNeronTateHeight E P)

def Claim.curve1728Neg2_gaussQI_periods_and_regulator_independent : Prop :=
  AlgebraicIndependent ℚ
    ![realPeriod curve1728Neg2, Real.pi,
      numberFieldBsdRegulator (curve1728Neg2.baseChange GaussFieldQI) gaussCmRank2Pair] ∧
  AlgebraicIndependent ℚ
    ![realPeriod curve1728Neg2, Real.pi,
      mordellWeilRegulator (curve1728Neg2.baseChange GaussFieldQI)]

def Claim.cubicSexticTwist_height_and_regulator_transcendental : Prop :=
  (∀ (W : WeierstrassCurve ℚ) (C : VariableChange CubicFieldQCbrt2),
    C • (W.baseChange CubicFieldQCbrt2) ≠ cubicSexticTwistCurve) ∧
  Transcendental ℚ
    (numberFieldNeronTateHeight cubicSexticTwistCurve cubicSexticTwistPoint) ∧
  Transcendental ℚ (mordellWeilRegulator cubicSexticTwistCurve)

end TruthMines.Results.CmNumberFieldBsdRegulator
end
