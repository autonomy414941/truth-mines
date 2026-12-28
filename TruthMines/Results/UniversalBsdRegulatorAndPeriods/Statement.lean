module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import TruthMines.Results.MultiplicativeBsdRegulator.Statement.Defs
public import TruthMines.Results.UniversalBsdRegulatorAndPeriods.Statement.Defs

/-!
# Statements for `TruthMines.Results.UniversalBsdRegulatorAndPeriods`

Declares the four headline `Claim.*` propositions for universal algebraic independence and
transcendence of `realPeriod`, `Real.pi`, `bsdRegulator`, and `neronTateHeight` over `ℚ`.
-/

@[expose] public section
noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Results.MultiplicativeBsdRegulator

namespace TruthMines.Results.UniversalBsdRegulatorAndPeriods

/-- Joint algebraic independence over `ℚ` of `(realPeriod W, π, bsdRegulator W P)` for every
elliptic curve `W / ℚ` and every nonempty `ℤ`-linearly independent tuple `P`. -/
def Claim.algebraicIndependent_realPeriod_pi_bsdRegulator : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}, 0 < r →
    ∀ {P : Fin r → W.toAffine.Point}, LinearIndependent ℤ P →
      AlgebraicIndependent ℚ ![realPeriod W, Real.pi, bsdRegulator W P]

/-- Universal transcendence over `ℚ` of the arbitrary-rank BSD regulator `bsdRegulator W P`. -/
def Claim.transcendental_bsdRegulator : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}, 0 < r →
    ∀ {P : Fin r → W.toAffine.Point}, LinearIndependent ℤ P →
      Transcendental ℚ (bsdRegulator W P)

/-- Universal transcendence over `ℚ` of the canonical Néron–Tate height `neronTateHeight W P`. -/
def Claim.transcendental_neronTateHeight : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] {P : W.toAffine.Point},
    ¬ IsOfFinAddOrder P →
      Transcendental ℚ (neronTateHeight W P)

/-- Universal transcendence over `ℚ` of the period–regulator product
`realPeriod W * bsdRegulator W P`. -/
def Claim.transcendental_realPeriod_mul_bsdRegulator : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}, 0 < r →
    ∀ {P : Fin r → W.toAffine.Point}, LinearIndependent ℤ P →
      Transcendental ℚ (realPeriod W * bsdRegulator W P)

end TruthMines.Results.UniversalBsdRegulatorAndPeriods
end
