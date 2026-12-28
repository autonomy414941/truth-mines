module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import TruthMines.Results.MultiplicativeBsdRegulator.Statement.Defs

/-!
# Statements for `TruthMines.Results.MultiplicativeBsdRegulator`

Declares the three headline `Claim.*` propositions for transcendence of the Néron–Tate height
and arbitrary-rank Birch–Swinnerton-Dyer regulator for elliptic curves over `ℚ` with a prime of
multiplicative or potentially multiplicative reduction, together with the Cremona `37a1` witness.
-/

@[expose] public section
noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TruthMines.Results.MultiplicativeBsdRegulator

/-- **Transcendence of the Arbitrary-Rank Birch–Swinnerton-Dyer Regulator for Multiplicative
Reduction Over `ℚ`**. -/
def Claim.transcendental_bsdRegulator_of_multiplicativeReduction : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime],
    1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖ →
    ∀ {r : ℕ}, 0 < r →
    ∀ {P : Fin r → W.toAffine.Point}, LinearIndependent ℤ P →
      Transcendental ℚ (bsdRegulator W P)

/-- **Transcendence of the Canonical Néron–Tate Height for Multiplicative Reduction Over `ℚ`**. -/
def Claim.transcendental_neronTateHeight_of_multiplicativeReduction : Prop :=
  ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] (p : ℕ) [Fact p.Prime],
    1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖ →
    ∀ {P : W.toAffine.Point}, ¬ IsOfFinAddOrder P →
      Transcendental ℚ (neronTateHeight W P)

/-- Explicit non-vacuity witness on Cremona `37a1` (`y² + y = x³ - x`, `P = (0, 0)`). -/
def Claim.curve37a1_neronTateHeight_and_bsdRegulator_transcendental : Prop :=
  Transcendental ℚ (neronTateHeight curve37a1 point37a1) ∧
    Transcendental ℚ (bsdRegulator curve37a1 (![point37a1] : Fin 1 → curve37a1.toAffine.Point))

end TruthMines.Results.MultiplicativeBsdRegulator
end
