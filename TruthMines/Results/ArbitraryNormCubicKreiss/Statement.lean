module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TruthMines.Core.OperatorTheory.Kreiss

/-!
# Statements for the Optimal 3D Arbitrary-Norm Kreiss Constant (`C(3) = 27 / 4`)

Declares `IsAnnihilatedByCubic`, `dividedDiff3`, `cubicPsi`, `cubicPhi`,
`cubicTwoPointEnvelope`, `cubicThreePointEnvelope`, `BoundedCubicResolventCoverHolds`,
and the six exported main claims (conditional on `hCert : BoundedCubicResolventCoverHolds`,
discharged by `certificates/three-dim-kreiss-constant/`).
Note: universe-polymorphic theorems in `CubicSharpBanach.lean` are instantiated at `Type 0`
here so each `Claim.*` is a closed `Prop` with no universe parameters.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ENNReal
open TruthMines.Core.OperatorTheory.Kreiss

namespace TruthMines.Results.ArbitraryNormCubicKreiss

section CubicAnnihilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An operator `A : E →L[ℂ] E` is annihilated by a nonzero complex polynomial of degree at most
`3`. Every operator on a finite-dimensional complex normed space with `Module.finrank ℂ E ≤ 3`
satisfies this condition via its characteristic polynomial. -/
def IsAnnihilatedByCubic (A : E →L[ℂ] E) : Prop :=
  ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree ≤ 3 ∧ Polynomial.aeval A p = 0

end CubicAnnihilation

/-- Second-order polynomial divided difference `[a, b, c; X^k] = ∑_{j < k} a^{k-1-j} [b, c; X^j]`,
valid unconditionally for all `a, b, c : ℂ` (including confluent triples). -/
def dividedDiff3 (a b c : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range k, a ^ (k - 1 - j) * dividedDiff b c j

/-- Bilinear probe numerator `Ψ_k(a, b, c; zp, zq)` defined unconditionally for all `a, b, c : ℂ`
via polynomial divided differences. -/
def cubicPsi (a b c : ℂ) (k : ℕ) (zp zq : ℂ) : ℂ :=
  (b ^ k + (c - a) * dividedDiff b c k) -
    dividedDiff b c k * ((zp - a) + (zq - a)) +
    dividedDiff3 a b c k * ((zp - a) * (zq - a))

/-- Affine probe numerator `Φ_k(a, b, c; zw)` for two-point resolvent interpolation. -/
def cubicPhi (a b c : ℂ) (k : ℕ) (zw : ℂ) : ℂ :=
  dividedDiff b c k - dividedDiff3 a b c k * (zw - a)

/-- Two-point scalar resolvent-interpolant `L¹` multiplier envelope at exterior probes `z₁, z₂`. -/
noncomputable def cubicTwoPointEnvelope (a b c : ℂ) (k : ℕ) (z₁ z₂ : ℂ) : ℝ :=
  ‖cubicPsi a b c k z₁ z₂‖ +
    ‖cubicPhi a b c k z₂‖ * (‖z₁ - a‖ * ‖z₁ - b‖ * ‖z₁ - c‖) / ((‖z₁‖ - 1) * ‖z₁ - z₂‖) +
    ‖cubicPhi a b c k z₁‖ * (‖z₂ - a‖ * ‖z₂ - b‖ * ‖z₂ - c‖) / ((‖z₂‖ - 1) * ‖z₁ - z₂‖)

/-- Three-point scalar resolvent-interpolant `L¹` multiplier envelope at exterior probes
`z₁, z₂, z₃`. -/
noncomputable def cubicThreePointEnvelope (a b c : ℂ) (k : ℕ) (z₁ z₂ z₃ : ℂ) : ℝ :=
  ‖cubicPsi a b c k z₂ z₃‖ * (‖z₁ - a‖ * ‖z₁ - b‖ * ‖z₁ - c‖) /
      ((‖z₁‖ - 1) * ‖z₁ - z₂‖ * ‖z₁ - z₃‖) +
    ‖cubicPsi a b c k z₃ z₁‖ * (‖z₂ - a‖ * ‖z₂ - b‖ * ‖z₂ - c‖) /
      ((‖z₂‖ - 1) * ‖z₂ - z₃‖ * ‖z₂ - z₁‖) +
    ‖cubicPsi a b c k z₁ z₂‖ * (‖z₃ - a‖ * ‖z₃ - b‖ * ‖z₃ - c‖) /
      ((‖z₃‖ - 1) * ‖z₃ - z₁‖ * ‖z₃ - z₂‖)

/-- Scalar exterior resolvent-interpolant covering property on the bounded normalized regime
`3 ≤ k`, `0 < ρ < 1`, `(k : ℝ) * (1 - ρ) / ρ < 28`, `a = (ρ : ℂ)`, `‖b‖ ≤ ρ`, `‖c‖ ≤ ρ`,
`c.im ≤ 0`, and `‖(ρ : ℂ) - b‖ ≤ ‖(ρ : ℂ) - c‖`. -/
def BoundedCubicResolventCoverHolds : Prop :=
  ∀ (k : ℕ) (ρ : ℝ) (b c : ℂ),
    3 ≤ k → 0 < ρ → ρ < 1 → (k : ℝ) * (1 - ρ) / ρ < 28 →
    ‖b‖ ≤ ρ → ‖c‖ ≤ ρ → c.im ≤ 0 → ‖(ρ : ℂ) - b‖ ≤ ‖(ρ : ℂ) - c‖ →
    (∃ z₁ z₂ : ℂ, 1 < ‖z₁‖ ∧ 1 < ‖z₂‖ ∧ z₁ ≠ z₂ ∧
      cubicTwoPointEnvelope (ρ : ℂ) b c k z₁ z₂ ≤ 27 / 4) ∨
    (∃ z₁ z₂ z₃ : ℂ, 1 < ‖z₁‖ ∧ 1 < ‖z₂‖ ∧ 1 < ‖z₃‖ ∧
      z₁ ≠ z₂ ∧ z₁ ≠ z₃ ∧ z₂ ≠ z₃ ∧
      cubicThreePointEnvelope (ρ : ℂ) b c k z₁ z₂ z₃ ≤ 27 / 4)

/-- Claim asserting `arbitraryNormKreissConstant 3 = 27 / 4` given `BoundedCubicResolventCoverHolds`. -/
def Claim.arbitraryNormKreissConstant_three_proved : Prop :=
  BoundedCubicResolventCoverHolds →
    arbitraryNormKreissConstant 3 = (27 / 4 : ℝ≥0∞)

/-- Claim asserting `arbitraryNormKreissConstant 3 < 3e` given `BoundedCubicResolventCoverHolds`. -/
def Claim.arbitraryNormKreissConstant_three_lt_spijker_proved : Prop :=
  BoundedCubicResolventCoverHolds →
    arbitraryNormKreissConstant 3 < ENNReal.ofReal (3 * Real.exp 1)

/-- Claim asserting the Banach-space cubic Kreiss power bound `‖A ^ k‖ ≤ (27 / 4) * K`. -/
def Claim.norm_pow_le_twentySeven_div_four_mul_banach_cubic_proved : Prop :=
  BoundedCubicResolventCoverHolds →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      {A : E →L[ℂ] E} {K : ℝ},
      IsAnnihilatedByCubic A → 1 ≤ K → IsKreissBounded A K →
      ∀ k : ℕ, ‖A ^ k‖ ≤ (27 / 4) * K

/-- Claim asserting `powerSup A / kreissConstant A ≤ 27 / 4` for `finrank ℂ E ≤ 3`. -/
def Claim.powerSup_div_kreissConstant_le_twentySeven_div_four_of_finrank_le_three_proved : Prop :=
  BoundedCubicResolventCoverHolds →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E ≤ 3 → ∀ (A : E →L[ℂ] E), kreissConstant A ≠ ⊤ →
      powerSup A / kreissConstant A ≤ (27 / 4 : ℝ≥0∞)

/-- Claim asserting `normKreissMultiplier E ≤ 27 / 4` for `finrank ℂ E ≤ 3`. -/
def Claim.normKreissMultiplier_le_twentySeven_div_four_of_finrank_le_three_proved : Prop :=
  BoundedCubicResolventCoverHolds →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E ≤ 3 → normKreissMultiplier E ≤ (27 / 4 : ℝ≥0∞)

/-- Claim asserting `normKreissMultiplier E = 27 / 4` for `finrank ℂ E = 3`. -/
def Claim.normKreissMultiplier_eq_twentySeven_div_four_of_finrank_eq_three_proved : Prop :=
  BoundedCubicResolventCoverHolds →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E],
      Module.finrank ℂ E = 3 → normKreissMultiplier E = (27 / 4 : ℝ≥0∞)

end TruthMines.Results.ArbitraryNormCubicKreiss
