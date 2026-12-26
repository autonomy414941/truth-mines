module

public import TruthMines.Results.HigherDerivativeSendovAsymptotics.Statement

/-!
# Statements for Higher-Derivative Sendov Codimension-Two Conjectures

Defines the odd-degree extremal polynomial `sendovOddExtremalPoly`, the chiral three-point
unit-circle family `chiralEvenPoly` (`chiralOmega1`, `chiralOmega2`), and Sendov's 2002
even-degree codimension-two conjecture `SendovEvenCodimensionTwoConjecture`, together with the
settled odd-degree characterization and all-degree even-degree disproof claims.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TruthMines.Results.HigherDerivativeSendovCodimensionTwo

open scoped Polynomial
open Polynomial
open TruthMines.Results.HigherDerivativeSendovAsymptotics

/-- Odd-degree codimension-2 extremal polynomial `(X - C a) * (X^2 + (2m/(m+1)) a X + a^2)^m`. -/
def sendovOddExtremalPoly (m : ℕ) (a : ℂ) : ℂ[X] :=
  (X - C a) * (X ^ 2 + C ((((2 * (m : ℝ)) / ((m : ℝ) + 1) : ℝ) : ℂ) * a) * X + C (a ^ 2)) ^ m

/-- First non-real peripheral root `ω₁(m)` on `‖z‖ = 1` (multiplicity `m`). -/
def chiralOmega1 (m : ℕ) : ℂ :=
  let mr : ℝ := (m : ℝ)
  let sr : ℝ := Real.sqrt (2 * mr)
  let den : ℝ := (2 * mr + 1) * (mr + 2)
  ⟨-(2 * mr ^ 2 + 3 * mr + 2) / den, -2 * (mr + 1) * sr / den⟩

/-- Second non-real peripheral root `ω₂(m)` on `‖z‖ = 1` (multiplicity `m + 1`). -/
def chiralOmega2 (m : ℕ) : ℂ :=
  let mr : ℝ := (m : ℝ)
  let sr : ℝ := Real.sqrt (2 * mr)
  let den : ℝ := 2 * mr + 1
  ⟨(1 - 2 * mr) / den, 2 * sr / den⟩

/-- Chiral three-point unit-circle polynomial `(X - 1) * (X - C (ω₁(m)))^m * (X - C (ω₂(m)))^(m + 1)`
of even degree `2 m + 2`. -/
def chiralEvenPoly (m : ℕ) : ℂ[X] :=
  (X - 1) * (X - C (chiralOmega1 m)) ^ m * (X - C (chiralOmega2 m)) ^ (m + 1)

/-- **Sendov's 2002 Even-Degree Codimension-2 Conjecture** (*Serdica Math. J.* **28** (2002), p. 299):
for every even degree `n = 2 m + 2 ≥ 6` (`m ≥ 2`), Sendov conjectured that
`sendovNormalizedRadius n (n - 2) = 1 + √(((n - 2)(n - 4)) / (n(n + 2)))`. -/
def SendovEvenCodimensionTwoConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    let n : ℕ := 2 * m + 2
    sendovNormalizedRadius n (n - 2) =
      1 + Real.sqrt ((((n : ℝ) - 2) * ((n : ℝ) - 4)) / ((n : ℝ) * ((n : ℝ) + 2)))

/-- **Sendov's Odd-Degree Codimension-2 Conjecture and Extremal Classification**
(*Serdica Math. J.* **28** (2002), p. 299 & Conjecture 4, p. 287). -/
def Claim.sendovOddCodimensionTwoConjecture : Prop :=
  (∀ m : ℕ, 1 ≤ m →
    sendovNormalizedRadius (2 * m + 1) (2 * m - 1) = (2 * (m : ℝ)) / ((m : ℝ) + 1)) ∧
  (∀ (m : ℕ) (p : ℂ[X]) (a : ℂ), 1 ≤ m → IsUnitDiskPoly (2 * m + 1) p → p.IsRoot a →
    (minHigherDerivDist (2 * m - 1) p a = (2 * (m : ℝ)) / ((m : ℝ) + 1) ↔
      ‖a‖ = 1 ∧ p = C p.leadingCoeff * sendovOddExtremalPoly m a)) ∧
  (∀ (m : ℕ) (p : ℂ[X]) (a : ℂ), 1 ≤ m → IsUnitDiskPoly (2 * m + 1) p → p.IsRoot a →
    minHigherDerivDist (2 * m - 1) p a = sendovNormalizedRadius (2 * m + 1) (2 * m - 1) →
    ∃ c ζ₀ : ℂ, c ≠ 0 ∧
      higherDeriv (2 * m - 1) p = C c * (X - C ζ₀) ^ ((2 * m + 1) - (2 * m - 1)))

/-- All-degree chiral refutation of Sendov's 2002 even-degree codimension-two formula for every
`m ≥ 2` (`n = 2 m + 2 ≥ 6`). -/
def Claim.sendovEvenCodimensionTwoConjecture_false_for_all_ge_six : Prop :=
  ∀ (m : ℕ), 2 ≤ m →
    let n : ℕ := 2 * m + 2
    IsSendovMinimalDiskPoly n (chiralEvenPoly m) ∧
    (chiralEvenPoly m).IsRoot 1 ∧
    minHigherDerivDist (n - 2) (chiralEvenPoly m) 1 =
      2 * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2)) ∧
    1 + Real.sqrt ((((n : ℝ) - 2) * ((n : ℝ) - 4)) / ((n : ℝ) * ((n : ℝ) + 2))) <
      2 * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2)) ∧
    2 * Real.sqrt ((m : ℝ) / ((m : ℝ) + 2)) ≤ sendovNormalizedRadius n (n - 2)

/-- Disproof of `SendovEvenCodimensionTwoConjecture`. -/
def Claim.sendovEvenCodimensionTwoConjecture_disproved : Prop :=
  ¬ SendovEvenCodimensionTwoConjecture

end TruthMines.Results.HigherDerivativeSendovCodimensionTwo
