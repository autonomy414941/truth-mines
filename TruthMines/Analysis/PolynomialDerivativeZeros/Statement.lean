module

public import Mathlib.Analysis.Complex.Polynomial.GaussLucas
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Extremal Distances from Complex Polynomial Zeros to Higher-Derivative Zeros

Unified specification for higher-derivative extremal zero-to-derivative radii (`higherDerivSendovRadius`
and `sendovNormalizedRadius`) of complex unit-disk polynomials: fixed-order asymptotic convergence
to `1` and quantitative two-sided bounds (`s ≥ 2`), together with the odd-degree codimension-two
extremal classification and all-degree chiral refutation of the even-degree codimension-two formula
(Blagovest Sendov, *Serdica Math. J.* **28** (2002), 283–304).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TruthMines.Analysis.PolynomialDerivativeZeros

open Filter Topology
open scoped Polynomial
open Polynomial

/-- The `s`-th formal derivative `p^{(s)}` of a complex polynomial `p : ℂ[X]`. -/
def higherDeriv (s : ℕ) (p : ℂ[X]) : ℂ[X] :=
  (Polynomial.derivative : ℂ[X] → ℂ[X])^[s] p

/-- `IsUnitDiskPoly n p` holds when `p : ℂ[X]` is nonzero of degree `n` with all complex zeros in
the closed unit disk `‖z‖ ≤ 1`. -/
def IsUnitDiskPoly (n : ℕ) (p : ℂ[X]) : Prop :=
  p ≠ 0 ∧ p.natDegree = n ∧ ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1

/-- `IsSendovMinimalDiskPoly n p` holds when `p` is a degree-`n` unit-disk polynomial for which
the closed unit disk `D(0, 1)` is the minimal-radius closed disk containing all zeros of `p`
(Sendov 2002, p. 286). -/
def IsSendovMinimalDiskPoly (n : ℕ) (p : ℂ[X]) : Prop :=
  IsUnitDiskPoly n p ∧
    ∀ (c : ℂ) (r : ℝ), r < 1 → ¬ (∀ z : ℂ, p.IsRoot z → ‖z - c‖ ≤ r)

/-- Minimum distance `min_{p^{(s)}(ζ) = 0} ‖a - ζ‖` from `a` to the zero set of `higherDeriv s p`. -/
def minHigherDerivDist (s : ℕ) (p : ℂ[X]) (a : ℂ) : ℝ :=
  sInf {d : ℝ | ∃ ζ : ℂ, (higherDeriv s p).IsRoot ζ ∧ d = ‖a - ζ‖}

/-- Extremal higher-derivative Sendov radius over all degree-`n` polynomials with zeros in the
closed unit disk `D(0, 1)`. -/
def higherDerivSendovRadius (n s : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ (p : ℂ[X]) (a : ℂ),
    IsUnitDiskPoly n p ∧ p.IsRoot a ∧ d = minHigherDerivDist s p a}

/-- Sendov's normalized extremal radius `ρ_{n, s}` (Sendov 2002, p. 287 eq. (1) & Conjecture 5)
over degree-`n` polynomials whose minimal enclosing zero disk is `D(0, 1)`. -/
def sendovNormalizedRadius (n s : ℕ) : ℝ :=
  sSup {d : ℝ | ∃ (p : ℂ[X]) (a : ℂ),
    IsSendovMinimalDiskPoly n p ∧ p.IsRoot a ∧ d = minHigherDerivDist s p a}

/-- **Sendov's Conjecture 5 (Asymptotic Limit Part)** (*Serdica Math. J.* **28** (2002), p. 288):
For every fixed derivative order `s ≥ 1`, the extremal higher-derivative Sendov radius `ρ_{n, s}`
(`sendovNormalizedRadius n s`) converges to `1` as `n → ∞`. -/
def Claim.sendovConjectureFiveAsymptoticLimit : Prop :=
  ∀ s : ℕ, 1 ≤ s → Tendsto (fun n : ℕ => sendovNormalizedRadius n s) atTop (𝓝 1)

/-- **Quantitative Two-Sided Higher-Derivative Sendov Sandwich (`s ≥ 2`)**:
For every `s ≥ 2`, `1 + 8 / (75 n) < sendovNormalizedRadius n s` holds for all `n > s` (quantifying
Sendov 2002 Theorem 6), and for all `n ≥ s + max (6^(s+1)) (8(2s+1)((s+1)^2)!)`,
`sendovNormalizedRadius n s ≤ 1 / √(1 - 25 (n - s)^{-2 / (s + 1)})`. -/
def Claim.higherDerivativeSendovTwoSidedBounds : Prop :=
  (∀ n s : ℕ, 2 ≤ s → s < n → 1 + (8 : ℝ) / (75 * (n : ℝ)) < sendovNormalizedRadius n s) ∧
    (∀ n s : ℕ, 2 ≤ s →
      6 ^ (s + 1) ≤ n - s →
      8 * (2 * s + 1) * ((s + 1) * (s + 1)).factorial ≤ n - s →
      sendovNormalizedRadius n s ≤
        1 / Real.sqrt (1 - 25 / (((n - s : ℕ) : ℝ) ^ ((1 : ℝ) / ((s : ℝ) + 1))) ^ 2))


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

end TruthMines.Analysis.PolynomialDerivativeZeros
