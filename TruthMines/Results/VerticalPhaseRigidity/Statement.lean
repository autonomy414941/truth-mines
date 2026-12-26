module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Uniform phase separation for logarithms of Euler products

In the normalization with center `1/2`, use coefficients `b n` in the *ordinary*
Dirichlet series for the logarithm of a quotient. For local parameters of modulus
at most one and uniformly bounded degrees, the log coefficient at `p^j` is a
difference of sums of powers divided by `j`. The bound `tempered` uses exactly
this normalization, since `Λ(p^j) / log(p^j) = 1/j`.

At a point `1/2 + σ - it`, write `G` for the log series. We test the unit phase
`exp(G - conj G)` against every function `c * exp(iut)` with `‖c‖ = 1`. The
Dirichlet coefficients may be arbitrary subject to the explicit inequalities.
There is no continuation, growth, zero count or functional equation hypothesis.

The first-prime distance problem comes from Farmer, Pitale, Ryan and Schmidt,
*Multiplicity one for analytic L-functions and applications*, §2.6 and Theorem 2.3.
The conclusion below is a local lower bound uniform over all vertical translates.
The distinction from the global uniqueness problem matters even when the two
Dirichlet series being compared have identical gamma factors.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate ArithmeticFunction.vonMangoldt
open Complex (I)

namespace TruthMines.Results.VerticalPhaseRigidity

def wave (x t : ℝ) : ℂ := Complex.exp (I * (x : ℂ) * t)

def phase (w : ℂ) : ℂ := Complex.exp (w - conj w)

variable {τ : Type*}

/-- Horizontal displacement by `σ` in a Dirichlet series with frequencies `y`. -/
def attenuate (y : τ → ℝ) (a : τ → ℂ) (σ : ℝ) (n : τ) : ℂ :=
  a n * Real.exp (-σ * y n)

def series (y : τ → ℝ) (a : τ → ℂ) (t : ℝ) : ℂ :=
  ∑' n, a n * wave (y n) t

def quotientPhase (y : τ → ℝ) (a : τ → ℂ) (σ t : ℝ) : ℂ :=
  phase (series y (attenuate y a σ) t)

/-- Absolute convergence on each displaced line. -/
def regular (y : τ → ℝ) (a : τ → ℂ) : Prop :=
  ∀ σ : ℝ, 0 < σ → Summable (fun n => ‖attenuate y a σ n‖)

/-- Cumulative prime discrepancy on the square-root scale. -/
def primeMass (b : ℕ → ℂ) (j : ℕ) : ℝ :=
  Real.exp (-(j : ℝ) / 2) * ∑ p ∈ Nat.primesLE ⌊Real.exp (j + 1)⌋₊, ‖b p‖

/-- Index the integers at least two, avoiding the zero log frequency. -/
def logFreq (n : ℕ) : ℝ := Real.log ↑(n + 2)

/-- The coefficients shifted to the central line. -/
def logAmp (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  b (n + 2) * Real.exp (-logFreq n / 2)

/-- The bound includes vanishing off the prime powers for `n ≥ 2`. -/
def tempered (b : ℕ → ℂ) (D : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ‖b n‖ * Real.log n ≤ D * Λ n

/-- A nonzero log coefficient forces a common positive error on all intervals of
some fixed length, even allowing the best affine phase separately on each one. -/
def Claim.uniformPhaseGap : Prop :=
  ∀ (b : ℕ → ℂ) (D : ℝ), 0 ≤ D → tempered b D →
    (Summable fun j => primeMass b j ^ 2) →
    regular logFreq (logAmp b) ∧
    ((∃ m, 2 ≤ m ∧ b m ≠ 0) →
      ∃ R > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ σ : ℝ, 0 < σ → σ < ε →
        ∀ x u : ℝ, ∀ c : ℂ, ‖c‖ = 1 →
          ε ≤ ∫ t in Set.Icc (-R) R,
            ‖quotientPhase logFreq (logAmp b) σ (t + x) - c * wave u t‖)

end TruthMines.Results.VerticalPhaseRigidity
