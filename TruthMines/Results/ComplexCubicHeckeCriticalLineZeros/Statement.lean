module

public import TruthMines.Core.NumberTheory.Arith.Place.IdealExponents
public import TruthMines.Core.NumberTheory.Arith.Thesis.SphericalGrossenchar.Local
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-!
# Nonlinear additive twists and critical-line zeros for normalized spherical Hecke Größencharaktere of complex cubic fields

This module states two claims for complex (non-totally-real) cubic number fields `K`
(`¬ IsTotallyReal K`, `Module.finrank ℚ K = 3`, i.e., signature `(r₁, r₂) = (1, 1)` with `Δ_K < 0`,
such as `K = ℚ(2^{1/3})`) and normalized spherical Hecke Größencharaktere
`ψ : TruthMines.Core.NumberTheory.Arith.SphericalGrossenchar K` (unramified at infinity, i.e.,
trivial on `{±1} × U(1)` at the real and complex archimedean places with `κ₁ + 2 κ₂ = 0`),
formulated directly in terms of `ψ.euler` and `ψ.L` from `Core`:

* `Claim.complexCubicHeckeNonlinearTwist` bounds the sharp-cutoff nonlinear additive twist
  `nonlinearTwistSum ψ α N = ∑_{1 ≤ n ≤ N} a_ψ(n) exp(2π i α n^{2/3})` (`α ≠ 0`) by
  `C · N^{1499/1800 + ε}` (`1499 / 1800 = 5 / 6 - 1 / 1800 < 5 / 6`, with `C > 0` depending on
  `K, ψ, α, ε`).
* `Claim.complexCubicHeckeCriticalLineOddZeros` states that for every nontrivial `ψ ≠ 1`, `ψ.L` has
  infinitely many zeros `1 / 2 + i t` (`t > 0`) of odd analytic multiplicity on `Re(s) = 1 / 2`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ComplexCubicHeckeCriticalLineZeros

open Complex NumberField
open scoped BigOperators Classical
open TruthMines.Core.NumberTheory.Arith

section Definitions

variable {K : Type} [Field K] [NumberField K]

/-- Multiplicative Hecke character value `ψ(I)` on integral ideals `I : Ideal (𝓞 K)`, extended
multiplicatively from the `Core` prime-ideal Satake coefficients `ψ.euler v` (vanishing on `⊥` and
on ideals not coprime to the ramified places of `ψ`). -/
def idealCoeff (ψ : SphericalGrossenchar K) (I : Ideal (𝓞 K)) : ℂ :=
  if I = ⊥ then 0 else (idealExponents I).prod fun v k => ψ.euler v ^ k

/-- `n`-th ideal-norm Dirichlet coefficient `a_ψ(n) = ∑_{0 ≠ I ⊆ 𝒪_K, N(I) = n} ψ(I)` of `ψ.L`. -/
def dirichletCoeff (ψ : SphericalGrossenchar K) (n : ℕ) : ℂ :=
  ∑ᶠ I : Ideal (𝓞 K), if I ≠ ⊥ ∧ I.absNorm = n then idealCoeff ψ I else 0

/-- Sharp-cutoff nonlinear additive twist sum
`S_ψ(N; α) = ∑_{1 ≤ n ≤ N} a_ψ(n) exp(2π i α n^{2/3})` at exponent `β = 2 / 3`. -/
def nonlinearTwistSum (ψ : SphericalGrossenchar K) (α : ℝ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    dirichletCoeff ψ n *
      Complex.exp (((2 * Real.pi * α * (n : ℝ) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * Complex.I)

end Definitions

/-- Predicate that `1 / 2 + i t` is a critical-line zero of `f` of odd analytic multiplicity
(the explicit vanishing conjunct `f (1 / 2 + t * I) = 0` is implied by oddness of
`analyticOrderNatAt` and retained for readability). -/
def IsOddCriticalLineZero (f : ℂ → ℂ) (t : ℝ) : Prop :=
  f (1 / 2 + (t : ℂ) * Complex.I) = 0 ∧
    Odd (analyticOrderNatAt f (1 / 2 + (t : ℂ) * Complex.I))

/-- Nonlinear additive twist bound (`N^{1499/1800 + ε}`, `1499 / 1800 = 5 / 6 - 1 / 1800 < 5 / 6`)
at exponent `β = 2 / 3` for normalized spherical (unramified at infinity) Hecke Größencharaktere
`ψ : SphericalGrossenchar K` of complex cubic number fields `K` (`¬ IsTotallyReal K`,
`Module.finrank ℚ K = 3`). -/
def Claim.complexCubicHeckeNonlinearTwist : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ¬ IsTotallyReal K → Module.finrank ℚ K = 3 →
    ∀ (ψ : SphericalGrossenchar K) (α ε : ℝ), α ≠ 0 → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
        ‖nonlinearTwistSum ψ α N‖ ≤ C * (N : ℝ) ^ ((1499 : ℝ) / 1800 + ε)

/-- Infinitude of odd-order zeros on `Re(s) = 1 / 2` for `ψ.L`, across complex cubic number fields
`K` (`¬ IsTotallyReal K`, `Module.finrank ℚ K = 3`) and nontrivial normalized spherical (unramified
at infinity) Hecke Größencharaktere `ψ : SphericalGrossenchar K` (`ψ ≠ 1`). -/
def Claim.complexCubicHeckeCriticalLineOddZeros : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ¬ IsTotallyReal K → Module.finrank ℚ K = 3 →
    ∀ ψ : SphericalGrossenchar K, ψ ≠ 1 →
      {t : ℝ | 0 < t ∧ IsOddCriticalLineZero ψ.L t}.Infinite

end TruthMines.Results.ComplexCubicHeckeCriticalLineZeros
