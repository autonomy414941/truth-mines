import TruthMines.Frontier
import TruthMines.JacobiCubePartialSums.Main

/-!
# Named questions for the real zeros of the partial sums of Jacobi's cube identity

A. Vishnyakova conjectured (AIM workshop on stability, hyperbolicity and zero localization of
functions, 2011; AimPL Conjecture 8.1) that
`p_n(z) = ∑_{k=0}^n (-1)^k (2k+1) z^{k(k+1)}` has no real zeros for even `n` and exactly two real
zeros for odd `n`. The workshop report records a proof of the even case and calls the odd case
still open. This module registers the results of
`experiments/jacobi-cube-partial-sums/README.md`, all proved here for `p_n` as a real polynomial
with `Polynomial.roots` (zeros counted with multiplicity):

* `VishnyakovaJacobiCubeConjecture`: for even `n`, `p_n` has no real zeros; for odd `n`, its real
  zeros are exactly `±ζ_n` with `0 < ζ_n < 1`, both simple;
* `JacobiCubePartialSumPositiveZeros`: the positive zeros satisfy
  `(2n+1) ζ_n^{2n} ≤ 2n - 1`, `ζ_1^2 = 1/3`, `ζ_n < ζ_{n+2}`, and `ζ_n → 1`.
-/

set_option autoImplicit false

namespace TruthMines.JacobiCubePartialSums

open Polynomial Filter Topology

/-- **Vishnyakova's conjecture on the partial sums of Jacobi's cube identity (AimPL Conjecture
8.1)**: the real polynomial `p_n(z) = ∑_{k=0}^n (-1)^k (2k+1) z^{k(k+1)}` has no real zeros when
`n` is even, and when `n` is odd its real zeros, counted with multiplicity, are exactly `ζ` and
`-ζ` for some `0 < ζ < 1`. -/
@[open_question, search_keys "Vishnyakova" "Jacobi cube identity" "Jacobi triple product"
  "partial sums" "real zeros" "AimPL Conjecture 8.1" "hyperbolic polynomials"]
def VishnyakovaJacobiCubeConjecture : Prop :=
  ∀ n : ℕ, (Even n → (jacobiCubePartialSum n).roots = 0) ∧
    (Odd n → ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ (jacobiCubePartialSum n).roots = {ζ, -ζ})

theorem vishnyakovaJacobiCubeConjecture_proved : VishnyakovaJacobiCubeConjecture := by
  intro n
  refine ⟨jacobiCubePartialSum_roots_of_even, fun hn => ?_⟩
  obtain ⟨ζ, h0, h1, hr, -⟩ := jacobiCubePartialSum_roots_of_odd hn
  exact ⟨ζ, h0, h1, hr⟩

/-- **The positive zeros of the odd partial sums**: there is a sequence `ζ_n` such that for odd
`n` the real zeros of `p_n` are exactly the simple zeros `±ζ_n` with `0 < ζ_n < 1`, and
`(2n+1) ζ_n^{2n} ≤ 2n - 1`, `ζ_n < ζ_{n+2}`, `ζ_1^2 = 1/3`, and `ζ_{2j+1} → 1`. -/
@[open_question, search_keys "Vishnyakova" "Jacobi cube identity" "partial sums" "real zeros"
  "zero monotonicity"]
def JacobiCubePartialSumPositiveZeros : Prop :=
  ∃ ζ : ℕ → ℝ, (∀ n, Odd n → 0 < ζ n ∧ ζ n < 1 ∧ (jacobiCubePartialSum n).roots = {ζ n, -ζ n} ∧
      (2 * n + 1) * ζ n ^ (2 * n) ≤ 2 * n - 1 ∧ ζ n < ζ (n + 2)) ∧
    ζ 1 ^ 2 = 1 / 3 ∧ Tendsto (fun j => ζ (2 * j + 1)) atTop (𝓝 1)

theorem jacobiCubePartialSumPositiveZeros_proved : JacobiCubePartialSumPositiveZeros :=
  exists_positive_zeros

end TruthMines.JacobiCubePartialSums
