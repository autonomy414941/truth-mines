# Simkin's Question on the Space of Queenons (`Γ = Γ'`)

This package resolves the question posed by Michael Simkin in *The number of `n`-queens configurations*, *Advances in Mathematics* **427** (2023), 109127 ([`arXiv:2107.13460v3`](https://arxiv.org/abs/2107.13460), Section 2.1, Definitions 2.1–2.4 and **Remark 2.7**, p. 6):

```lean
def Claim.queenons_eq_subUniformPermutons : Prop :=
  Queenons = SubUniformPermutons
```

proved unconditionally in `Solution.lean` as `public theorem queenons_eq_subUniformPermutons`.

## Background and Exact Mathematical Delta

On the continuum chessboard `BoardSquare = [-1/2, 1/2]²` equipped with the weak topology on Borel probability measures (`ProbabilityMeasure BoardSquare`):

- A **permuton** (`IsPermuton`, Definition 2.1) is a Borel probability measure assigning mass `b - a` to `[a, b] × [-1/2, 1/2]` and `[-1/2, 1/2] × [a, b]` for all `-1/2 ≤ a ≤ b ≤ 1/2`.
- An **`N`-step permuton** (`IsNStepPermuton`, Definition 2.1) is a permuton (`N ≥ 1`) with constant Radon–Nikodym density with respect to two-dimensional Lebesgue measure on every open cell `σ_{i, j}^N` (Section 1.3, p. 4).
- A measure has **sub-uniform diagonal marginals** (`HasSubUniformDiagonals`, Definition 2.3) if both `(x, y) ↦ y - x` and `(x, y) ↦ x + y` assign mass at most `b - a` to `[a, b]` for all `-1 ≤ a ≤ b ≤ 1`.
- **Step queenons** (`StepQueenons`, `Γ̃`, Definition 2.4) are step permutons with sub-uniform diagonal marginals, and **queenons** (`Queenons`, `Γ = closure StepQueenons`, Definition 2.4) form their weak closure.
- `SubUniformPermutons` (`Γ'`, Remark 2.7) is the set of *all* permutons on `[-1/2, 1/2]²` with sub-uniform diagonal marginals.

In Remark 2.7, Simkin wrote that he did not know whether `Γ = Γ'`, specifically when `γ ∈ Γ'` is not absolutely continuous with respect to two-dimensional Lebesgue measure. Combined with Simkin's Observation 2.5 and Theorem 2.11 (which identify `Γ` with the set of weak limits of empirical measures of `n`-queens configurations), `Γ = Γ'` establishes that the weak limits of `n`-queens configurations are intrinsically characterized by uniform coordinate marginals and sub-uniform diagonal marginals alone, with no additional obstruction for singular measures.

### Attribution of Known Ingredients vs. New Content

- **`Γ ⊆ Γ'` (`BoardMeasure.lean`):** Follows from weak closedness of `Γ'` via the Portmanteau theorem on closed strips and open `(a - δ, b + δ)` thickenings (Simkin, Observation 2.6).
- **Absolutely continuous case and slack discretization:** Simkin noted in Remark 2.7 that `γ ∈ Γ` holds when `γ ∈ Γ'` is absolutely continuous with respect to Lebesgue measure (analogously to Lemma 3.5), introduced the `3 × 3` slack step queenon `κ` with matrix `[[0.9, 1.2, 0.9], [1.2, 0.6, 1.2], [0.9, 1.2, 0.9]]` and diagonal densities `≤ 4/5` in Observation 3.8 (p. 17), and observed in Remark 3.10 that `N`-grid cell averaging directly produces an `N`-step queenon once the density is continuous with diagonal slack. Likewise, the weak-closure verification in `certificates/n-queens-constant/README.md` (lines 52–63) uses periodic smoothing and equal-cell averaging for bounded `L^∞` densities (`‖g‖_∞ < ∞`), which does not apply to singular measures.
- **New ingredient (`SmoothDensity.lean`, `GridDiscretization.lean`):** The general inclusion `Γ' ⊆ Γ` for arbitrary (possibly singular) `μ ∈ Γ'`. For `0 < ε ≤ 1 / 100` and `λ = 1 - ε`, we inset `μ` by `λ`, convolve against the uniform box kernel on `[-ε/2, ε/2]²`, and restore exact uniform coordinate marginals on `[-1/2, 1/2]²` via the nonnegative product boundary profile `1 - ψ_ε(x) ψ_ε(y)`:
  `g_ε(x, y) = (1 - ψ_ε(x) ψ_ε(y)) + ((1 - ε)² / ε²) μ(boxSet ε x y)`.
  Uniform coordinate marginals of `μ` alone make `g_ε` Lipschitz on `[-1/2, 1/2]²` with constant `3 / ε²`, preserve unit row and column marginals identically, and bound both diagonal strip integrals by `((1 - ε) + 2ε)(b - a) = (1 + ε)(b - a)` via `1 - ψ_ε(x) ψ_ε(y) ≤ (1 - ψ_ε(x)) + (1 - ψ_ε(y))`. Mixing `(1 - 6ε) g_ε + 6ε κ` yields diagonal factor `(1 - 6ε)(1 + ε) + 6ε (4/5) = 1 - ε/5 - 6ε²`, and averaging over a `3m × 3m` grid with `m = ⌈20 / ε³⌉ + 1` keeps `κ` exact on refined `3m`-cells while bounding the uniform grid error by `ε / 10`, giving genuine `(3m)`-step queenons converging weakly to `μ` along `ε_n = 1 / (n + 100)`.

### Non-Vacuity of the Singular Regime

`Γ'` contains genuinely singular measures—for instance, the continuum limit `μ_mod` of Pólya's modular `n`-queens configurations (`n ≡ ±1 (mod 6)`), defined as the pushforward of `1`-D Lebesgue measure on `x ∈ [-1/2, 1/2]` under `x ↦ (x, 2x + 1/2)` on `[-1/2, 0)` and `x ↦ (x, 2x - 1/2)` on `[0, 1/2]`. It is supported on two line segments of two-dimensional Lebesgue measure `0`, has exact uniform `x`- and `y`-marginals (`1/2 + 1/2 = 1`), pushforward `x + y` density at most `1/3 + 1/3 = 2/3 ≤ 1`, and pushforward `y - x` density `1 ≤ 1` on `[-1/2, 1/2]` and `0` elsewhere.

## Module Structure

- `Statement.lean`: Formal definitions of `BoardInterval`, `BoardSquare`, `boardLebesgue`, `gridCell`, `IsPermuton`, `IsNStepPermuton`, `IsStepPermuton`, `HasSubUniformDiagonals`, `StepQueenons`, `Queenons`, `SubUniformPermutons`, and `Claim.queenons_eq_subUniformPermutons`.
- `BoardMeasure.lean`: Weak closedness `Queenons ⊆ SubUniformPermutons`, `boardLebesgue` Fubini bridge, general `N`-step permuton constructor `isNStepPermuton_stepDensity`, and Simkin's `3`-step slack density `kappaDensity`.
- `SmoothDensity.lean`: Box-smoothed boundary-restored density `gDensity`, Lipschitz regularity, exact unit coordinate marginals, `(1 + ε)(b - a)` diagonal strip bounds, and test-function oscillation bounds.
- `GridDiscretization.lean`: `(1 - 6ε) g_ε + 6ε κ` mixing, `3m × 3m` grid cell averaging, `StepQueenons` membership, and weak convergence `SubUniformPermutons ⊆ Queenons`.
- `Solution.lean`: Combines both inclusions to prove `public theorem queenons_eq_subUniformPermutons : Claim.queenons_eq_subUniformPermutons`.
