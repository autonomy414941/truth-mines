# Uniform All-n Coefficient Upper Bound for Krzyż's Conjecture

This directory contains a complete Lean 4 formalization of a uniform upper bound on the Taylor coefficients of bounded nonvanishing holomorphic functions on the open unit disk:

$$|a_n| \le \text{krzyzMultiBandExact} < \frac{85084}{100000} < \frac{851}{1000}$$

for every `n ≥ 1` (including the first open fixed index `n = 8`, `krzyz_eighth_coefficient_bound_lt`) and every holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`.

## Mathematical Overview

Jan Krzyż (1968) conjectured that `|a_n| ≤ 2 / e ≈ 0.7357588823` for every `n ≥ 1`. Fixed indices are settled through `n = 7` (`n ≤ 5` classical; `n = 6` Wikström, `arXiv:2610.15206v2`; `n = 7` Xie, `arXiv:2611.00397v1`, certificates `doi:10.5281/zenodo.23816750`), while every individual index `n ≥ 8` and the uniform all-`n` problem remain open (structural and local results appear in MacDonald `arXiv:2605.08411v2` and `arXiv:2611.05363v2`, Instanes–Llinares–Vukotić `arXiv:2610.23817v2`, and Stupin–Sheretov `arXiv:2611.39854v1`). Uniform all-`n` bounds in the literature stood at Horowitz (1978, `≈ 0.9998772379`), Ermers (1990, `4/5 + (4/π) sin(π/20) ≈ 0.9991785470`), and our earlier single-cutoff formalization `krzyzBoundExact ≈ 0.8658611630 < 86587 / 100000` (registered in the Palomar Registry as `PALOMAR-2026-12-03-000074` v1).

The coupled multi-band bound `krzyzMultiBandExact ≈ 0.8508332193 < 85084 / 100000` strictly sharpens `krzyzBoundExact` (`krzyzMultiBandExact_lt_krzyzBoundExact`), improves the margin `1 - C` over Ermers (1990) by `181.59×`, and closes `56.45%` of the gap from `1` to `2 / e` without computer-assisted branch-and-bound search, using two analytic upgrades on each inter-atom arc `atomOpen cfg j`:

1. **Coupled inner-crossing cancellation (`CoupledMultiBandOscillation.lean`)**: keeping the inner `atomicSlope = n` crossing endpoint sines `sin g(c_{L,j})` and `-sin g(c_{R,j})` explicit on the base band `(0, M₀)` (with `c_{L,j} = c_{R,j}` taken at the unique slope minimizer whenever `min atomicSlope ≥ n`) cancels them into `sin g(c_{L,j}) - sin g(c_{R,j}) ≤ oscPsi(Δ_{sub,j})`, halving the base-band boundary penalty from `4 M₀` to `2 M₀` per atom interval and coupling directly with the sublevel interval `(c_{L,j}, c_{R,j})` via `((1 + τ₀) oscH(Δ_{sub,j}) - τ₀ Δ_{sub,j}) / n`.
2. **Multi-band slope-layer Fubini + Abel subgradient reduction (`CoupledMultiBandOscillation.lean`, `CoupledNumericBound.lean`)**: telescoping `min(1, M_K g')` across `K = 10` higher slope layers (`s = (7/2, 13/4, 3, 14/5, 13/5, 12/5, 11/5, 2, 9/5, 31/20, 27/20)`) and applying an `oscH` convexity subgradient inequality with Abel summation reduces the `(K + 1)`-variable layer program to the extremal square-root profile `I(s_k²) ≥ s_k I(1)`, enclosed rationally via a concave tangent-line certificate at `x₀ = 29753 / 40000`.

## Module Structure

1. `Defs.lean`: shared definitions of `AtomicConfig`, `atomicHerglotz`, `atomicInner`, `atomicPhase`, `atomicSlope`, `krzyzBoundExact`, and `krzyzBoundRat`.
2. `LogRepresentation.lean`: holomorphic logarithm representation `f = ζ exp(-p)` with `|ζ| = 1`, `Re p > 0`, and `Im p(0) = 0` on `Metric.ball 0 1` (for nonconstant `f`).
3. `CaratheodoryToeplitz.lean`: Carathéodory–Toeplitz reduction of radially rescaled `exp(-p(ρ z))` to `N`-atomic singular inner functions (`1 ≤ N ≤ n`) dominating `|a_n|`.
4. `AtomicBoundaryIntegral.lean`: radial `L¹` convergence (`r → 1⁻`) of `atomicInner` to `exp(i · atomicPhase)` on `∂𝔻`.
5. `SlopeDistribution.lean`: strict convexity of `atomicSlope`, level crossings, cotangent–Cauchy–Schwarz, and `I(γ) ≥ I(1) √γ`.
6. `OscillatoryBounds.lean` and `NumericBound.lean`: original single-cutoff (`γ = 100 / 9`) bound `krzyzBoundExact < 86587 / 100000`.
7. `CoupledMultiBandOscillation.lean`: coupled inner-crossing + `K`-band Fubini oscillation lower bound, Abel-summation subgradient reduction, and concave tangent-line inequality.
8. `CoupledNumericBound.lean`: 11-cutoff rational schedule validation, degree-9/8/6 alternating trigonometric enclosures, and proofs of `0 ≤ krzyzMultiBandExact`, `krzyzMultiBandExact < 85084 / 100000`, `krzyzMultiBandExact < 851 / 1000`, and `krzyzMultiBandExact < krzyzBoundExact`.
9. `KrzyzUniformBound.lean` and `Questions.lean`: top-level theorems (`krzyz_uniform_bound_multiband_exact`, `krzyz_uniform_bound_multiband_lt`, `krzyz_uniform_bound_lt_three_digit`, `krzyz_eighth_coefficient_bound_lt`, plus backward-compatible `krzyz_uniform_bound_*`) and `#frontier` declarations.

## Verification

Build and audit all eleven modules from the repository root:

```bash
lake build TruthMines.KrzyzUniformBound.Questions
python3 tools/verify_lean.py --compiled --allow-no-theorems --json TruthMines/KrzyzUniformBound/*.lean
python3 -O -B experiments/krzyz-uniform-bound/verify_krzyz_bound.py
python3 -O -B -m unittest discover -s experiments/krzyz-uniform-bound -v
```
