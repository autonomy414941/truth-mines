# Uniform all-`n` coefficient bound for Krzyż's conjecture

This directory contains a complete Lean 4 formalization of a uniform upper bound on the Taylor coefficients of bounded nonvanishing holomorphic functions on the open unit disk:

$$|a_n| \le \frac{10}{13}\left(1 - \frac{1}{\pi}\arccos\frac{10}{13}\right) + \frac{\sqrt{69}}{13\pi} + \frac{18}{91\pi} < \frac{86587}{100000}$$

for every `n ≥ 1` and every holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1` on `Metric.ball 0 1`.

## Background and standing record

Jan Krzyż (1968) conjectured that `|a_n| ≤ 2 / e ≈ 0.7357588823` for every `n ≥ 1`, with equality at rotations of `exp(-(1 + z^n)/(1 - z^n))`. Individual indices were proved classically for `n ≤ 5` and recently for `n = 6` (Wikström, `arXiv:2610.15206`) and `n = 7` (Xie, `arXiv:2611.00397`; independently verified in Wikström `arXiv:2610.15206v2`).

For uniform upper bounds holding simultaneously for all `n ≥ 1`, Horowitz (*Israel J. Math.* 30, 1978, pp. 285-291) proved `1 - 1/(3π) + (4/π) sin(1/12) ≈ 0.9998772379`, and R. J. P. M. Ermers (Ph.D. thesis, Catholic University of Nijmegen, 1990) proved `4/5 + (4/π) sin(π/20) ≈ 0.9991785470`. S. L. Krushkal published claimed full proofs in *Journal of Mathematical Sciences* (2022, 2023). Wikström (`arXiv:2610.15206v2`) explicitly states that Krushkal's proofs are not generally accepted, and Instanes, Llinares, and Vukotić (`arXiv:2610.23817`) treat the conjecture as open and cite Horowitz (1978) and Ermers (1990) as the standing uniform all-`n` bounds.

The proved constant `krzyzBoundExact ≈ 0.8658611630 < 86587 / 100000` improves the margin `1 - C` over Ermers (1990) by a factor of `163.29` and closes `50.76%` of the gap from `1` to `2 / e`. The proof uses no computer-assisted search and depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Proof structure

1. `Defs.lean`: shared definitions of `AtomicConfig`, `atomicHerglotz`, `atomicInner`, `atomicPhase`, `atomicSlope`, `krzyzBoundExact`, and `krzyzBoundRat`.
2. `LogRepresentation.lean`: shows that every bounded nonvanishing holomorphic function on `Metric.ball 0 1` is either constant (giving `iteratedDeriv n f 0 = 0` for `n ≥ 1`) or factors as `ζ * exp(-p z)` with `‖ζ‖ = 1`, `(p 0).im = 0`, and `(p z).re > 0`.
3. `CaratheodoryToeplitz.lean`: builds the `(n + 1) × (n + 1)` Hermitian Toeplitz matrix from the `n + 1` Taylor coefficients of orders `0` through `n` of `p(ρ z)` and subtracts its minimum eigenvalue `lamMin > 0`. If the residual matrix has rank `0`, then `iteratedDeriv n (exp(-p(ρ z))) 0 = 0`. Otherwise the residual matrix has rank `1 ≤ N ≤ n`, a unitary shift on `EuclideanSpace ℂ (Fin N)` extracts `N` distinct atoms on the circle, and Leibniz induction up to order `n` yields `|a_n(f_ρ)| ≤ |a_n(atomicInner cfg)|`.
4. `AtomicBoundaryIntegral.lean`: applies Cauchy's integral formula on circles `|z| = r_k → 1⁻` with dominated convergence and `2π`-periodicity to represent `|a_n(atomicInner cfg)|` as `(1 / (2π)) ∫ cos(atomicPhase cfg θ - n θ - θ₀) dθ` on `[cfg.firstAngle, cfg.firstAngle + 2π]`, then takes `ρ → 1⁻` in `krzyz_reduction_to_atomic_cos_integral`.
5. `SlopeDistribution.lean`: proves strict convexity of `atomicSlope` on each atom-free arc, the cotangent-Cauchy-Schwarz inequality (`cotangent_cauchy_schwarz`, shifting the periodic circle to avoid wrap-around arcs), continuity of `slopeTail`, and the layer-cake inequality `I(γ) ≥ I(1) √γ` (`slopeCumul_ge_sqrt`).
6. `OscillatoryBounds.lean`: bounds the oscillation loss on `{φ' < n}` by the fundamental theorem of calculus and Jensen over `N ≤ n` pieces, bounds the oscillation loss on `{φ' > n}` by compact-rectangle Fubini and Jensen in `θ` coordinates over `2N ≤ 2n` monotone pieces, and maximizes the combined bound over `x = I(1) ∈ [0, 1]` at `γ = 100 / 9`.
7. `NumericBound.lean`: proves `0 ≤ krzyzBoundExact`, `1 / 2 + 1 / π ≤ krzyzBoundExact` (`half_add_inv_pi_le_krzyzBoundExact`), and `krzyzBoundExact < 86587 / 100000` (`krzyzBoundExact_lt_rat`) using `Real.pi_gt_d6`, the 6th-order alternating cosine Taylor lower bound `cos(69315 / 100000) > 10 / 13`, the 4th-order alternating cosine Taylor upper bound `cos(7 / 10) < 10 / 13`, and `8 < √69 < 830663 / 100000`.
8. `KrzyzUniformBound.lean` and `Questions.lean`: assemble `krzyz_uniform_bound_exact`, `krzyz_uniform_bound_lt`, `krzyz_uniform_bound`, and the `#frontier` declarations.

## Verification

Build and audit all nine modules from the repository root:

```bash
lake build TruthMines.KrzyzUniformBound.Questions
python3 tools/verify_lean.py --compiled --allow-no-theorems --json TruthMines/KrzyzUniformBound/*.lean
python3 -O -B experiments/krzyz-uniform-bound/verify_krzyz_bound.py
python3 -O -B -m unittest discover -s experiments/krzyz-uniform-bound -v
```
