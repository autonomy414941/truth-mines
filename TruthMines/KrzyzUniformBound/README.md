# Eighth-Coefficient (`n = 8`) and Uniform All-n Upper Bounds for Krzyż's Conjecture

This directory contains a complete Lean 4 formalization of upper bounds on the Taylor coefficients of bounded nonvanishing holomorphic functions `f(z) = ∑_{n=0}^∞ a_n z^n` (`0 < |f(z)| ≤ 1`) on the open unit disk `𝔻 = Metric.ball 0 1`, featuring two headline theorems for the smallest open individual coefficient index `n = 8` alongside our coupled multi-band uniform all-`n` bound:

* **Global eighth-coefficient bound (`krzyz_eighth_coefficient_lt_nineteen_twentyfifths`)**:
  $$|a_8| = \left\|\frac{\text{iteratedDeriv } 8 \; f \; 0}{8!}\right\| < \frac{19}{25} = 0.76$$
  for **every** holomorphic `f : 𝔻 → ℂ` satisfying `f z ≠ 0` and `‖f z‖ ≤ 1`, lowering `< 85084 / 100000 = 0.85084` by `0.09084`, closing `90.83%` of the gap from `1` to `2 / e ≈ 0.7357588823`, and cutting the remaining gap to `2 / e` by `4.75×`.
* **Strict `< 2 / e` resolution outside the narrow origin-modulus window (`krzyz_eighth_coefficient_lt_two_div_exp_one_outside_window`)**:
  $$|a_8| < \frac{147}{200} = 0.735 < \frac{2}{e}$$
  whenever `‖f 0‖ ≤ exp(-27 / 8)` or `exp(-181 / 200) ≤ ‖f 0‖`.
* **Coupled multi-band uniform all-`n` bound (`krzyz_uniform_bound_multiband_exact`, `krzyz_uniform_bound_multiband_lt`)**:
  $$|a_n| \le \text{krzyzMultiBandExact} < \frac{85084}{100000} < \frac{851}{1000}$$
  for every `n ≥ 1`.

## Mathematical Overview

Jan Krzyż (1968) conjectured that `|a_n| ≤ 2 / e ≈ 0.7357588823` for every `n ≥ 1`. Fixed indices are settled through `n = 7` (`n ≤ 5` classical; `n = 6` Wikström, `arXiv:2610.15206v2`; `n = 7` Xie, `arXiv:2611.00397v1`, certificates `doi:10.5281/zenodo.23816750`), while every individual index `n ≥ 8` and the uniform all-`n` problem remain open (structural and local results appear in MacDonald `arXiv:2605.08411v2` and `arXiv:2611.05363v2`, Instanes–Llinares–Vukotić `arXiv:2610.23817v2`, and Stupin–Sheretov `arXiv:2611.39854v1`). Uniform all-`n` bounds in the literature stood at Horowitz (1978, `≈ 0.9998772379`), Ermers (1990, `4/5 + (4/π) sin(π/20) ≈ 0.9991785470`), and our single-cutoff and coupled multi-band formalizations (`PALOMAR-2026-12-03-000074` v1, `hexagon:2612.00913v1`).

### Eighth-Coefficient Proof Architecture (`n = 8`)

Writing `f(z) = ζ exp(-p(z))` (`|ζ| = 1`, `p(0) = t > 0`, `Re p > 0`) and rotating `z ↦ ξ z` (`ξ = exp(-i arg(a_8(exp(-p))) / 8)`) aligns `|a_8(f)| = Re [z^8] exp(-p_rot(z))` without altering `t = -log |f(0)|`:

1. **Small logarithmic mass (`0 < t ≤ 33 / 50`) via F. Wiener's eighth-root averaging (`EighthWienerAndLaguerre.lean`)**: averaging `f` across the eighth roots of unity `η^j` (`η = exp(π i / 4)`), applying `dslope` eight times to `(h(z) - a_0) / (1 - conj(a_0) h(z))`, and comparing mod `O(|z|^9)` proves `|a_8(f)| ≤ 1 - |f(0)|^2 ≤ 1 - e^{-33 / 25} < 147 / 200 < 2 / e`.
2. **Degree-8 Cayley–Laguerre truncation (`EighthWienerAndLaguerre.lean`)**: under the Cayley–Schwarz self-map `ω(z) = (p_rot(z) - t) / (p_rot(z) + t)` (`ω(0) = 0`, `|ω(z)| < 1`), `-p_rot(z) = -t (1 + ω(z)) / (1 - ω(z))`, giving the exact response formula `|a_8(f)| = φ_c(t) = e^{-t} ∑_{k=1}^8 p_k(t) c_k` where `c_k = Re [z^8] ω(z)^k`.
3. **Bidisk Harmonic Sum-of-Squares Master Inequality (`EighthBidiskSubordination.lean`)**: for any `(M + 1) × (B + 1) × R` real tensor `A`, expanding `∑_{r=0}^{R-1} |∑_{m,b} A_{m,b,r} e^{i(8 m θ + b α)}|^2 ≥ 0` on `𝕋²` constructs a holomorphic polynomial `P_θ(w)` on `ℂ` bounded in real part by `bidiskMajorant M B R γ A` on `|w| = 1`, hence on `|w| ≤ 1` by the maximum modulus principle applied to `exp(P_θ(w))`; substituting `w = ω(r e^{i θ})` (`0 < r < 1`) annihilates every allowed mode (`8 allowM + allowB ≥ 1`) via Cauchy's theorem because `ω(0) = 0`.
4. **76-node 1D-Kronecker integer SOS schedule and Rolle quadratic interpolation (`BidiskSosChecker.lean`, `*Certificates.lean`, `EighthCertificateChain.lean`)**: packing signed tensor vectors in Kronecker base `2^{44}` verifies each dot product via a single `Nat.mul`, certifying `< 19 / 25` on `[33 / 50, 141 / 20]` (`max = 0.75976506`, within `0.0012` of the theoretical 2D Bidisk SOS optimum `≈ 0.7585`), `< 147 / 200` on `[33 / 50, 181 / 200]` and `[27 / 8, 141 / 20]`, and `< 147 / 200` on `[141 / 20, ∞)` via `antitone_B0Sq`.

### Uniform All-`n` Proof Architecture

1. **Coupled inner-crossing cancellation (`CoupledMultiBandOscillation.lean`)**: cancels inner `atomicSlope = n` crossing endpoint sines into `oscPsi(Δ_{sub,j})`, halving the base-band boundary penalty from `4 M₀` to `2 M₀` per atom interval.
2. **Multi-band slope-layer Fubini + Abel subgradient reduction (`CoupledMultiBandOscillation.lean`, `CoupledNumericBound.lean`)**: telescopes `K = 10` higher slope layers and encloses the concave square-root profile rationally at `x₀ = 29753 / 40000`.

## Module Structure

1. `Defs.lean`, `LogRepresentation.lean`, `CaratheodoryToeplitz.lean`, `AtomicBoundaryIntegral.lean`, `SlopeDistribution.lean`: Herglotz–atomic and slope-distribution foundations for all `n ≥ 1`.
2. `OscillatoryBounds.lean`, `NumericBound.lean`, `CoupledMultiBandOscillation.lean`, `CoupledNumericBound.lean`: single-band (`< 86587 / 100000`) and coupled 11-band (`< 85084 / 100000`) uniform all-`n` bounds.
3. `BidiskSosChecker.lean`: Mathlib-free 1D-Kronecker integer kernel checker (`checkBidiskNode`, `checkIntervalChain`, `checkTailB0At2820`).
4. `LowerFlankCertificates.lean`, `AscendingPeakCertificates.lean`, `DescendingPeakCertificates.lean`, `UpperMassCertificates.lean`, `EighthCertificateChain.lean`: 76 kernel-verified Bidisk SOS node certificates and subinterval chains across `[33 / 50, 141 / 20]`.
5. `EighthWienerAndLaguerre.lean`: F. Wiener's inequality (`|a_8| ≤ 1 - |f(0)|^2`), `147 / 200 < 2 / e`, Cayley–Laguerre composition identity, `antitone_B0Sq`, `antitone_B2Sq`, and Rolle quadratic interpolation (`quad_interp_upper_bound`).
6. `EighthBidiskSubordination.lean`: Kronecker dot-product soundness, Bidisk Harmonic SOS Master Inequality, Rank-1 `L²` subordination, certificate chain soundness, and main `n = 8` theorems.
7. `KrzyzUniformBound.lean` and `Questions.lean`: top-level exports and `#frontier` declarations.

## Verification

```bash
lake build TruthMines.KrzyzUniformBound.Questions
check-lean-claim --standalone TruthMines/KrzyzUniformBound/EighthBidiskSubordination.lean TruthMines/KrzyzUniformBound/Questions.lean
python3 -E -B tools/check_submission.py --diff main --run-verifiers
```
