# Unconditional Prime Gaps: BoundedPrimeGapAtMost 1 242

Status: open

## Target
Prove `BoundedPrimeGapAtMost 1 242` (`< 246`, advancing the peer-reviewed unconditional Polymath8b record `H_1 <= 246`) and `BoundedPrimeGapAtMost 1 246` unconditionally in Lean 4 from the standard three Lean axioms `[propext, Classical.choice, Quot.sound]` only (`DHL 49 2` and `DHL 50 2`).

## Verified Progress
- `[Lean]` Base unconditional Bombieri-Vinogradov, Siegel-Walfisz, Page, and Selberg sieve modules (22 modules) plus `TwoArrayPrimeSieve`, `ProbedOrdinarySieveKernels`, `ProbedEulerAsymptotics`, `ProbedEulerDecoupling`, `ProbedEulerOneSite`, `ProbedEulerBromwich`, `ProbedOrdinarySieveSum`, `ProbedOrdinarySieveCoupled`, `ProbedOrdinarySieveCore`, and `ProbedOrdinarySieve` (32 modules total, branch `prime-gaps-tilted-simplex-wip` commit `18733659eb`) are compiled and verified (`verify_lean.py` PASS, `check_submission.py` PASS, zero `sorry`, zero `native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]` only).
- `[Lean]` Established `unconditional_dhl_of_canonical_probed_coordPoly_rayleigh`, reducing unconditional `DHL (k + 1) (m_target + 1)` under `alpha + beta <= 2` and `2 * alpha + 2 * C_V <= 15 / 4` to the low-dimensional canonical `0..4`-site continuum Rayleigh inequality.
- `[computation]` Verified smooth `j >= 9` `SmoothTruncProbe` witnesses for `K = 49` at `alpha = 1.056`, `beta = 0.944` (`alpha + beta = 2`): both a 5-band regularized Beta `I_{8, 16}` packet (`4 * P / D = 4.004694 > 4`, `2 * alpha + 2 * C_V = 3.696 <= 15 / 4`) and an ultra-compact `numL = 1, numH = 1` single-probe packet (`j in 9..19`, `cutoff_L = 0.768`, `cutoff_H = 0.384`, `2 * alpha + 2 * C_V = 3.648 <= 15 / 4`, `4 * P / D = 4.002089 > 4`).
- `[computation]` Verified Chebyshev-tube polynomial convolution enclosure at `D_keep = 84` encloses the 49-fold simplex background density `R_49` to relative error `1.52e-6` (`+/- 9.17e-9`), three orders of magnitude tighter than the `+1.17e-3` Rayleigh margin.

## Next Steps
1. Formalize the Chebyshev-tube interval enclosure and `numL = 1, numH = 1` (`K = 49`) rational/dyadic certificate in `DyadicIntervalEnclosure.lean` and `UnconditionalPrimeGap242.lean` (`DHL 49 2`, `BoundedPrimeGapAtMost 1 242`, `DHL 50 2`, `BoundedPrimeGapAtMost 1 246`), clean minor warnings in 3 base modules, and run full Ready gates + `check_prior_art.py`.
