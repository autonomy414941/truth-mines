# Unconditional Prime Gaps: BoundedPrimeGapAtMost 1 242

## Target
Prove `BoundedPrimeGapAtMost 1 242` (`< 246`, advancing the peer-reviewed unconditional Polymath8b record `H_1 <= 246`) unconditionally in Lean 4 from the standard three Lean axioms `[propext, Classical.choice, Quot.sound]` only (`DHL 49 2` and `DHL 50 2`).

## Architecture & Verified Modules on `prime-gaps-tilted-simplex-wip` (`1dde9320dc`)
- Base unconditional Bombieri-Vinogradov, Siegel-Walfisz, Page, and Selberg sieve infrastructure: 22 modules compiled and verified.
- `TwoArrayPrimeSieve`: Unconditional two-array prime sieve (`primeSieveWeight`, `probedMajorantWeight`, `exists_multiPrime_translate_of_probed_sieve_gt`, `twoArray_S2_uniform_thresholds`) under `alpha + beta <= 2`.
- `ProbedOrdinarySieveKernels`: Exact 1-site `SmoothTruncProbe` Bromwich-Laplace kernels (`probe1Density`, `probe2Density`, `laplace2D_probe1Density`, `laplace2D_probe2Density`).
- `ProbedEulerAsymptotics`, `ProbedEulerDecoupling`, `ProbedEulerOneSite`, `ProbedEulerBromwich`: Multi-site continuum pairings, smooth B-spline exponential-simplex polynomial approximations (`order >= 1000`), uniform `O_n(1 / w_0)` cross-site prime decoupling, 1-site rational Euler factorization, and `multiSite_euler_bromwich_approx` (`<= 4` active sites).

## Remaining Steps
1. `ProbedOrdinarySieve`: Discrete-to-continuum `S_1` evaluation via `Option SmoothTruncProbe` packet algebra, elementary progression counting at total support `2 * (alpha + C_V) <= 15 / 4`, and `unconditional_dhl_of_probed_coordPoly_rayleigh`.
2. `DyadicIntervalEnclosure` & `UnconditionalPrimeGap242`: Exact dyadic interval certificate at `K = 49` (`alpha = 1.056`, `beta = 0.9436`, Rayleigh ratio `> 4`) proving `DHL 49 2` and `BoundedPrimeGapAtMost 1 242`.
