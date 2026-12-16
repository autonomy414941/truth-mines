# Unconditional Prime Gaps: BoundedPrimeGapAtMost 1 242

Status: open

## Target
Prove `BoundedPrimeGapAtMost 1 242` (`< 246`, advancing the peer-reviewed unconditional Polymath8b record `H_1 <= 246`) unconditionally in Lean 4 from the standard three Lean axioms `[propext, Classical.choice, Quot.sound]` only (`DHL 49 2` and `DHL 50 2`).

## Architecture & Verified Modules (`18733659eb`)
- Base unconditional Bombieri-Vinogradov, Siegel-Walfisz, Page, and Selberg sieve infrastructure: 22 modules compiled and verified.
- `TwoArrayPrimeSieve`: Unconditional two-array prime sieve (`primeSieveWeight`, `probedMajorantWeight`, `exists_multiPrime_translate_of_probed_sieve_gt`, `twoArray_S2_uniform_thresholds`) under `alpha + beta <= 2`.
- `ProbedOrdinarySieveKernels`: Exact 1-site `SmoothTruncProbe` Bromwich-Laplace kernels (`probe1Density`, `probe2Density`, `laplace2D_probe1Density`, `laplace2D_probe2Density`).
- `ProbedEulerAsymptotics`, `ProbedEulerDecoupling`, `ProbedEulerOneSite`, `ProbedEulerBromwich`: Multi-site continuum pairings, smooth B-spline exponential-simplex polynomial approximations, uniform `O_n(1 / w_0)` cross-site prime decoupling, 1-site rational Euler factorization, and `multiSite_euler_bromwich_approx` (`<= 4` active sites).
- `ProbedOrdinarySieveSum`, `ProbedOrdinarySieveCoupled`, `ProbedOrdinarySieveCore`, `ProbedOrdinarySieve`: Complete discrete-to-continuum `S_1` & `S_2` probed ordinary sieve assembly and symmetric `0..4`-site orbit reduction (`unconditional_dhl_of_canonical_probed_coordPoly_rayleigh`), compiled with zero warnings and standard 3 Lean axioms only.

## Remaining Steps
1. `DyadicIntervalEnclosure` & `UnconditionalPrimeGap242`: Construct smooth `j >= 9` `ProbePacket` and coordinate-symmetric polynomial profiles `(F, U)` for `K = 50` (`DHL 50 2`, `BoundedPrimeGapAtMost 1 246`) and `K = 49` (`DHL 49 2`, `BoundedPrimeGapAtMost 1 242`), verify the continuum Rayleigh inequality `> 4` in Lean 4 without `native_decide`, clean base warnings, and run full Ready gates.
