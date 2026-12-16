Status: open

## Goal
Unconditional Lean 4 formalization of `BoundedPrimeGapAtMost 1 242` (`DHL 49 2`, advancing the published unconditional Polymath8b record `246` to `242` with zero unproved analytic hypotheses, zero `sorry`, zero `native_decide`, and only the three standard Lean axioms).

## Verified Progress
- [Lean] All 32 base and probed three-array ordinary sieve modules plus `ChebyshevTubeAlgebra`, `BackgroundSimplexPeel`, and `ActiveBackgroundTree` compile cleanly on `fork/prime-gaps-tilted-simplex-wip` (`8fb78e1de3`) and pass `verify_lean.py` and `check_submission.py` with standard axioms `[propext, Classical.choice, Quot.sound]` only.
- [Lean] `BackgroundSimplexPeel` and `ActiveBackgroundTree` establish dilated-simplex peeling of arbitrary `m`-site background factors onto 1D `conv0Pow`, exact multi-site canonical configuration pairings (`canonCfg0..4`) for symmetric Chebyshev profiles, and backward 1-site correlation tree propagation (`peel_base_none`, `peel_one_site`).
- [computation] Benchmarked C++ GMP kernel integer reduction (`fastPow2`, strict `Option` forcing, `by decide +kernel`) for `115 x 115` 3-term Chebyshev matrix convolution (`radius = 9.91e-13` at 48 kept modes), closed-form 1D numerator lower bound `P_lo = 3.95765515`, and `Ng_m = 132` `P_2` denominator enclosure giving `Rayleigh_lo = 4.000363 > 4` (`margin = +0.000359`) with zero `probe2Density` derivatives.

## Next Steps
- Finish compiling `Witness49BgCert.lean` (stashed cleanly in worktree), then implement and compile `Witness49Numerator.lean`, `Probe2RealEnclosure.lean`, `DyadicIntervalEnclosure.lean`, and `UnconditionalPrimeGap242.lean`, and unbundle weaker standalone claims per `REVIEW.md` before opening a PR.
