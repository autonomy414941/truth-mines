# three-dim-kreiss-constant

Status: open

## Summary
Settling the exact three-dimensional arbitrary-norm Kreiss matrix constant $C(3) = 27/4 = 6.75$ (and norm-specific constant $C_{\|\cdot\|}(E) = 27/4$ on every $3$-dimensional complex normed space $E$), strictly improving Spijker's (*BIT* 31, 1991, 551-555) standing bound $C(3) \le 3e \approx 8.154845$.

## Verified Progress
- **[Lean]** All 6 Lean 4 modules in `TruthMines/ArbitraryNormCubicKreiss/` (`Defs.lean`, `SecondPower.lean`, `NilpotentLowerBounds.lean`, `LargeU.lean`, `CubicSharpBanach.lean`, `Main.lean`) plus `README.md` are complete, compiled (`lake build TruthMines.ArbitraryNormCubicKreiss.Main`, zero warnings/errors), and `[PASS]`-audited via `tools/verify_lean.py --compiled --require-compiled`.
- **[computation + argument]** Completed, verified, committed (`${HEAD_SHA}`), and pushed to `three-dim-kreiss-constant` the dual computational proof certificate family `certificates/three-dim-kreiss-constant/` (`grid.json`, `verify.cpp`, `verify_rational.py`, `manifest.toml`, `README.md`):
  - `verify.cpp` (C++20 hardware `FE_UPWARD` outward rounding, inline-asm barriers, thread-local FPU rounding self-tests, zero `libm` transcendentals, first-order 2-variable complex Taylor models `TM1` with uniform $k$-band leaf enclosures and universal whole-plane `min_gap_lo`): **PASSED** all 6 exhaustive domain parts covering $k \ge 3$, $0 < u < 28$ (`exterior`: 45 bands; `compact-a`: 10 bands, 835,072 nodes; `compact-b`: 12 bands, 1,810,826 nodes; `compact-c`: 12 bands, 1,685,088 nodes; `compact-d`: 8 bands, 1,275,520 nodes; `compact-e`: 7 bands, 897,697 nodes) plus all negative `--tamper-*` controls.
  - `verify_rational.py` (pure Python 3.12 `fractions.Fraction` + `math.isqrt`, zero floating-point math, zero `assert` statements): **PASSED** (`deep_cells=2610 max_deep=6.5199 benchmarks=42 max_bench=4.9535 target=27/4`) plus all 5 negative tamper controls.
  - `tools/verify_certificates.py --manifest-only`, `tools/lean_targets.py --base upstream/main`, and `tools/check_submission.py --diff upstream/main` (`0 error(s), 0 warning(s)`) all **PASSED**.

## Next Concrete Steps
1. Run `python3 -E -B -O tools/verify_certificates.py certificates/three-dim-kreiss-constant --tier all` and `tools/check_prior_art.py --markdown` on the committed branch `three-dim-kreiss-constant` (`${HEAD_SHA}`).
2. Open the Ready PR against `main`.
