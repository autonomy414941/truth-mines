# three-dim-kreiss-constant

Status: open

## Summary
Settling the exact three-dimensional arbitrary-norm Kreiss matrix constant $C(3) = 27/4 = 6.75$ (and norm-specific constant $C_{\|\cdot\|}(E) = 27/4$ on every $3$-dimensional complex normed space $E$), strictly improving Spijker's (*BIT* 31, 1991, 551-555) standing bound $C(3) \le 3e \approx 8.154845$.

## Verified Progress
- **[Lean]** All 6 Lean 4 modules in `TruthMines/ArbitraryNormCubicKreiss/` (`Defs.lean`, `SecondPower.lean`, `NilpotentLowerBounds.lean`, `LargeU.lean`, `CubicSharpBanach.lean`, `Main.lean`) plus `README.md` are complete, compiled (`lake build TruthMines.ArbitraryNormCubicKreiss.Main` zero warnings/errors), audited via `tools/verify_lean.py --compiled --require-compiled` (`[PASS]` on all 6 modules, standard axioms `[propext, Classical.choice, Quot.sound]` only), and pushed to `three-dim-kreiss-constant`:
  - `CubicSharpBanach.lean`: formalizes `BoundedCubicResolventCoverHolds`, root permutation and `ConjSpace` WLOG reduction (`a = \rho`, `c.im \le 0`, `\|\rho - b\| \le \|\rho - c\|`), boundary continuity (`\rho = 1` via rational interior limit `\rho_n < 1`, `\rho = 0` via `A^3 = 0`), Cayley-Hamilton specialization (`IsAnnihilatedByCubic.of_finrank_eq_three`), and `normKreissMultiplier_eq_twentySeven_div_four_of_finrank_eq_three`.
  - `Main.lean`: proves `arbitraryNormKreissConstant_three` ($C(3) = 27/4$) and `arbitraryNormKreissConstant_three_lt_spijker` ($C(3) < 3 \exp 1$).
- **[argument + computation]** Completed first-principles mathematical soundness audit of the bounded-regime cover ($k \ge 3$, $0 < u = k(1 - \rho)/\rho < 28$):
  - Closed the unbounded-damping exterior region ($\min(v_b, v_c) \ge 6.5$, $d_c \ge 14$, $k \ge 7$) via a 5-subcase closed-form analytic bound (`DeepInterior`, global maximum $5.9047 \le 6.75$ across all $45 \times 58 = 2,610$ `(k_band, u_band)` pairs), and verified `T3` ($d_b, d_{bc} \ge 4.75, d_c \ge 14$) on $[0, 8]^2 \setminus [6.5, 8]^2$ in `315` nodes (`0` fails).
  - Verified convex-endpoint monotonicity ($\max$ over $\{w_{m,\text{lo}}, w_{m,\text{hi}}\}$) for the radial midpoint law-of-cosines bounds on $|z_m - p|$ and $|z_m - p||z_m - q|$, and noted that the compact core ($0 \le d_b \le d_c \le 14$) must allow $d_{bc}$ up to $d_b + d_c \le 28$.

## Next Concrete Steps
1. Finalize the dual `standard`-tier computational certificate family `certificates/three-dim-kreiss-constant/`:
   - `verify.cpp`: self-contained C++20 `FE_UPWARD` directed-rounding verifier (`--part exterior`, `--part compact-a`..`compact-e`, plus `--tamper-*` negative checks).
   - `verify_rational.py`: pure Python 3.12 exact `fractions.Fraction` verifier (zero `assert` statements) checking `grid.json` partition coverage and exact rational resolvent envelope evaluations (`cubicTwoPointEnvelope`, `cubicThreePointEnvelope`) + negative tamper checks.
   - `grid.json`, `manifest.toml` (with exact SHA-256 digests), and `README.md`.
2. Pass `verify_certificates.py --tier all`, `check_submission.py --diff upstream/main`, and `check_prior_art.py`, then open the Ready PR.
