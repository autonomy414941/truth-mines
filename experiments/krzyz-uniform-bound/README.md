# Krzyż uniform bound verification scripts

This directory holds the prior-art record, the independent numerical and exact-rational verification script, and its unit test suite for `TruthMines/KrzyzUniformBound`.

## Files

* `prior-work.md`: output of `tools/check_prior_art.py` (`--limit 15`, 6 queries) run on 2026-12-02 across `upstream_prs_issues`, `github_issues`, `github_repositories`, `github_code`, `palomar`, `lefttosolve`, `arxiv`, and `openalex`.
* `verify_krzyz_bound.py`: pure-Python verification script using only the standard library (`cmath`, `fractions`, `math`, `random`) with explicit `AssertionError` checks that remain active under `python3 -O`.
* `test_verify_krzyz_bound.py`: unit tests checking exact rational inequalities, failure on invalid target bounds under `python3 -O -B`, the exact `theta = pi` single-point sublevel case, and grid-atom collision rejection.

## What `verify_krzyz_bound.py` checks

1. Exact `Fraction` arithmetic mirrors the rational inequalities in `NumericBound.lean` (assuming `3141592 / 1000000 < pi`, matching Mathlib's `Real.pi_gt_d6`): `cos(69315 / 100000) > 10 / 13` via the 6th-order alternating cosine Taylor series, `cos(7 / 10) < 10 / 13` via the 4th-order alternating cosine Taylor series, `8 < sqrt(69) < 830663 / 100000`, `0 <= krzyzBoundExact`, `1/2 + 1/pi <= krzyzBoundExact`, and `krzyzBoundExact < 86587 / 100000` (`0.865863813334 < 0.86587`).
2. Floating-point stress tests check the cotangent-Cauchy-Schwarz inequality at `lambda = mult * n` for `mult in (0.5, 1.0, 2.0, 100/9)`, the layer-cake inequality `I(gamma) >= x * sqrt(gamma)` at `gamma = 100 / 9`, both the sublevel (`{phi' < n}`) and superlevel (`{phi' > n}`) oscillation loss lower bounds, and the floating-point ODE-recurrence Taylor coefficient `|a_n| <= krzyzBoundExact` across 30 atomic singular inner configurations. A separate check exercises the exact `theta = pi` single-point sublevel case `N = 1, m = 4, lambda = 2`.

## Reproduce

Run both the verification script and unit test suite under `-O -B` from the repository root:

```bash
python3 -O -B experiments/krzyz-uniform-bound/verify_krzyz_bound.py
python3 -O -B -m unittest discover -s experiments/krzyz-uniform-bound -v
```

## Literature baseline

The standing accepted uniform upper bound for all `n >= 1` is R. J. P. M. Ermers (1990), `4/5 + (4/pi) * sin(pi/20) ≈ 0.9991785470`, improving C. Horowitz (1978), `1 - 1/(3*pi) + (4/pi) * sin(1/12) ≈ 0.9998772379`. Recent 2026 papers resolve individual indices `n = 6` (Wikström, `arXiv:2610.15206`) and `n = 7` (Xie, `arXiv:2611.00397`; independently verified in Wikström `arXiv:2610.15206v2`) and structural questions (MacDonald, `arXiv:2605.08411`, `arXiv:2611.05363`; Instanes, Llinares, and Vukotić, `arXiv:2610.23817`). S. L. Krushkal published claimed full proofs in *Journal of Mathematical Sciences* (2022, 2023). Wikström (`arXiv:2610.15206v2`) explicitly notes that Krushkal's proofs are not generally accepted, and Instanes, Llinares, and Vukotić (`arXiv:2610.23817`) treat the conjecture as open and cite Horowitz (1978) and Ermers (1990) as the standing uniform all-`n` bounds.
