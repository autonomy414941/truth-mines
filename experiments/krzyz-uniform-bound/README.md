# Krzyż uniform bound verification scripts

This directory holds the prior-art record and independent verification script for `TruthMines/KrzyzUniformBound`.

## Files

* `prior-work.md`: output of `tools/check_prior_art.py` run on 2026-12-02 across GitHub issues, repositories, code, Palomar, lefttosolve, arXiv, and OpenAlex.
* `verify_krzyz_bound.py`: pure-Python script using only the standard library (`fractions`, `math`, `random`).

## What `verify_krzyz_bound.py` checks

1. Exact rational arithmetic checks every inequality used in `NumericBound.lean` to show `krzyzBoundExact < 86587 / 100000` (`0.865863813334 < 0.86587`) from `3.141592 < pi < 3.141593`, the 6th-order alternating cosine Taylor lower bound at `69315 / 100000`, and `69 < (830663 / 100000)^2`.
2. Numerical stress tests check Lemma 1, the layer-cake inequality `I(gamma) >= x * sqrt(gamma)` at `gamma = 100 / 9`, and the exact Taylor coefficient `|a_n|` (computed by the ODE recurrence `k * a_k = -sum j * p_j * a_{k-j}`) across 30 atomic singular inner configurations, including Krzyż extremals and the single-point sublevel edge case `N = 1, m = 4, lambda = 2`.

## Reproduce

Run the script from the repository root:

```bash
python3 experiments/krzyz-uniform-bound/verify_krzyz_bound.py
```

## Literature baseline

The standing accepted uniform upper bound for all `n >= 1` is R. J. P. M. Ermers (1990), `4/5 + (4/pi) * sin(pi/20) ≈ 0.9991785470`, improving C. Horowitz (1978), `1 - 1/(3*pi) + (4/pi) * sin(1/12) ≈ 0.9998772379`. Recent 2026 papers resolve individual indices `n = 6` (Wikström, `arXiv:2610.15206`) and `n = 7` (Xie, `arXiv:2611.00397`) and structural questions (MacDonald, `arXiv:2605.08411`, `arXiv:2611.05363`; Instanes, Llinares, and Vukotić, `arXiv:2610.23817`). S. L. Krushkal published claimed full proofs in *Journal of Mathematical Sciences* (2022, 2023), which 2026 literature (including Wikström `arXiv:2610.15206` and Instanes, Llinares, and Vukotić `arXiv:2610.23817`) notes are not generally accepted.
