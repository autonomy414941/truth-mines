# Krzyż conjecture verification scripts (`KrzyzUniformBound` and `KrzyzEighthExact`)

This directory holds the prior-art record, the independent pure-Python verification scripts, plain-text JSON certificate bundle, and unit test suites for `TruthMines/KrzyzUniformBound` and `TruthMines/KrzyzEighthExact`.

## Files

* `prior-work.md`: output of `tools/check_prior_art.py` (`--limit 15`, 12 venues) across `upstream_prs_issues`, `github_issues`, `github_repositories`, `github_code`, `palomar`, `lefttosolve`, `arxiv`, `openalex`, `crossref`, `zbmath`, `hexagon`, and `zenodo`.
* `verify_krzyz_bound.py` and `test_verify_krzyz_bound.py`: pure-Python verification script and unit tests for the uniform all-`n` bound (`TruthMines/KrzyzUniformBound`).
* `verify_krzyz_eighth_exact.py`, `test_verify_krzyz_eighth_exact.py`, `krzyz-eighth-certificates.json`, and the four descriptive five-atom SOS shards (`krzyz-eighth-five-atom-inner-anchor.json`, `krzyz-eighth-five-atom-lower-mid.json`, `krzyz-eighth-five-atom-upper-mid.json`, `krzyz-eighth-five-atom-outer-collar.json`): pure-Python arbitrary-precision `int` certificate verifier (zero floating-point operations in any inequality, explicit `RuntimeError` checks active under `python3 -E -B -O`), unit tests with positive and negative controls, and plain-text UTF-8 JSON certificates backing `TruthMines/KrzyzEighthExact`.

## What `verify_krzyz_bound.py` checks

1. Exact `Fraction` arithmetic mirrors the rational inequalities in `NumericBound.lean` (assuming `3141592 / 1000000 < pi`, matching Mathlib's `Real.pi_gt_d6`): `cos(69315 / 100000) > 10 / 13` via the 6th-order alternating cosine Taylor series, `cos(7 / 10) < 10 / 13` via the 4th-order alternating cosine Taylor series, `8 < sqrt(69) < 830663 / 100000`, `0 <= krzyzBoundExact`, `1/2 + 1/pi <= krzyzBoundExact`, and `krzyzBoundExact < 86587 / 100000` (`0.865863813334 < 0.86587`).
2. Floating-point stress tests check the cotangent-Cauchy-Schwarz inequality at `lambda = mult * n` for `mult in (0.5, 1.0, 2.0, 100/9)`, the layer-cake inequality `I(gamma) >= x * sqrt(gamma)` at `gamma = 100 / 9`, both the sublevel (`{phi' < n}`) and superlevel (`{phi' > n}`) oscillation loss lower bounds, and the floating-point ODE-recurrence Taylor coefficient `|a_n| <= krzyzBoundExact` across 30 atomic singular inner configurations. A separate check exercises the exact `theta = pi` single-point sublevel case `N = 1, m = 4, lambda = 2`.

## What `verify_krzyz_eighth_exact.py` checks

1. Elementary Taylor inequalities in pure integer arithmetic: `1069555701 / 2^30 < exp(-1/256) < 1069555712 / 2^30` (establishing soundness of `pow_lo30` / `pow_hi30`) and `735700000 / 10^9 < 2 / e`.
2. All 496 rank-3 polynomial-completion cells on `[16/128, 4]` plus the `x >= 4` tail for the directional second-derivative envelope `B_2(x)`, enforcing exact `int` types, non-negative remainder radii `r1 >= 0, r2 >= 0`, contiguity, midpoint remainder, `B_3` Lipschitz padding, and monotone upper-bound chaining.
3. All 46 rank-1 one-dimensional tail interval cells on `[7/2, 113/16)` plus the direct endpoint inequality `B_0(113/16) < tail_ub_nano / 10^9` (`tail_ub_nano = 735,000,000`) and all 1,089 dyadic point rank-1 polynomial-completion certificates (with non-negative remainder radii).
4. From `krzyz-eighth-certificates.json` and the four five-atom SOS JSON shards: complete root-to-leaf dyadic subdivision trees covering `[0, (448 - 16*N)/128]^N` for every `N in [3, 4, 5]`, evaluating all Laurent SOS Gram matrices `Qp Qp^T`, `Qm Qm^T` via exact 64-bit limb packing and full `T`-operator coordinate elimination (`N = 3`: 237 nodes, `max_ub9 = 734,415,369`; `N = 4`: 1,051 nodes, `max_ub9 = 735,072,373`; `N = 5`: 5,213 nodes, `max_ub9 = 735,125,482 < 735,700,000`). Atom counts `N in {6, 7}` remain open.

## Reproduce

Run both verification scripts and the combined unit test suite under `-E -B -O` from the repository root:

```bash
python3 -E -B -O experiments/krzyz-uniform-bound/verify_krzyz_bound.py
python3 -E -B -O experiments/krzyz-uniform-bound/verify_krzyz_eighth_exact.py
python3 -E -B -O -m unittest discover -s experiments/krzyz-uniform-bound -v
```

## Literature baseline

The standing accepted uniform upper bound for all `n >= 1` is R. J. P. M. Ermers (1990), `4/5 + (4/pi) * sin(pi/20) ≈ 0.9991785470`, improving C. Horowitz (1978), `1 - 1/(3*pi) + (4/pi) * sin(1/12) ≈ 0.9998772379`. Recent 2026 papers resolve individual indices `n = 6` (Wikström, `arXiv:2610.15206`) and `n = 7` (Xie, `arXiv:2611.00397`; independently verified in Wikström `arXiv:2610.15206v2`) and structural questions (Lei and Zhang, `arXiv:2605.03949`; MacDonald, `arXiv:2605.08411`, `arXiv:2611.05363`; Instanes, Llinares, and Vukotić, `arXiv:2610.23817`). S. L. Krushkal published claimed full proofs in *Journal of Mathematical Sciences* (2022, 2023). Wikström (`arXiv:2610.15206v2`) explicitly notes that Krushkal's proofs are not generally accepted, and Instanes, Llinares, and Vukotić (`arXiv:2610.23817`) treat the conjecture as open and cite Horowitz (1978) and Ermers (1990) as the standing uniform all-`n` bounds.
