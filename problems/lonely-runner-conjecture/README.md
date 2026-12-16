# Classical Wills–Goddyn Lonely Runner Conjecture

Status: open
Branch: lonely-runner-conjecture

## Target

Classical Wills–Goddyn Lonely Runner Conjecture (Wills 1967; Cusick 1973; Goddyn 1998):
for every `k ≥ 1` and every `k` distinct positive integer speeds `0 < v_1 < ⋯ < v_k`
(`k + 1` total runners including the stationary runner `0`), does there exist `t ∈ ℝ` such that
`distInt (t * v_i) ≥ 1 / (k + 1)` for all `1 ≤ i ≤ k`?

## Initial Audit Plan

- `[computation]` Live prior-art check (`tools/check_prior_art.py --live --query "Lonely Runner Conjecture"`) completed at `2026-12-16T13:20:58Z`; auditing `arXiv:2612.20846v1`, `arXiv:2610.23790v1`, `arXiv:2609.02604v2`, `hexagon:2612.01658v1` (`bogdan27182/lr-2n`), `Gusanidas/lonely-runner-classification`, `ChironTheCentaur/formal-conjectures-proofs`, `silverdavi/lonely-runner-k18-palomar`, and live miners (`aliuyar1234`, `LeeMarshall1113`, `1337isnot1337`) alongside existing `TruthMines/LonelyRunner*` packages.
