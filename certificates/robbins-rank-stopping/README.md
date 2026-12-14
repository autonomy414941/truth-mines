# Robbins' Rank-Stopping Problem

Rigorous exact-rational and Arb (`python-flint`) interval-arithmetic certificates separating history-dependent stopping rules from all memoryless threshold rules in the planar Poisson limit of Robbins' rank-stopping problem:

- **Memoryless lower bound:** every memoryless threshold policy satisfies $J > 2.32659907653$ (certified by an exact rational gate in `gate.py`, a 524,288-cell Arb circulation bound in `memoryless.py`, and independent dual verifiers in `independent/memoryless_dual.py` and `independent/dual_arb.py`).
- **History-dependent upper bound:** a one-veto rule beats the memoryless minimum ($V < 2.325$ in `one_veto.py`, tightened further in `history.py`, `independent/history_replay.py`, and `independent/history_arb.py`).

## Contents

- `gate.py`, `one_veto.py`, `check_controls.py` — fast exact-rational gate, one-veto separation certificate, and structural negative/positive controls.
- `memoryless.py`, `independent/memoryless_dual.py`, `independent/dual_arb.py` — high-precision memoryless circulation and independent dual bounds (`python-flint`).
- `history.py`, `independent/history_replay.py`, `independent/history_arb.py` — refined 2D quadrature history-dependent upper bounds (`python-flint`).
- `manifest.toml` — declarative manifest for `tools/verify_certificates.py`.

## Verification

From the repository root:

```bash
python3 -E -B -O tools/verify_certificates.py certificates/robbins-rank-stopping --tier standard
python3 -E -B -O tools/verify_certificates.py certificates/robbins-rank-stopping --tier all
```
