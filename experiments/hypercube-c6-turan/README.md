# Hypercube `C₆` Edge Turán Density Certificate Artifacts

This directory holds the standalone certificate data, emitter, verifier, unit tests, and prior-art search record accompanying the Lean 4 formalization in [TruthMines/HypercubeC6Turan](../../TruthMines/HypercubeC6Turan/README.md) (proving $\pi_e(C_6) \le 36037459 / 100663296 < 179/500 = 0.358$ in the $n$-dimensional hypercube $Q_n$).

## Contents

- `certificate_data.json` — exact integer flag-algebra SDP certificate data.
- `emit_lean_cert.py` — generator for the Lean 4 certificate modules under `TruthMines/HypercubeC6Turan/`.
- `verify_certificate.py` and `test_verify_certificate.py` — independent Python verification of the certificate and unit tests.
- [prior-work.md](prior-work.md) — unedited prior-art search record.

## Verification

```sh
python3 -E -B -O experiments/hypercube-c6-turan/verify_certificate.py
python3 -E -B -O -m unittest discover -s experiments/hypercube-c6-turan -p 'test_*.py' -v
```
