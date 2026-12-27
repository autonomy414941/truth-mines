# Bidirectional Weight Certificate (`exp(S) < 2.7826`)

Exact rational and independent fixed-point certificates verifying a bidirectional weight vector (`exp(S) < 2.7826`) against monotonicity, scalar constraints, `H2`, and a modified/relaxed `H3` condition. Sufficiency of this modified `H3` for the Ghorbani–Mnich branching-potential reduction ([arXiv:2611.06494](https://arxiv.org/abs/2611.06494), which establishes $O(2.81^n)$) is not proved within this certificate directory.

## Files

- `weights.json` — pinned rational weight vector (`N = 96`, `M = 900`, tail constant `C`) represented as exact decimal strings.
- `verify.py` — primary exact-rational verifier checking monotonicity, scalar constraints, `H2`, modified bidirectional `H3`, and $\exp(S) < 2.7826$.
- `check_controls.py` — 9 negative mutations and strict opposite-direction controls for `verify.py`.
- `check_rotations.py` — finite rotation-chain verification of the reverse-charge reserve inequality (exhaustive for $n \le 4$, where every guaranteed fee is zero, plus star and reversed-star chains for $n \in \{9, 15, 25\}$ exercising nontrivial positive fees).
- `independent_verify.py` — independent fixed-point interval verifier auditing `weights.json`.
- `independent_controls.py` — 18 fail-fast negative controls (plus optional deep controls) for `independent_verify.py`.
- `manifest.toml` — declarative verification manifest.

## Verification

Run through the repository certificate runner:

```bash
python3 -E -B -O tools/verify_certificates.py certificates/stable-matching-bound --tier all
```
