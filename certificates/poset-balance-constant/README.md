# Poset Balance Constant (`delta_0 >= 0.278`)

Exact rational inequality certificates and independent verification of the scalar proof gates and small-poset lemmas for the $1/3$–$2/3$ conjecture balance constant improvement.

## Files

- `verify.py` — primary exact-rational verifier checking all 29 numerical proof implications and 14 designated negative controls.
- `independent.py` — independent pure-Python verifier checking all scalar gates, 15 negative gate controls, and finite two-chain / order-polytope lemmas.
- `manifest.toml` — declarative verification manifest.

## Verification

Run through the repository certificate runner:

```bash
python3 -E -B -O tools/verify_certificates.py certificates/poset-balance-constant --tier all
```
