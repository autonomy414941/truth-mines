# Poset Balance Constant (Explicit Increment over $(5 - \sqrt{5})/10$)

Exact rational inequality certificates and independent verification of the scalar proof gates supporting the balance-constant bound $\delta \ge \frac{5 - \sqrt{5}}{10} + 10^{-10^{385}}$ (where $\delta_0 = 7/25 = 0.28 > 0.278$ is an internal high-balance case threshold in the gates, not the global constant). The reduction from arbitrary finite posets to these scalar gates is external to this certificate directory, and the finite small-poset tests in `independent.py` serve as corroborating evidence rather than proofs.

## Files

- `verify.py` — primary exact-rational verifier checking all 29 numerical proof implications and 14 designated negative controls.
- `independent.py` — independent pure-Python verifier checking all scalar gates, 19 negative gate controls, and corroborating finite two-chain / order-polytope tests.
- `manifest.toml` — declarative verification manifest.

## Verification

Run through the repository certificate runner:

```bash
python3 -E -B -O tools/verify_certificates.py certificates/poset-balance-constant --tier all
```
