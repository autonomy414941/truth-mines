# Ovals Problem Lower Bound (Pointwise Weight Constant)

Exact rational dual and primal certificate for the pointwise weight constant $W \in [0.9622182822, 0.9622184991]$ improving over the Hölder constant in the ovals problem lower bound.

## Files

- `certify_pointwise_weight.py` — self-contained exact-rational (`fractions.Fraction`) verifier computing the certified dual lower bound, primal length-profile upper bound, and gain over the Hölder constant.
- `manifest.toml` — declarative verification manifest.

## Verification

Run through the repository certificate runner:

```bash
python3 -E -B -O tools/verify_certificates.py certificates/ovals-problem-lower-bound --tier all
```
