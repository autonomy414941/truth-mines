# Landau Constant Harnack-Extension Bound (`L > 0.51025`)

Exact rational certificate verifiers for the Harnack-extension argument improving Landau's constant lower bound to $L > 0.51025$ using Wikström's pinned disk certificate (`10.5281/zenodo.22849858`).

## Files

- `verify.py` — primary exact rational verifier for the two Harnack extension rows, 9 built-in negative controls, and optional full Zenodo archive census (`--archive`).
- `independent.py` — independent pure-Python verifier using integer Taylor enclosures and exact IEEE-754 binary64 decoding, with synthetic positive/negative archive self-tests (`--self-test`) and full Zenodo archive verification.
- `manifest.toml` — declarative verification manifest pinning `verify.py`, `independent.py`, and the external Zenodo archive SHA-256 digest.

## Verification

Run through the repository certificate runner (verifies scalar bounds and independent archive-verifier self-tests without requiring the external archive):

```bash
python3 -E -B -O tools/verify_certificates.py certificates/landau-harnack-bound --tier all
```

If `landau-certificate-051-1.0.0.zip` (DOI `10.5281/zenodo.22849858`) is downloaded locally, run full archive verification with:

```bash
python3 -E -B -O verify.py --archive /path/to/landau-certificate-051-1.0.0.zip
python3 -E -B -O independent.py /path/to/landau-certificate-051-1.0.0.zip
```
