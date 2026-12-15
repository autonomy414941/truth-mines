# Lieb permanental dominance certificates (orders 16 and 18)

Exact rational conical immanant certificates proving ordinary permanental dominance $I_\lambda(A) = d_\lambda(A)/f^\lambda \le \operatorname{per}(A)$ for every complex Hermitian positive semidefinite matrix $A$ of order $n$:

- **Order 16 (`order-16`)**: verifies exact rational identities closing all 4 residual partitions left outside the Pate–Li literature closure, establishing ordinary permanental dominance for all 231 partitions of 16.
- **Order 18 (`order-18`)**: verifies exact rational identities closing 17 of the 18 residual partitions left outside the Pate–Li literature closure, establishing ordinary permanental dominance for 384 of the 385 partitions of 18 (leaving only $(3,3,3,3,3,3)$ open).

The verifier recomputes the literature closure, Murnaghan–Nakayama character sums, branching and central-swap witnesses, and all rational coefficients from scratch, plus built-in negative controls.

## Contents

- `verify.py` — exact integer/rational immanant identity verifier (Python standard library only).
- `certificate.json` — exact rational conical identities for the 4 residual partitions of order 16.
- `order-eighteen.json` — exact rational conical identities for 17 residual partitions of order 18.
- `manifest.toml` — certificate manifest (`schema_version = 1`).

## Verification

Requires only the Python 3 standard library. From the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/lieb-permanental-dominance --tier all
```
