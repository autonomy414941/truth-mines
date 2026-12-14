# Square-lattice contact process critical rate lower bound

Exact integer stationary-measure extinction certificate proving that the nearest-neighbor contact process on $\mathbb{Z}^2$ dies out at infection rate $\lambda = 48625017/125000000$, establishing

$$
\lambda_c(\mathbb{Z}^2) > \frac{48625017}{125000000} = 0.389000136
$$

(equivalently, total birth rate $\beta_c(\mathbb{Z}^2) = 4\lambda_c(\mathbb{Z}^2) > 1.556000544$).

The certificate in `certificate.json` stores 1,243 generator entries and 9,433 cylinder entries and is replayed in exact integer arithmetic by two independent verifiers (`verify.py` and `independent/verify.py`), both of which also reject the tightened rate $3890001361/10000000000$.

## Contents

- `verify.py` — primary exact integer stationary-measure verifier.
- `independent/verify.py` — independent from-scratch exact integer verifier.
- `certificate.json` — integer extinction certificate.
- `manifest.toml` — certificate manifest (`schema_version = 1`).

## Verification

Requires only the Python 3 standard library. From the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/square-lattice-contact-process --tier all
```
