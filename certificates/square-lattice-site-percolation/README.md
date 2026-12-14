# Square-lattice site percolation critical probability bounds

Exact rational certificates establishing upper and lower bounds on the critical probability $p_c^{\mathrm{site}}(\mathbb{Z}^2)$ for independent site percolation on the infinite square lattice:

$$
\frac{558551}{1000000} = 0.558551 \le p_c^{\mathrm{site}}(\mathbb{Z}^2) \le \frac{63330001}{100000000} = 0.63330001.
$$

- **Upper bound (`site-percolation-upper-bound`)**: `verify.py` replays exact rational block-transport couplings in `certificate.json.gz` proving $p_c^{\mathrm{site}}(\mathbb{Z}^2) \le 63330001/100000000$.
- **Lower bound (`site-percolation-lower-bound`)**: `verify_lower.py` verifies exact rational two-layer exploration comparison margins proving $p_c^{\mathrm{site}}(\mathbb{Z}^2) \ge 558551/1000000$.

## Contents

- `verify.py` — exact rational block-transport verifier for the upper bound.
- `verify_lower.py` — exact rational two-layer exploration verifier for the lower bound (`--density` overrides the target density).
- `certificate.json.gz` — compressed rational block-transport flows.
- `manifest.toml` — certificate manifest (`schema_version = 1`).

## Verification

Requires only the Python 3 standard library. From the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/square-lattice-site-percolation --tier all
```
