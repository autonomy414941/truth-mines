# Self-avoiding walk connective constant lower bounds

Exact rational Collatz–Wielandt transfer-matrix certificates and Arb-certified Green-function tables establishing lower bounds on the self-avoiding walk connective constant $\mu(\mathbb{Z}^d)$ for $d \in \{3, 4, 5, 6\}$:

| Dimension $d$ | Parameters | Certified lower bound |
| ---: | --- | ---: |
| 3 | $k = 9,\ q = 14$ | $\mu(\mathbb{Z}^3) \ge \frac{23170387}{5000000} = 4.6340774$ |
| 4 | $k = 8,\ q = 31$ | $\mu(\mathbb{Z}^4) \ge \frac{33806107}{5000000} = 6.7612214$ |
| 5 | $k = 8,\ q = 54$ | $\mu(\mathbb{Z}^5) \ge \frac{22088337}{2500000} = 8.8353348$ |
| 6 | $k = 8,\ q = 75$ | $\mu(\mathbb{Z}^6) \ge \frac{108771247}{10000000} = 10.8771247$ |

## Contents

- `verify.py` — exact rational verifier for the loop-erasure + Hölder transfer-matrix Collatz–Wielandt certificates (`--mu` overrides the target lower bound).
- `checks.py` — rigorous `python-flint` (Arb) verifier for discrete harmonicity and asymptotic consistency of the lattice Green-function tables.
- `weights.py` — shared loop-weight parsing and exact transition helpers.
- `data/weights-d{3,4,5,6}-k*.txt.xz` — exact loop-weight tables.
- `data/certificate-d{3,4,5,6}-*.json.xz` — exact rational Collatz–Wielandt eigen-inequality witnesses.
- `data/green-d{3,4,5,6}-r*.json` — certified Arb intervals for lattice Green functions.
- `manifest.toml` — certificate manifest (`schema_version = 1`).

## Verification

Requires Python 3 with `python-flint` (pinned in `tools/verifier-requirements.txt`). From the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/saw-connective-constant --tier all
```
