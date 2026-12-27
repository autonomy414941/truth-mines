# Self-avoiding walk connective constant lower bounds

Exact rational Collatz–Wielandt transfer-matrix certificates for lower bounds on the self-avoiding walk connective constant $\mu(\mathbb{Z}^d)$ for $d \in \{3, 4, 5, 6\}$, given the pinned loop-weight upper-bound tables and lattice Green-function tables:

| Dimension $d$ | Parameters | Transfer-matrix lower bound (given pinned loop weights) |
| ---: | --- | ---: |
| 3 | $k = 9,\ q = 14$ | $\mu(\mathbb{Z}^3) \ge \frac{23170387}{5000000} = 4.6340774$ |
| 4 | $k = 8,\ q = 31$ | $\mu(\mathbb{Z}^4) \ge \frac{33806107}{5000000} = 6.7612214$ |
| 5 | $k = 8,\ q = 54$ | $\mu(\mathbb{Z}^5) \ge \frac{22088337}{2500000} = 8.8353348$ |
| 6 | $k = 8,\ q = 75$ | $\mu(\mathbb{Z}^6) \ge \frac{108771247}{10000000} = 10.8771247$ |

## Trust boundary

- `verify.py` certifies the exact rational Collatz–Wielandt inequality $M_q v \le \lambda v$ and $\mu_{\mathrm{lower}}^{q-1} \lambda \le (2d - 1)^q$ **given** the pinned loop-weight table `data/weights-d{d}-k*.txt.xz`. It checks that each supplied weight is at least $1$ but does not recompute the full weight table itself.
- `weights.py` derives rigorous Arb upper bounds for the loop weights $w(A, e)$ from the pinned Green-function interval table `data/green-d{d}-r*.json`. The standard manifest checks spot-check 16 evenly spaced entries per dimension via `weights.py --spot-check` (and test rejection of a lowered weight); full regeneration of all ~126k–196k weights via `weights.py` is supported by the same script but not run in the standard tier.
- `checks.py` runs consistency checks on `data/green-d{d}-r*.json`: discrete harmonicity at all interior table sites and agreement of $k = 1, \dots, 4$ loop-weight bounds with the six-decimal values in Hara, Slade, and Sokal (1993), Table 2. Because discrete harmonicity alone is invariant under adding a constant, these checks corroborate consistency rather than independently certifying enclosures of the infinite-lattice Green function; the Arb integral generation of `data/green-d*.json` (`green.py`) is external to this directory (see `papers/saw-connective-constant/main.tex`, Trust boundary).

## Contents

- `verify.py` — exact rational verifier for the loop-erasure + Hölder transfer-matrix Collatz–Wielandt certificates given loop-weight tables (`--mu` overrides the target lower bound).
- `checks.py` — `python-flint` (Arb) consistency checker for discrete harmonicity and Hara–Slade–Sokal (1993) Table 2 (`k = 1..4`) agreement of the lattice Green-function tables.
- `weights.py` — Arb Schur-complement/Woodbury generator and `--spot-check` verifier for loop-weight upper bounds from `data/green-d*.json`.
- `data/weights-d{3,4,5,6}-k*.txt.xz` — pinned dyadic ($2^{-64}$) loop-weight upper-bound tables.
- `data/certificate-d{3,4,5,6}-*.json.xz` — exact rational Collatz–Wielandt eigen-inequality witnesses.
- `data/green-d{3,4,5,6}-r*.json` — pinned Arb interval tables for lattice Green functions (generated externally).
- `manifest.toml` — certificate manifest (`schema_version = 1`).

## Verification

Requires Python 3 with `python-flint` (pinned in `tools/verifier-requirements.txt`). From the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/saw-connective-constant --tier all
```
