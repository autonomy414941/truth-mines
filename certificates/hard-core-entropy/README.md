# Four-dimensional hard-core model entropy upper bounds

Exact integer Collatz–Wielandt transfer-matrix certificates proving upper bounds on the 4-dimensional hard-core model (independent set) entropy constant $\kappa_4$ (and hence $\kappa_d \le \kappa_4$ for all $d \ge 4$):

| Claim ID | Torus layer | Independent sets | Orbits | Certified bound | Tier |
| --- | --- | ---: | ---: | --- | --- |
| `kappa4-torus-2-4-4` | $T(2)\times T(4)\times T(4)$ (32 sites) | 254,475 | 2,824 | $\kappa_4 \le 1.4249153697$ | `standard` |
| `kappa4-torus-2-4-6` | $T(2)\times T(4)\times T(6)$ (48 sites) | 114,397,631 | 627,723 | $\kappa_4 \le 1.4232804269$ | `heavy` |

The verifier checks the exact `int64` entrywise inequality $(T v)(s) \le \lambda v(s)$ with explicit overflow guards and verifies the rational power inequality $\lambda \le \text{bound}^{2 N}$ in arbitrary-precision integer arithmetic.

## Contents

- `verify.py` — exact `int64` Collatz–Wielandt transfer-matrix verifier.
- `torus.py` — torus independent-set enumeration and symmetry-orbit canonicalization.
- `data/certificate-2-4-4.txt.xz` — witness vector on $T(2)\times T(4)\times T(4)$.
- `data/certificate-2-4-6.txt.xz` — witness vector on $T(2)\times T(4)\times T(6)$ (requires ~18 GiB RAM and ~19 min to replay).
- `manifest.toml` — certificate manifest (`schema_version = 1`).

## Verification

Requires Python 3 with `numpy` (pinned in `tools/verifier-requirements.txt`). From the repository root:

```sh
# Standard tier (~few seconds, low RAM):
python3 -E -B -O tools/verify_certificates.py certificates/hard-core-entropy --tier standard

# Full tier including T(2) x T(4) x T(6) (~19 min, ~18 GiB RAM):
python3 -E -B -O tools/verify_certificates.py certificates/hard-core-entropy --tier all
```
