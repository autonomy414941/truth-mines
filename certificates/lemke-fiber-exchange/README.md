# Lemke graph Cartesian square pebbling upper bound

Exact integer fiber-exchange dual certificate establishing the pebbling number bound

$$
64 \le \pi(L_1 \square L_1) \le 71
$$

for the Cartesian square of the 8-vertex Lemke graph $L_1$.

The verifier checks the graph automorphism closure covering all 64 labelled roots from 21 orbit representatives, verifies all 2,145 fiber-budget pairs, and replays all 7,643 exact integer dual leaves proving coverage of every non-root distribution of 71 pebbles.

## Contents

- `verify_exchange.py` — standalone exact integer verifier for the fiber-exchange decision trees and dual certificates.
- `cores.py`, `exchange.py`, `factor.py` — exact graph-pebbling core, fiber-exchange transition, and symmetry modules.
- `bounds.json.gz` — compressed exact integer dual tree certificate.
- `manifest.toml` — certificate manifest (`schema_version = 1`).

## Verification

Requires only the Python 3 standard library. From the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/lemke-fiber-exchange --tier all
```
