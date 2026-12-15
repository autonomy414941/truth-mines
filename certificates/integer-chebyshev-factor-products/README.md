# Integer Chebyshev Constant via Factor Products

Certificate proving two results on the integer Chebyshev constant $t_{\mathbb{Z}}([0,1])$:

1. **Upper bound:** $t_{\mathbb{Z}}([0,1]) < 42263465 / 10^8$ via an explicit 237-factor integer polynomial product (`product.json`), verified by exact scaled-integer dyadic interval arithmetic on $x(1-x) \in [0, 1/4]$.
2. **Library obstruction:** No weighted product from the 213-polynomial November library can achieve normalized norm $\le 42264094674 / 10^{11}$, certified by a 213-atom discrete measure (`library-obstruction.json`) with exact integer masses.

## Contents

- `verify_product.py` — standalone standard-library verifier checking the product bound, point lower bound, library separation, and built-in negative controls.
- `product.json` — 237 integer polynomial factors with integer exponents, upper bound, and comparison point.
- `library-obstruction.json` — the 213 November polynomials and 213 separating dyadic atoms.
- `manifest.toml` — declarative manifest for `tools/verify_certificates.py`.

## Verification

From the repository root:

```bash
python3 -E -B -O tools/verify_certificates.py certificates/integer-chebyshev-factor-products --tier all
```

Or directly inside this directory:

```bash
python3 -E -B -O verify_product.py
```
