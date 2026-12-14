# Rectilinear crossing number of $K_{2643}$ and Sylvester four-point constant

Exact integer coordinates and nonnegative rational-weight certificates establishing:

1. **Finite drawing of $K_{2643}$**: `drawing.txt.xz` specifies 2,643 integer points in general position with exactly **771,218,576,042** straight-edge crossings (138,372 fewer than the published 2,643-point drawing `seed.txt.xz`, which has 771,218,714,414 crossings), proving $\overline{\mathrm{cr}}(K_{2643}) \le 771{,}218{,}576{,}042$.
2. **Limiting rectilinear crossing constant**: nonuniform integer masses `weights.txt` on the published coordinates `seed.txt.xz` yield the weighted flat-arc upper bound

$$
q = \lim_{n \to \infty} \frac{\overline{\mathrm{cr}}(K_n)}{\binom{n}{4}}
\le \frac{20992434880122061363340358739115389761}{55178041614182510784052722242100493921}
< 0.380449075.
$$

## Contents

- `verify.py` — exact integer sweep verifier for both drawings, general position, and the weighted flat-arc bound (`--self-test`, `--drawing`, `--weights`).
- `seed.txt.xz` — published 2,643-point integer drawing (Aichholzer et al.).
- `drawing.txt.xz` — improved 2,643-point integer drawing with 771,218,576,042 crossings.
- `weights.txt` — integer point masses on `seed.txt.xz` summing to 2,725,471,033.
- `manifest.toml` — certificate manifest (`schema_version = 1`).

## Verification

Requires only the Python 3 standard library. From the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/sylvester-four-point-constant --tier all
```
