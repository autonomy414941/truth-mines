# Hypercube Coil and Snake Certificates

The [layer argument and bounds](LAYERS.md) give **192 to 220 edges for the longest induced cycle and 191 to 221 edges for the longest induced path in $Q_9$**. They also improve both upper bounds in each dimension from 10 through 13. The earlier five-face proof and the stronger proof use the same census of 20,594 symmetry orbits of linear forests in $Q_5$.

## Contents

- [`LAYERS.md`](LAYERS.md) gives the mathematical reduction, the comparison table and the certificate format.
- `verify_layers.py` checks the integer scores in `layers.json`, including labeled neighboring layers and endpoint corrections. It also checks the averaging formula against both nine-dimensional examples.
- `extensions.cpp` checks all six-face inequalities by enumerating the possible extensions of facets that can contribute a negative term.
- `verify_faces.py` — standalone standard-library verifier enumerating the 4-face (102 orbits, 14,911 masks) and 5-face (20,594 orbits) linear-forest censuses, checking every certificate in `weights.json`, slicing the $Q_9$ witnesses across all $\binom{9}{5}$ projections, and running sign/density negative controls.
- `weights.json` — exact integer root, cut, and moment multipliers for $n = 9, \dots, 13$.
- `lower-witnesses.json` — transition sequences for the 192-edge coil and 191-edge snake in $Q_9$.
- `manifest.toml` — declarative manifest for `tools/verify_certificates.py`.

## Verification

Run both proofs and their negative controls from the repository root with Python 3.10 or later and a C++20 compiler.

```bash
python3 -E -B -O tools/verify_certificates.py certificates/hypercube-face-certificates --tier all
```

To run the earlier five-face proof alone inside this directory, use the following command.

```bash
python3 -E -B -O verify_faces.py
```
