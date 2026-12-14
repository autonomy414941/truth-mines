# Hypercube Coil and Snake 5-Face Certificates

Exact integer-arithmetic certificates for induced cycles (coils) and induced paths (snakes) in hypercubes $Q_n$ ($n \in \{9, 10, 11, 12, 13\}$), verified over the full census of 20,594 symmetry orbits of 5-face linear forests, together with explicit $Q_9$ witnesses of length 192 (coil) and 191 (snake).

## Contents

- `verify_faces.py` — standalone standard-library verifier enumerating the 4-face (102 orbits, 14,911 masks) and 5-face (20,594 orbits) linear-forest censuses, checking every certificate in `weights.json`, slicing the $Q_9$ witnesses across all $\binom{9}{5}$ projections, and running sign/density negative controls.
- `weights.json` — exact integer root, cut, and moment multipliers for $n = 9, \dots, 13$.
- `lower-witnesses.json` — transition sequences for the 192-edge coil and 191-edge snake in $Q_9$.
- `manifest.toml` — declarative manifest for `tools/verify_certificates.py`.

## Verification

From the repository root:

```bash
python3 -E -B -O tools/verify_certificates.py certificates/hypercube-face-certificates --tier all
```

Or directly inside this directory:

```bash
python3 -E -B -O verify_faces.py
```
