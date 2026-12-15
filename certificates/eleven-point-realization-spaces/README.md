# Eleven-point realization spaces (two-parameter certificates)

Standalone exact algebraic certificates for 74 two-parameter 11-point projective construction families, verifying via exact rational arithmetic, Sturm sequences, and resultant root isolation that every realized rank-3 oriented matroid (chirotope) in each family has a connected realization space.

## Scope

The 74 families in `results/two-parameter-certificates.jsonl` cover all 24 two-parameter classes on at most 8 points, every 1,200th class beyond that in the full enumeration, the thin-sector class, and two axis-exchanged 11-point classes. The full classification of 57,013 two-parameter classes and 26,229 core/extended matroids relied on external CAS/graph tools and is not bundled here; this certificate package preserves the self-contained Python-stdlib-verified sample.

## Contents

- `verify.py` — exact rational and polynomial-root-isolation verifier (Python standard library only).
- `results/two-parameter-certificates.jsonl` — 74 two-parameter cylindrical-decomposition certificates.
- `manifest.toml` — certificate manifest (`schema_version = 1`).

## Verification

Requires only the Python 3 standard library. From the repository root:

```sh
python3 -E -B -O tools/verify_certificates.py certificates/eleven-point-realization-spaces --tier all
```
