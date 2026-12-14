# Periodic Billiards in the 45-Degree Cone

Exact symbolic unfolding and scaled-integer interval cover certifying that every triangle in the 45-degree angular cone admits a stable periodic billiard trajectory.

## Files

- `words.json` — symbolic billiard itinerary templates for the covering words.
- `cover.json` — dyadic subdivision tree covering the compact part of the angular cone across scales `1..13`.
- `verify.py` — top-level certificate runner (`--words` and `--cover` flags supported).
- `unfolding.py` — exact group-algebra unfolding and projected vertex heights.
- `controls.py` — exact literal reflection verification and built-in negative controls.
- `cusp.py` — exact verification of the 13 thin cusp phase rectangles.
- `compact.py` — scaled-integer (`UNIT = 2^100`) replay of the finite subdivision cover.
- `manifest.toml` — declarative verification manifest.

## Verification

Run through the repository certificate runner:

```bash
python3 -E -B -O tools/verify_certificates.py certificates/periodic-billiards-in-the-forty-five-degree-cone --tier all
```
