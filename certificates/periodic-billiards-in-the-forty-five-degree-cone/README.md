# Periodic Billiards in the 45-Degree Cone

Exact symbolic unfolding and scaled-integer interval cover certifying stable periodic billiard trajectories on the parameterized angular cone $\alpha \in (0, 5/8]$, $|d| \le 1/64$, in the chart of `unfolding.py` where $\beta = \pi/4 + d\alpha$ and the largest angle is $\gamma = 3\pi/4 - \alpha(1 + d)$ (every triangle in this $\alpha \le 5/8$ region satisfies $\alpha(1 + d) < \pi/4$, hence $\gamma > 90^\circ$, so the region contains no right triangles). Within this region, obtuse-angle leaves (`low_obtuse_angle`, where $\gamma \in (90^\circ, 100^\circ)$) are covered by Schwartz's 100 Degree Theorem. In the complementary $\alpha > 5/8$ part of the cone, Schwartz's 100 Degree Theorem covers the obtuse triangles ($\gamma \in (90^\circ, 100^\circ)$, i.e., $\alpha(1 + d) < \pi/4$), Fagnano's orbit covers the acute triangles ($\alpha(1 + d) > \pi/4$), and every right triangle ($\alpha(1 + d) = \pi/4$, not only the right isosceles triangle $\alpha = \beta = \pi/4$) has periodic paths but no stable periodic billiard paths by Hooper's theorem.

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
