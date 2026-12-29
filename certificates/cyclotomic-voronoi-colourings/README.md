# Cyclotomic Voronoi Colourings

Exact rational and integer certificates for the sharp minimum sublattice-coloring indices of the three four-dimensional cyclotomic Voronoi lattice families of orders 5, 8, and 12.

## Claims

1. **`cyclotomic-sublattice-attainment-and-controls` (`standard`)**: Builds `cover.cpp`, runs all HNF coverage unit controls (`controls.py`, including all 15 index-two kernels over $\mathbb{F}_2$), certifies the exact attaining upper-bound colorings in `attainment.json` (index 54 for order 5, index 49 for orders 8 and 12), and checks rejection of tampered separating hyperplanes.
2. **`cyclotomic-sublattice-lower-bound-exhaustion` (`heavy`)**: Enumerates upper-half row-Hermite normal forms (indices `k//2 + 1 .. k`, i.e., 27–53 for order 5 and 25–48 for orders 8 and 12; lower indices reduce to this range by sublattice refinement $n \mapsto n \lfloor k/n \rfloor$) across all base parameter intervals and 912 radius/parameter rectangles covering excluded-distance radius bins in $[3, 22]$ (3 families × 8 parameter slabs × 38 half-unit bins, ~208 s total wall time), certifying the lower bounds 54, 49, and 49 on these domains and rejecting parameter-domain gaps and tampered separators (the geometric reduction from arbitrary excluded distances to the checked bins is external to the verifier).

## Contents

- `cover.cpp`: C++17 exact row-Hermite normal form (HNF) coverage checker.
- `verify.py`: exact rational certificate checker for base intervals, radius annuli, and outer-polytope attainment witnesses.
- `controls.py`: positive and negative unit controls, including all 15 index-two kernels over $\mathbb{F}_2$.
- `order-5.json`, `order-8.json`, `order-12.json`: rational base-interval obstruction witnesses.
- `attainment.json`: attaining sublattice bases, outer-polytope facets, and separating hyperplanes.

## Verification

```sh
python3 -E -B -O tools/verify_certificates.py certificates/cyclotomic-voronoi-colourings --tier standard
python3 -E -B -O tools/verify_certificates.py certificates/cyclotomic-voronoi-colourings --tier all
```
