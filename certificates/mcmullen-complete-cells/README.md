# McMullen's Problem: Complete Cells of Oriented Matroids and Hyperplane Arrangements

## Claims

1. **Realizable hyperplane arrangements (`realizable-hyperplane-arrangements`, standard tier):**
   - `matrix_cells.py` computes all maximal minors in exact fraction-free integer arithmetic, confirms general position, enumerates all cells via circuits, checks the Zaslavsky cell count, and certifies the exact count of complete cells:
     - `certificates/rank5-10-hyperplanes.matrix`: 0 complete cells ($\nu(4) \le 9$).
     - `certificates/rank6-13-hyperplanes.matrix`: 0 complete cells ($\nu(5) \le 12$).
     - `certificates/rank7-15-hyperplanes-three-complete-cells.matrix`: exactly 3 complete cells.
2. **Uniform oriented matroids and non-realizability proofs (`oriented-matroid-chirotopes`, standard tier):**
   - `om_cells.py` checks all three-term Grassmann-Plücker relations, enumerates topes independently from both circuits and cocircuits, verifies exact agreement and Zaslavsky counts, and certifies complete cell counts:
     - Four rank-7 chirotopes on 15 elements (`rank7-15-elements-walk-seed-{12,14,31,32}.chirotope`) with 0 complete cells ($\nu(7, 1) \le 14$).
     - Eight rank-6 chirotopes on 12 elements (`rank6-12-elements-four-complete-cells-walk-seed-{11..18}.chirotope`) with exactly 4 complete cells.
   - `check_final_polynomial.py` verifies exact integer biquadratic final polynomials (`rank7-15-elements-walk-seed-{12,14,31,32}.final-polynomial`) proving that none of the four rank-7 chirotopes is realizable over $\mathbb{R}$.

## Verification

```sh
python3 -E -B -O tools/verify_certificates.py certificates/mcmullen-complete-cells --tier all
```
