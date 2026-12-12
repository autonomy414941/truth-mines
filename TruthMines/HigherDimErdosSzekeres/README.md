# Higher-Dimensional Erdős–Szekeres and Convex Hole Lower Bounds

This directory unconditionally formalizes three higher-dimensional Erdős–Szekeres and convex hole lower bounds in Lean 4 using kernel-checked exact integer arithmetic:

- $g^{(5)}(9) \ge 13$ and $h^{(5)}(9) \ge 13$ (`FiveDimNineGon.lean`),
- $g^{(4)}(8) \ge 13$ and $h^{(4)}(8) \ge 13$ (`FourDimEightGon.lean`),
- $g^{(4)}(9) \ge 15$ and $h^{(4)}(9) \ge 15$ (`FourDimNineGon.lean`).

Combined with Scheucher's upper bounds (`arXiv:2105.08406`), the first four settle the exact values $g^{(5)}(9) = h^{(5)}(9) = 13$ and $g^{(4)}(8) = h^{(4)}(8) = 13$, while `FourDimNineGon.lean` settles the open lower bound `g^(4)(9) ≥ 15` (`FourDimNineGonLowerBound`) and `h^(4)(9) ≥ 15`.

Every proof uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

## Theorem statements

- `InGeneralPosition dim pts`: every `(dim + 1)`-element subset of `pts : Finset (Fin dim → ℝ)` is affinely independent over `ℝ`.
- `InConvexPosition dim sub`: no point `pt ∈ sub` lies in `convexHull ℝ (sub.erase pt)`.
- `IsConvexHole dim pts sub`: `sub ⊆ pts` is in convex position and no point of `pts \ sub` lies in `convexHull ℝ sub`.
- `erdosSzekeresThreshold dim size : ENat` and `convexHoleThreshold dim size : ENat`: the least cardinalities forcing a convex `size`-polytope or convex `size`-hole in every general-position configuration in `ℝ^dim`.

The main results establish:

- `exists_twelve_points_five_dim_no_nine_gon` and `exists_twelve_points_five_dim_no_nine_hole`, yielding `erdosSzekeresThreshold_five_nine_ge` (`13 ≤ erdosSzekeresThreshold 5 9`) and `convexHoleThreshold_five_nine_ge` (`13 ≤ convexHoleThreshold 5 9`);
- `exists_twelve_points_four_dim_no_eight_gon` and `exists_twelve_points_four_dim_no_eight_hole`, yielding `erdosSzekeresThreshold_four_eight_ge` (`13 ≤ erdosSzekeresThreshold 4 8`) and `convexHoleThreshold_four_eight_ge` (`13 ≤ convexHoleThreshold 4 8`).

## Proof architecture

- **Definitions and threshold bridges (`Defs.lean`)**: defines strict general position, convex position, convex holes, and the `ENat` thresholds, proving `erdosSzekeresThreshold_le_convexHoleThreshold` and `erdosSzekeresThreshold_ge_of_witness` via subset monotonicity.
- **Certificate engine (`CertEngine.lean`)**:
  - Proves exact determinant identities `detFourScalars_eq_matrix_det` (`2 × 2` Laplace block expansion) and `detFiveScalars_eq_matrix_det` (top-row cofactor expansion into `detFourScalars`).
  - Bridges nonzero integer difference determinants to `AffineIndependent ℝ` (`affineIndependent_of_diffMatrix_det_ne`) and proves strict general position from strictly increasing simplex checks (`inGeneralPosition_four_of_cert`, `inGeneralPosition_five_of_cert`).
  - Implements a dimension-generic exact positive-integer barycentric containment certificate checker (`BaryCert`, `certValid`, `allSubsetsCovered`, `noConvexPolytopeCert`) and proves soundness via `Finset.centerMass_mem_convexHull` (`not_hasConvexPolytope_of_cert`).
- **Concrete witnesses (`FiveDimNineGon.lean`, `FourDimEightGon.lean`)**: embed exact twelve-point integer witnesses together with compact greedy barycentric covers (41 certificates in `ℝ^5` covering all 220 nine-subsets; 64 certificates in `ℝ^4` covering all 495 eight-subsets), checked purely inside the Lean kernel via `decide`.
- **Assembly and frontier (`Main.lean`, `Questions.lean`)**: re-exports the flagship bounds and registers the settled lower bounds alongside open follow-up questions (`SpatialSevenHoleLowerBound`, `FourDimNineGonLowerBound`).

## Spatial three-dimensional extensions (`SpatialMain.lean`, `SpatialQuestions.lean`)

- `SpatialSevenGon.lean`: 12 points in `[0, 1334]^3` and 84 barycentric certificates proving $g^{(3)}(7) \ge 13$ and $h^{(3)}(7) \ge 13$ (matching Scheucher's upper bound $g^{(3)}(7) = 13$).
- `SpatialEightGon.lean`: 16 points in `[0, 7784]^3` and 263 barycentric certificates proving $g^{(3)}(8) \ge 17$ and $h^{(3)}(8) \ge 17$ (strictly improving $g^{(3)}(8) \ge 16$, `doi:10.5281/zenodo.23485633`).
- `SpatialNineGon.lean`: 19 points in `[0, 118424]^3` and 385 barycentric certificates proving $g^{(3)}(9) \ge 20$ and $h^{(3)}(9) \ge 20$, plus a 20-point general-position extension adjoining `(0, 0, 1)` proving $g^{(3)}(10) \ge 21$ and $h^{(3)}(10) \ge 21$ (strictly improving $g^{(3)}(9) \ge 19$ and $g^{(3)}(10) \ge 20$).

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.HigherDimErdosSzekeres.Main TruthMines.HigherDimErdosSzekeres.Questions
python3 -B tools/verify_lean.py --compiled --json TruthMines/HigherDimErdosSzekeres/*.lean
python3 -B tools/check_records.py
```
