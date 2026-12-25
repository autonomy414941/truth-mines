# Higher-Dimensional Erdős–Szekeres and Convex Hole Lower Bounds

This directory unconditionally formalizes three higher-dimensional Erdős–Szekeres and convex hole lower bounds in Lean 4 using kernel-checked exact integer arithmetic:

- $g^{(5)}(9) \ge 13$ and $h^{(5)}(9) \ge 13$ (`Dim5Gon9.lean`),
- $g^{(4)}(8) \ge 13$ and $h^{(4)}(8) \ge 13$ (`Dim4Gon8.lean`),
- $g^{(4)}(9) \ge 15$ and $h^{(4)}(9) \ge 15$ (`Dim4Gon9.lean`).

Combined with Scheucher's upper bounds (`arXiv:2105.08406`), the first four settle the exact values $g^{(5)}(9) = h^{(5)}(9) = 13$ and $g^{(4)}(8) = h^{(4)}(8) = 13$, while `Dim4Gon9.lean` settles the open lower bound `g^(4)(9) ≥ 15` (`FourDimNineGonLowerBound`) and `h^(4)(9) ≥ 15`.

Every proof uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, no custom axioms, and no `native_decide`.

## Theorem statements

- `InGeneralPosition dim pts`: every `(dim + 1)`-element subset of `pts : Finset (Fin dim → ℝ)` is affinely independent over `ℝ`.
- `InConvexPosition dim sub`: no point `pt ∈ sub` lies in `convexHull ℝ (sub.erase pt)`.
- `IsConvexHole dim pts sub`: `sub ⊆ pts` is in convex position and no point of `pts \ sub` lies in `convexHull ℝ sub`.
- `erdosSzekeresThreshold dim size : ENat` and `convexHoleThreshold dim size : ENat`: the least cardinalities forcing a convex `size`-polytope or convex `size`-hole in every general-position configuration in `ℝ^dim`.

The main results establish:

- `exists_12_points_dim_5_no_9_gon` and `exists_12_points_dim_5_no_9_hole`, yielding `erdosSzekeresThreshold_5_9_ge` (`13 ≤ erdosSzekeresThreshold 5 9`) and `convexHoleThreshold_5_9_ge` (`13 ≤ convexHoleThreshold 5 9`);
- `exists_12_points_dim_4_no_8_gon` and `exists_12_points_dim_4_no_8_hole`, yielding `erdosSzekeresThreshold_4_8_ge` (`13 ≤ erdosSzekeresThreshold 4 8`) and `convexHoleThreshold_4_8_ge` (`13 ≤ convexHoleThreshold 4 8`).

## Proof architecture

- **Definitions and threshold bridges (`Defs.lean`)**: defines strict general position, convex position, convex holes, and the `ENat` thresholds, proving `erdosSzekeresThreshold_le_convexHoleThreshold` and `erdosSzekeresThreshold_ge_of_witness` via subset monotonicity.
- **Certificate engine (`CertEngine.lean`)**:
  - Proves exact determinant identities `det4Scalars_eq_matrix_det` (`2 × 2` Laplace block expansion) and `det5Scalars_eq_matrix_det` (top-row cofactor expansion into `det4Scalars`).
  - Bridges nonzero integer difference determinants to `AffineIndependent ℝ` (`affineIndependent_of_diffMatrix_det_ne`) and proves strict general position from strictly increasing simplex checks (`inGeneralPosition_4_of_cert`, `inGeneralPosition_5_of_cert`).
  - Implements a dimension-generic exact positive-integer barycentric containment certificate checker (`BaryCert`, `certValid`, `allSubsetsCovered`, `noConvexPolytopeCert`) and proves soundness via `Finset.centerMass_mem_convexHull` (`not_hasConvexPolytope_of_cert`).
- **Concrete witnesses (`Dim5Gon9.lean`, `Dim4Gon8.lean`)**: embed exact 12-point integer witnesses together with compact greedy barycentric covers (41 certificates in `ℝ^5` covering all 220 9-subsets; 64 certificates in `ℝ^4` covering all 495 8-subsets), checked purely inside the Lean kernel via `decide`.
- **Assembly and frontier (`Statement.lean`, `Solution.lean`)**: re-exports the flagship bounds and records `SpatialSevenHoleLowerBound` among the settled lower bounds.

## The spatial seven-hole threshold

[Spatial7Hole.lean](Spatial7Hole.lean) proves `exists_dim_3_no_7_hole_witness` and
`convexHoleThreshold_3_7_ge_fourteen`. In the notation of [Defs.lean](Defs.lean),
the latter is $14 \le h^{(3)}(7)$. [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) records this
as `spatial7HoleLowerBound_proved`.

The 13 points have integer coordinates. Lean checks the 715 nonzero tetrahedron
determinants and 63 barycentric identities with positive integer weights. Every
seven-element subset contains all four support points of at least one identity.
If the represented point is selected, it belongs to the convex hull of the other
six. If it is unselected, it violates emptiness. This explains why the cover uses
only the four support indices. The existing 12-point example excludes smaller
thresholds, since the definition quantifies over sets of exactly the given size.

[Scheucher, Theorem 2 and the discussion following it](https://cgt-journal.org/index.php/cgt/article/download/12/21/284#page=4)
gives $h^{(3)}(7) \le 14$ and reports that the corresponding abstract witness
is unrealizable. The coordinates here give a different, realizable order type.
Combining the published upper bound with the formal lower bound gives
$h^{(3)}(7)=14$. The Lean proof establishes the lower bound unconditionally.
The upper bound is cited only in prose. Priority for the construction is unconfirmed.

## Spatial 3-dimensional extensions (`Statement.lean`, `Solution.lean`)

- `Spatial7Gon.lean`: 12 points in `[0, 1334]^3` and 84 barycentric certificates proving $g^{(3)}(7) \ge 13$ and $h^{(3)}(7) \ge 13$ (matching Scheucher's upper bound $g^{(3)}(7) = 13$).
- `Spatial8Gon.lean`: 16 points in `[0, 7784]^3` and 263 barycentric certificates proving $g^{(3)}(8) \ge 17$ and $h^{(3)}(8) \ge 17$ (strictly improving $g^{(3)}(8) \ge 16$, `doi:10.5281/zenodo.23485633`).
- `Spatial9Gon.lean`: 19 points in `[0, 118424]^3` and 385 barycentric certificates proving $g^{(3)}(9) \ge 20$ and $h^{(3)}(9) \ge 20$, plus a 20-point general-position extension adjoining `(0, 0, 1)` proving $g^{(3)}(10) \ge 21$ and $h^{(3)}(10) \ge 21$ (strictly improving $g^{(3)}(9) \ge 19$ and $g^{(3)}(10) \ge 20$).

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.Results.HigherDimErdosSzekeres.Statement TruthMines.Results.HigherDimErdosSzekeres.Solution
python3 -B tools/verify_lean.py --compiled --json TruthMines/Results/HigherDimErdosSzekeres/*.lean
python3 -B tools/check_records.py
```
