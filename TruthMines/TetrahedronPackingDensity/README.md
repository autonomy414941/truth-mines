# Upper Bound on the Packing Density of Regular Tetrahedra in `ℝ³` (`≤ 1 - 3 × 10⁻¹²`)

Determining the maximum packing density of congruent regular tetrahedra in three-dimensional
Euclidean space `ℝ³` (part of Hilbert's 18th problem) is a longstanding open problem in discrete
and convex geometry:

- **Lower bound**: E. R. Chen, M. Engel, and S. C. Glotzer (*Discrete Comput. Geom.* 44, 2010,
  253–280, `doi:10.1007/s00454-010-9273-0`) constructed a periodic dimer-bipyramid packing with
  density `4000 / 4671 ≈ 0.8563477`.
- **Published upper bound**: S. Gravel, V. Elser, and Y. Kallus (*Discrete Comput. Geom.* 46, 2011,
  799–818, `arXiv:1008.2830`) proved that every packing of congruent regular tetrahedra in `ℝ³` has
  upper density at most `1 - 2.6 × 10⁻²⁵`.
- **Repository certificate baseline**: `experiments/tetrahedron-packing-density/` gave a Python/Arb
  interval-arithmetic certificate for `1 - 10⁻¹²` assuming local geometric lemmas from an external
  unrefereed write-up.

## Main Results Formalized Here

This package provides a completely self-contained, end-to-end Lean 4 formalization directly from
the Euclidean convex-hull definition of congruent regular tetrahedra (`IsRegularTetrahedron a T`,
`IsTetrahedronPacking a T`) with zero external draft assumptions, zero `sorry`, zero
`native_decide`, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) only, proving an
upper density bound three times sharper in guaranteed void fraction than `1 - 10⁻¹²`:

$$\delta_{\mathrm{pack}}(\text{regular tetrahedron in } \mathbb{R}^3) \le 1 - 3 \times 10^{-12}.$$

Specifically (`GlobalPackingDensity.lean`):

- **`uniformUpperBallPackingDensity_le`** & **`upperBallPackingDensity_le`**:
  For every index type `ι : Type*`, edge length `a > 0`, and congruent regular-tetrahedron packing
  `T : ι → Set E3` in `ℝ³` (arbitrary rotations, reflections, and translations allowed),
  `uniformUpperBallPackingDensity T ≤ packingDensityUpperBound` and
  `upperBallPackingDensity T c ≤ packingDensityUpperBound` for every center `c : E3`, where
  `packingDensityUpperBound = 1 - 3 / 1000000000000`.
- **`uniformUpperCubePackingDensity_le`** & **`upperCubePackingDensity_le`**:
  The same upper bound `≤ 1 - 3 / 1000000000000` holds for uniform and centered axis-aligned cube
  windows in `ℝ³`.
- **`packingDensityUpperBound_lt_one_sub_ten_pow_neg_twelve`**:
  `packingDensityUpperBound < 1 - 1 / 10^12 < 1 - 26 / 10^26`.
- **`LocalConfig.localVoidFraction_le_uncoveredFraction`** (`LocalUncoveredBound.lean`):
  Every finite local wedge-and-cap configuration `K : LocalConfig 0 M` (`M : ℕ` arbitrary) around a
  centered dihedral wedge of angle `arccos(1 / 3)` in `B(0, 1) ⊂ ℝ³` leaves uncovered volume
  fraction at least `localVoidFraction = 51 / 20000000000 = 2.55 × 10⁻⁹`.

## Proof Architecture

1. **Rational transcendental bounds and 5-radius numerical certificates (`TrigAndNumericBounds.lean`)**:
   Establishes polynomial-rational enclosures for `π`, `√2`, `√3`, `√6`, `arctan`, and `arccos`
   via the Fundamental Theorem of Calculus and Mean Value Theorem, evaluates the 5-radius
   4th-order Vandermonde moment-elimination weights on `{1, 21/20, 11/10, 23/20, 6/5}`
   (`fiveRadiiPosLoss = 515361 / 5`), and proves all ten local state rational certificates together
   with `cert_global_density_deficit`.
2. **Centered cone proportionality, spherical-cap formulas, and radial surface-to-volume layers (`ConeMeasures.lean`)**:
   Proves homogeneity of centered positively homogeneous cones across radii, exact 3D volume
   `(1 - r)²(2 + r) / 4` and 2D projected area `(1 - r) / 2` of half-space caps, and the spherical
   coarea / polar integration layer bound linking radial volume growth to boundary surface fraction.
3. **Cross-sectional slice convexity and multi-cap total volume cap (`CapSliceBound.lean`)**:
   Slices `B(0, 1)` perpendicularly to the centered wedge edge `W₀`, proves convexity of the
   circular-segment slice area `t - sin t cos t`, and establishes by pairwise convex budget
   transfer that arbitrarily many caps disjoint from `interior W₀` occupy total volume fraction at
   most `capMaxFrac = 1 - dihedralFrac - dihedralSin / (2 π)`.
4. **Minimizing shifted dihedral-wedge surface bound (`WedgeSurfaceLowerBound.lean`)**:
   Projects `∂B(0, 1)` onto the disk orthogonal to a shifted wedge's edge with Jacobian weight
   `2 (1 - |x|²)⁻¹/²`, proves strict monotonicity of the polar ray kernel `G(e, cos φ)` to locate
   the symmetric minimizing interval `[-θ/2, θ/2]`, and integrates by parts to prove the lower
   bound `wedgeSurfaceMin r` for every wedge or cap meeting `B(0, r)`.
5. **Valid-bound rescaling, induction over `(c, w)`, and cap replacement (`CapReplacement.lean`)**:
   Proves radial rescaling of `LocalConfig c w` to `B(0, L)` (`L > 1`), monotonicity in empty/far
   slots, and the geometric cap-replacement dichotomy: whenever a non-central wedge has edge
   distance `≥ 1` inside `B(0, 1)`, one of its two bounding half-spaces already isolates its trace
   on `B(0, 1)` from the origin, converting that wedge slot into a cap slot `(c + 1, w - 1)`.
6. **Leibniz derivative enclosures of shifted wedge volumes and 5-radius 4th-order offset cancellation (`WedgeVolumeDerivatives.lean`)**:
   Expresses shifted wedge volume `V(s; a₁, a₂)` via perpendicular slice integration, differentiates
   through fourth order in `(a₁, a₂)` under the integral sign, proves uniform Hessian and 5th-order
   Taylor remainder bounds (`wedgeQuadRemCoeff`, `wedgeFifthRemCoeff`), and cancels degrees `1..4`
   across the five radii `{1, 21/20, 11/10, 23/20, 6/5}`.
7. **10-state local void hierarchy (`LocalUncoveredBound.lean`)**:
   Combines 1-radius, 2-radius (`L = 6/5`, `26/25`), and 5-radius bounds across all ten states
   `(1,2), (2,2), (0,3), (1,3), (0,4), (3,2), (2,3), (1,4), (0,5), (0,6)` to prove
   `localVoidFraction = 51 / 20000000000 ≤ K.uncoveredFraction` for every `K : LocalConfig 0 M`.
8. **Exact regular-tetrahedron geometry and tightened `3 u / √2` vertex exclusion (`TetrahedronGeometry.lean`)**:
   Derives the four outward unit face normals `tetNormal`, half-space representation, exact volume
   `1 / (6 √2)`, trimmed-edge and vertex-neighborhood disjointness (`globalEdgeTrim = 21/100`), and
   proves that if three face planes of a unit regular tetrahedron `T` meet `B(p, u)` while
   `p ∉ interior T`, at least one signed face distance is nonnegative—tightening the 3-plane vertex
   proximity radius from `3 u` to `3 u / √2` (`globalVertexExclusion = 3 * (7/500) / √2`) so every
   other intersecting tetrahedron reduces in `B(p, u)` to a valid 1-plane cap or 2-plane dihedral
   wedge.
9. **Vertex/overlap surface counting, continuous edge Fubini transfer, and scaling (`GlobalPackingDensity.lean`)**:
   Bounds bad tetrahedra per vertex (`≤ 6`) and overlap multiplicity (`≤ 6`) via `wedgeSurfaceMin`
   summation, integrates the local void inequality over all six trimmed edges of every interior
   tetrahedron by Fubini/Tonelli (`globalGoodLength = 6 * (1 - 2 * 21/100) - 48 * 3 * (7/500) / √2`),
   handles boundary shells uniformly in window center `c`, and rescales from `a = 1` to arbitrary
   `a > 0`.

## Module Map

| File | Role |
| :--- | :--- |
| `Defs.lean` | Euclidean definitions (`E3`, `IsRegularTetrahedron`, `IsTetrahedronPacking`, ball/cube upper densities, `packingDensityUpperBound = 1 - 3 / 10¹²`) |
| `TrigAndNumericBounds.lean` | Analytic enclosures for `π`, `√2`, `√3`, `√6`, `arctan`, `arccos`, 5-radius Vandermonde weights, and rational state/global certificates |
| `ConeMeasures.lean` | Centered cone radial homogeneity, 2D/3D cap formulas, and spherical coarea radial layer integration |
| `CapSliceBound.lean` | Cross-sectional circular-segment convexity and multi-cap volume bound `capMaxFrac` |
| `WedgeSurfaceLowerBound.lean` | Disk projection Jacobian, polar kernel monotonicity, and shifted-wedge surface lower bound `wedgeSurfaceMin` |
| `CapReplacement.lean` | `LocalConfig c w`, radial rescaling, slot induction, and geometric cap replacement for edge distance `≥ 1` |
| `WedgeVolumeDerivatives.lean` | 1st- and 4th-order Taylor remainders of shifted wedge volume and 2-radius / 5-radius offset cancellation |
| `LocalUncoveredBound.lean` | 10-state induction proving `51 / 20000000000 ≤ K.uncoveredFraction` for arbitrary finite `M` |
| `TetrahedronGeometry.lean` | Unit regular-tetrahedron normals, volume `1 / (6 √2)`, `3 u / √2` 3-plane exclusion, and local cap/wedge slot extraction |
| `GlobalPackingDensity.lean` | Vertex/overlap `≤ 6` surface counting, Fubini continuous edge integration, uniform boundary-shell limits, `a > 0` scaling, and main theorems |
| `Questions.lean` | `#frontier` registration of 3 settled bounds and 2 open problems on regular tetrahedron packing density |

## Prior-art check

Prior-art verification across all 8 venues of `tools/check_prior_art.py` is recorded in
`experiments/tetrahedron-packing-density/prior-work.md` (`overall_status: ok`, checked
`2026-12-06T12:08:23Z`), alongside direct comparison against Chen–Engel–Glotzer (*Discrete Comput.
Geom.* 44, 2010, 253–280), Gravel–Elser–Kallus (*Discrete Comput. Geom.* 46, 2011, 799–818,
`arXiv:1008.2830`), and public preprints/repositories (`V3R1T4S` PR `#867`, `We-Solve` `#906`). No
prior formal proof (in Lean 4 or any other proof assistant) of a non-trivial `< 1` upper packing
density bound for regular tetrahedra in `ℝ³`—nor any certified upper bound as strong as
`1 - 3 × 10⁻¹²`—was found.

## Reproduce

```sh
lake build TruthMines
python3 -E tools/verify_lean.py --compiled TruthMines/TetrahedronPackingDensity/*.lean
python3 -E tools/check_submission.py --diff main --check-frontier
printf "import TruthMines\n#frontier\n" > /tmp/frontier_check.lean && lake env lean /tmp/frontier_check.lean
```
