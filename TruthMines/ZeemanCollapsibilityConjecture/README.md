# Zeeman's Collapsibility Conjecture (`TruthMines.ZeemanCollapsibilityConjecture`)

Pure-kernel Lean 4 formalization of simplicial collapsibility barriers, multi-branch star-tree and
`K × I² ↘ K × S_m` product reductions, explicit `2`-dimensional helical cylinder spine collapses
for the infinite family of non-collapsible `(p + 1, p)`-Dunce `2`-complexes, cubic vertex-link
trichotomy (Lovász 1965; Dynnikov `arXiv:2608.23331`), and an infinite-family obstruction ruling out
Fagan–Qiu–Wang's embedded-disk complexity reduction (`arXiv:2412.12293v2`) on Fagan–McCammond's
`(2n + 1)`-vertex Akbulut–Kirby closed fake surfaces `Y_{2n+1}` (`arXiv:2611.31420v1`, `∀ n ≥ 3`),
together with the open piecewise-linear `1`-collapsibility and `2`-collapsibility conjectures of
E. C. Zeeman (*Topology* 2, 1964, 341–358).

## Overview of Modules and Main Theorems

1. **`SimplicialCollapseAndRidgeDegreeBarrier.lean`**
   - `FiniteSimplicialComplex`, `eulerChar`, `IsFreeFacePair`, `ElementaryCollapse`, `CollapsesTo`,
     `IsCollapsible`, and `eulerChar_eq_one_of_isCollapsible`.
   - `IsRidgeClosedFamily`, `subset_of_collapsesTo_of_ridgeClosedFamily`, and
     `not_isCollapsible_of_ridgeClosedFamily`: no elementary collapse of a complex of dimension
     `≤ d` can ever remove a simplex from a nonempty ridge-closed `(d + 1)`-family.
   - `stellarSubdivideEdge`, `IteratedEdgeSubdivision`, and
     `not_isCollapsible_of_iteratedEdgeSubdivision`: ridge-closedness and non-collapsibility are
     strictly invariant under arbitrary sequences of `1`-dimensional stellar edge subdivisions.

2. **`StarTreeMultiAttachmentTransfer.lean`**
   - `collapsesTo_of_acyclicPairing`: discrete Morse acyclic-matching engine compiling rank-decreasing
     simplex pairings into certified `CollapsesTo` chains.
   - `starPrism_collapsesTo_multiAttachment`: for any finite simplicial complex `K`, any branching
     arity `m : ℕ`, and **arbitrary overlapping** downward-closed subcomplexes
     `Λ : Fin m → Finset (Finset V)`, the `m`-branch star prism `starPrism K m` collapses
     simultaneously onto `multiAttachmentPrism K m Λ hΛ_down`.
   - `isCollapsible_twoSidedPrism_of_attachment`: sharp `r = 1, m = 2` two-sided single-interval
     collapse transfer generalizing P. Dierker (*Proc. Amer. Math. Soc.* 19, 1968, 425–428) to
     overlapping two-sided attachments (when `multiAttachmentPrism` is collapsible, collapsibility
     of `starPrism K 2` follows).
   - `baseIncidentTetrahedra_twoSided_card_le_two` vs.
     `card_le_baseIncidentTetrahedra_multiAttachment`: sharp `r = 1` normal-multiplicity barrier
     (`≤ 2` incident tetrahedra per base triangle in `K × I` when `dim K ≤ 2`, vs. `≥ m` in `m`-way
     overlapping attachments).
   - `chainProduct_fanDisk_collapsesTo_starTree`: for every finite linearly ordered simplicial
     complex `K` and every `m ≥ 1` (with `fanDisk 1` representing `[0, 1]²` and `fanDisk m` a
     `2m`-triangle `2`-disk), the Eilenberg–Zilber order-chain simplicial product
     `chainProduct K (fanDisk m)` collapses simplicially onto `chainProduct K (fanStarSubcomplex m)`.

3. **`GeneralizedDunceHelicalCollapse.lean`**
   - `dunceComplex p` (`p ≥ 1`): explicit simplicial triangulation of the generalized `(p + 1, p)`
     Dunce hat with boundary word `a^(p + 1) a^(-p)` (`9(2p + 1)` triangles on `6p + 7` vertices),
     together with `isRidgeClosedFamily_dunceTriangles` and `not_isCollapsible_dunceComplex`.
   - `duncePrism_collapsesTo_nonCollapsibleBase`: greedy top-down prism collapse traps
     `starPrism (dunceComplex p) 1` on `dunceBaseSubcomplex p`, which remains strictly
     non-collapsible for every `p ≥ 1`.
   - `helicalDunceLift p`, `projectHelicalToDunce_image_eq`, and
     `isCollapsible_helicalDunceLift`: explicit `2`-dimensional helical cylinder spine lift
     triangulation (`dim = 2`) that surjects simplicially onto `dunceComplex p` and collapses
     simplicially to a single vertex for every `p ≥ 1` (distinct from a `3`-dimensional product
     collapse of `(dunceComplex p) × I`).

4. **`CubicLinkGraphDichotomy.lean`**
   - `cubicLinkGraph_trichotomy` and `cubicLinkGraph_exclusive`: every nonempty finite `3`-regular
     simple graph `G` satisfies **exclusively one** of `Nonempty (G ≃g graphK4)` (`K_4`,
     Dynnikov Lemma 3.1 condition `(K1)`), `Nonempty (G ≃g graphK33)` (`K_{3,3}`, non-planar
     vertex link `(K6)`), or `HasTwoDisjointCycles G` (two vertex-disjoint simple cycles `(K5)`),
     matching Lovász (1965) and Dynnikov (`arXiv:2608.23331`, Lemma 3.1).

5. **`AkbulutKirbyFakeSurfaceBarrier.lean`**
   - `akFace_isClosedEmbeddedPolygon`, `akEdgeIncidenceCount_eq_three`,
     `akVertexCornerCount_eq_one`, `akEulerChar_eq_one`, `akBoundary1_comp_akBoundary2_eq_zero`,
     and `akBoundary2_injective`: full certification for all `n ≥ 3` that Fagan–McCammond's
     `(2n + 1)`-vertex Akbulut–Kirby closed fake surface `Y_{2n+1}` (`arXiv:2611.31420v1`, §4;
     minimal open case `Y_7` at `n = 3`) is a `ℤ`-acyclic special polyhedron (`χ = 1`, `H_2 = 0`,
     exact `K_4` vertex links, triple-line edge degree `3`, embedded faces of length `≥ 4`).
   - `akFaceTBundleIsTrivial_three`: exact normal `T`-bundle holonomy classification on `Y_7`
     (nontrivial exclusively on pentagons `3` and `4`).
   - `not_fqwComplexityReductionLemma_akFakeSurface`: universal failure of **all `8` criteria** of
     Fagan–Qiu–Wang's Complexity Reduction Lemma (`arXiv:2412.12293v2`, Lemma 7) for every
     `n ≥ 3` and every `T`-bundle assignment.
   - `akFakeSurface_oneStep_complexity_ge` and `akFakeSurface_twoStep_complexity_ge`: universal
     `1`-step and `2`-step embedded-disk move complexity floor `≥ 2n + 1` across all four branches
     of Fagan–Qiu–Wang's Algorithms 1–3 (`∀ n ≥ 3`).

6. **`Questions.lean`**
   - Registers the five settled theorems (`RidgeClosedSubdivisionBarrier`,
     `FanDiskToStarTreeProductCollapse`, `GeneralizedDuncePrismTrapVsHelicalCollapse`,
     `CubicVertexLinkTrichotomy`, `AkbulutKirbyEmbeddedDiskBarrier`) together with the two open
     frontier conjectures (`Zeeman1CollapsibilityConjecture` for `K × I` and
     `Zeeman2CollapsibilityConjecture` for `K × I²`).

## References

* E. C. Zeeman, *On the dunce hat*, *Topology* **2** (1964), 341–358.
* L. Lovász, *On graphs not containing independent circuits*, *Mat. Lapok* **16** (1965), 289–299.
* P. Dierker, *Note on collapsing `K × I` where `K` is a contractible polyhedron*, *Proc. Amer.
  Math. Soc.* **19** (1968), 425–428.
* M. M. Cohen, *Dimension estimates in collapsing `X × I^q`*, *Topology* **14** (1975), 253–256.
* D. Gillman and D. Rolfsen, *The Zeeman conjecture for standard spines is equivalent to the
  Poincaré conjecture*, *Topology* **22** (1983), 315–323.
* R. Edwards and D. Gillman, *Any spine of the cube is `2`-collapsible*, *Canad. J. Math.* **35**
  (1983), 43–48.
* K. A. Adiprasito and B. Benedetti, *Subdivisions, shellability, and collapsibility of products*,
  *Combinatorica* **37** (2017), 1–30 (`arXiv:1202.6606`).
* L. Fagan, Y. Qiu, and Z. Wang, *Stable Andrews–Curtis conjecture via fake surfaces and Zeeman
  conjecture*, `arXiv:2412.12293v2` (January 8, 2026).
* I. Dynnikov, *On Zeeman's collapsibility conjecture for non-standard polyhedra*,
  `arXiv:2608.23331` (August 24, 2026).
* L. Fagan and J. McCammond, *Fake surfaces for some potential Andrews–Curtis counterexamples*,
  `arXiv:2611.31420v1` (November 23, 2026).
