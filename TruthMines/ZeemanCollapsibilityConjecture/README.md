# Zeeman's Collapsibility Conjecture (`TruthMines.ZeemanCollapsibilityConjecture`)

Pure-kernel Lean 4 formalization of simplicial collapsibility barriers, multi-branch star-tree and
`K × I² ↘ K × S_m` product reductions, explicit `K × I` helical cylindrical collapses for the
infinite family of non-collapsible `(p + 1, p)`-Dunce `2`-complexes, and Dynnikov's August 2026
cubic vertex-link trichotomy (`arXiv:2608.23331`), together with the open piecewise-linear
`1`-collapsibility and `2`-collapsibility conjectures of E. C. Zeeman (*Topology* 2, 1964,
341–358).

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
     overlapping two-sided attachments.
   - `baseIncidentTetrahedra_twoSided_card_le_two` vs.
     `card_le_baseIncidentTetrahedra_multiAttachment`: sharp `r = 1` normal-multiplicity barrier
     (`≤ 2` incident tetrahedra per base triangle in `K × I` when `dim K ≤ 2`, vs. `≥ m` in `m`-way
     overlapping attachments).
   - `chainProduct_fanDisk_collapsesTo_starTree`: for every finite linearly ordered simplicial
     complex `K` and every `m : ℕ`, the Eilenberg–Zilber order-chain simplicial product
     `chainProduct K (fanDisk m)` (`K × I²`) collapses simplicially onto
     `chainProduct K (fanStarSubcomplex m)` (`K × S_m`).

3. **`GeneralizedDunceHelicalCollapse.lean`**
   - `dunceComplex p` (`p ≥ 1`): explicit simplicial triangulation of the generalized `(p + 1, p)`
     Dunce hat with boundary word `a^(p + 1) a^(-p)` (`9(2p + 1)` triangles on `6p + 7` vertices),
     together with `isRidgeClosedFamily_dunceTriangles` and `not_isCollapsible_dunceComplex`.
   - `duncePrism_collapsesTo_nonCollapsibleBase`: greedy top-down prism collapse traps
     `starPrism (dunceComplex p) 1` on `dunceBaseSubcomplex p`, which remains strictly
     non-collapsible for every `p ≥ 1`.
   - `helicalDunceLift p`, `projectHelicalToDunce_image_eq`, and
     `isCollapsible_helicalDunceLift`: explicit helical cylindrical `I`-lift triangulation that
     surjects simplicially onto `dunceComplex p` under vertical height projection and collapses
     simplicially to a single vertex for every `p ≥ 1`.

4. **`CubicLinkGraphDichotomy.lean`**
   - `cubicLinkGraph_trichotomy` and `cubicLinkGraph_exclusive`: every nonempty finite `3`-regular
     simple graph `G` satisfies **exclusively one** of `Nonempty (G ≃g graphK4)` (`K_4`, standard
     quadruple-point fake-surface link `(K5)`), `Nonempty (G ≃g graphK33)` (`K_{3,3}`, non-planar
     vertex link `(K6)`), or `HasTwoDisjointCycles G` (two vertex-disjoint simple cycles, enabling
     Dynnikov's collar-splitting move).

5. **`Questions.lean`**
   - Registers the four settled theorems (`RidgeClosedSubdivisionBarrier`,
     `FanDiskToStarTreeProductCollapse`, `GeneralizedDuncePrismTrapVsHelicalCollapse`,
     `CubicVertexLinkTrichotomy`) together with `Zeeman1CollapsibilityConjecture` (`K × I`) and
     `Zeeman2CollapsibilityConjecture` (`K × I²`).

## References

* E. C. Zeeman, *On the dunce hat*, *Topology* **2** (1964), 341–358.
* P. Dierker, *Note on collapsing `K × I` where `K` is a contractible polyhedron*, *Proc. Amer.
  Math. Soc.* **19** (1968), 425–428.
* M. M. Cohen, *Dimension estimates in collapsing `X × I^q`*, *Topology* **14** (1975), 253–256.
* D. Gillman and D. Rolfsen, *The Zeeman conjecture for standard spines is equivalent to the
  Poincaré conjecture*, *Topology* **22** (1983), 315–323.
* R. Edwards and D. Gillman, *Any spine of the cube is `2`-collapsible*, *Canad. J. Math.* **35**
  (1983), 43–48.
* K. A. Adiprasito and B. Benedetti, *Subdivisions, shellability, and collapsibility of products*,
  *Combinatorica* **37** (2017), 1–30 (`arXiv:1202.6606`).
* I. Dynnikov, *On Zeeman's collapsibility conjecture for non-standard polyhedra*,
  `arXiv:2608.23331` (August 24, 2026).
