# Seifert–van Kampen Theorem and Simple Connectedness of Spheres

Pure-MIT, unconditional Lean 4 formalization of the Seifert–van Kampen theorem for fundamental
groups via Lebesgue-number path and homotopy subdivision, its standard algebraic corollaries, and
landmark applications to spheres and punctured spaces
(`namespace TruthMines.Core.AlgebraicTopology.SeifertVanKampen`).

## Scope and Relationship to Mathlib

Mathlib v4.35.0 provides the fundamental groupoid and fundamental group (`FundamentalGroupoid`,
`FundamentalGroup`, `FundamentalGroup.map`), subspace inclusion maps
(`ContinuousMap.subtypeVal`, `ContinuousMap.inclusion`), path subdivision primitives (`Path.subpath`,
`Path.concat`, `Path.Homotopic.concat_subpath`, `Path.Homotopic.subpath_trans_subpath`), the
1D and 2D Lebesgue-number interval/square partition lemmas
(`exists_monotone_Icc_subset_open_cover_unitInterval`,
`exists_monotone_Icc_subset_open_cover_unitInterval_prod_self`), the free product of monoids/groups
(`Monoid.Coprod`), stereographic projection (`stereographic`), path-connectedness of punctured
normed spaces (`isPathConnected_compl_singleton_of_one_lt_rank`), and contractibility of real
topological vector spaces (`RealTopologicalVectorSpace.contractibleSpace`,
`SimplyConnectedSpace.ofContractible`).

All of these Mathlib definitions and theorems are reused directly without duplication. This package
adds the general-purpose Seifert–van Kampen layer and sphere simple-connectedness applications
missing from Mathlib v4.35.0 and `TruthMines/Core/`:

- **1D and 2D Lebesgue-number subdivision** (`Subdivision.lean`): monotone path
  partitions into subpaths inside an open cover `{U, V}`, common refinements of two partitions,
  elementary square boundary homotopy relations in subspaces, and 2D homotopy grids.
- **Seifert–van Kampen theorem and corollaries** (`Pushout.lean`): generation of `π₁(X, x₀)` by
  the images of `π₁(U, x₀)` and `π₁(V, x₀)`, the universe-polymorphic universal pushout property
  (`seifertVanKampen_existsUnique` and `seifertVanKampen_lift`) assuming only that `U, V` are open,
  `U ∪ V = Set.univ`, `x₀ ∈ U ∩ V`, and `IsPathConnected (U ∩ V)`, together with the
  quotient-by-normal-closure isomorphism (`equivQuotientNormalClosure`), free-product isomorphism
  with `Monoid.Coprod` (`equivFreeProduct`), and preservation of simple connectedness
  (`simplyConnectedSpace_of_open_cover`).
- **Simple connectedness of spheres and punctured spaces** (`SphereSimplyConnected.lean`):
  `SimplyConnectedSpace (Metric.sphere c r)` (for `0 < r`) and
  `SimplyConnectedSpace ({x₀}ᶜ : Set E)` for every finite-dimensional real inner product space `E`
  with `3 ≤ Module.finrank ℝ E` (including the
  Euclidean specialization `EuclideanSpace ℝ (Fin (n + 3))`).

## Modules and Main Theorems

| Module | Headline Definitions & Theorems | Reference |
|---|---|---|
| `Subdivision.lean` | `PathPartition`, `PathPartition.homotopic_concat`, `PathPartition.exists_commonRefinement`, `exists_pathPartition`, `square_boundary_homotopic`, `square_boundary_eq`, `HomotopyGrid`, `HomotopyGrid.cell_boundary_homotopic`, `exists_homotopyGrid` | Hatcher §1.2 (proof of Thm. 1.20); Munkres §70 |
| `Pushout.lean` | `incSubspace`, `incInterLeft`, `incInterRight`, `sup_range_eq_top`, `seifertVanKampen_existsUnique`, `seifertVanKampen_lift`, `seifertVanKampen_lift_comp_left`, `seifertVanKampen_lift_comp_right`, `seifertVanKampen_lift_unique`, `equivQuotientNormalClosure`, `equivFreeProduct`, `simplyConnectedSpace_of_open_cover` | Hatcher §1.2 (Thm. 1.20); Brown §6.7; Munkres §70 (Thms. 70.1, 70.2, Cor. 70.3) |
| `SphereSimplyConnected.lean` | `homeomorphUnitSphere`, `simplyConnectedSpace_unitSphere`, `simplyConnectedSpace_sphere`, `simplyConnectedSpace_unitSphere_euclidean`, `homotopyEquivComplSingletonSphere`, `simplyConnectedSpace_compl_singleton` | Hatcher §1.1 (Prop. 1.14); Munkres §59 (Thm. 59.3) & §70 |

## References

- A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), §1.1 (Prop. 1.14) and §1.2 (Thm. 1.20).
- R. Brown, *Topology and Groupoids*, BookSurge Publishing (2006), §6.7.
- J. R. Munkres, *Topology* (2nd ed.), Prentice Hall (2000), §59 (Thm. 59.3) and §70 (Thms. 70.1, 70.2, Cor. 70.3).
