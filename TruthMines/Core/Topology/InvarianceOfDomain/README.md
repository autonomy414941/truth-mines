# Leray's Product Formula, Invariance of Domain, Invariance of Dimension, and the Jordan–Brouwer Separation Theorem

This package unconditionally formalizes four cornerstone theorems of finite-dimensional algebraic
and geometric topology in Lean 4 on top of the Brouwer topological degree theory in
`TruthMines/Core/Topology/BrouwerDegree/`:

1. **Leray's Product (Multiplication) Formula** for Brouwer degree of compositions `g ∘ f`.
2. **Brouwer's Invariance of Domain** (for Euclidean spaces and arbitrary finite-dimensional real
   normed spaces).
3. **Brouwer's Invariance of Dimension** (for Euclidean spaces, finite-dimensional real normed
   spaces, and topological manifolds via `ChartedSpace`).
4. **Non-Separation Invariance**, the **Jordan–Brouwer Separation Theorem** (for topological
   $(n - 1)$-spheres in $\mathbb{R}^n$, $n \ge 2$, including common boundary), and the **Jordan
   Curve Theorem** (in $\mathbb{R}^2$ and $\mathbb{C}$).

## Reuse and Gap in Mathlib v4.35.0 and `TruthMines/Core/`

This package builds directly on Mathlib v4.35.0 and `TruthMines/Core/Topology/BrouwerDegree/`
without duplicating existing infrastructure:

- **Brouwer degree theory** (`TruthMines/Core/Topology/BrouwerDegree/{BrouwerDegree,RegularDegree}.lean`):
  directly reuses `brouwerDegree`, `regularDegree`, `IsRegularValue`, `detSign`, smooth uniform
  approximation (`exists_contDiff_uniform_approx`), boundary-value invariance
  (`brouwerDegree_eq_of_eqOn_frontier`), perturbation invariance (`brouwerDegree_eq_of_norm_sub_lt`),
  excision (`brouwerDegree_excision`), existence (`exists_eq_of_brouwerDegree_ne_zero`),
  normalization (`brouwerDegree_id_of_mem`, `brouwerDegree_id_of_not_mem`), and constancy on
  preconnected sets (`brouwerDegree_eq_of_isPreconnected`).
- **Mathlib v4.35.0**: directly reuses Tietze extension (`ContinuousMap.exists_restrict_eq`),
  Sard's theorem (`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero`), connected
  components in locally connected spaces (`connectedComponentIn`, `IsOpen.connectedComponentIn`),
  path-connectivity of spheres (`isPathConnected_sphere`), compact-to-Hausdorff homeomorphisms
  (`Continuous.homeoOfEquivCompactToT2`), finite-dimensional bases (`Module.finBasis`), manifold
  atlases (`ChartedSpace`), and the isometric identification `Complex.orthonormalBasisOneI.repr :
  ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`.

Mathlib v4.35.0 and `TruthMines/Core/` do not contain Leray's product formula, Brouwer's Invariance
of Domain, topological Invariance of Dimension, Non-Separation Invariance, the Jordan–Brouwer
Separation Theorem, or the Jordan Curve Theorem.

## Modules and Main Declarations

| Module | Main declarations | Standard references |
|---|---|---|
| `ProductFormula.lean` | `exists_continuous_eqOn_of_isClosed`, `frontier_connectedComponentIn_subset`, `brouwerDegree_eq_on_connectedComponentIn`, `brouwerDegree_eq_zero_of_unbounded_component`, `connectedComponentIn_subset_image_of_brouwerDegree_ne_zero`, `brouwerDegree_comp_of_continuous`, `brouwerDegree_comp`, `exists_finset_components_brouwerDegree_comp`, `brouwerDegree_comp_of_single_component`, `brouwerDegree_comp_eq_zero_of_no_bounded_component` | Leray (1950); Fonseca–Gangbo, Theorem 2.10; Deimling, Ch. 1, §5.2; Outerelo–Ruiz, Ch. IV, §5 |
| `InvarianceOfDomain.lean` | `isOpen_image_of_continuousOn_injOn`, `isOpen_range_of_continuous_injective`, `isOpenMap_of_continuous_injective`, `isOpenEmbedding_of_continuous_injective`, `isOpen_image_of_continuousOn_injOn_finDim`, `isOpenMap_of_continuous_injective_finDim`, `isOpenEmbedding_of_continuous_injective_finDim`, `eq_of_homeomorph_open_euclidean`, `eq_of_homeomorph_euclidean`, `finrank_eq_of_homeomorph_open`, `finrank_eq_of_homeomorph`, `topological_manifold_finrank_eq` | Brouwer (1911); Fonseca–Gangbo, Theorem 3.30; Deimling, Ch. 1, §5.3; Outerelo–Ruiz, Ch. IV, §7 |
| `JordanBrouwer.lean` | `isPathConnected_compl_ball`, `isPathConnected_compl_closedBall`, `existsUnique_unbounded_connectedComponentIn_compl_of_isCompact`, `isConnected_compl_of_homeomorph_isConnected_compl`, `isConnected_compl_of_homeomorph_closedBall`, `isConnected_compl_of_homeomorph_puncturedSphere`, `jordanBrouwer_separation`, `jordan_curve_theorem`, `jordan_curve_theorem_complex` | Brouwer (1911); Fonseca–Gangbo, Theorem 3.29; Deimling, Ch. 1, §5.3; Outerelo–Ruiz, Ch. IV, §7 |

## References

- L. E. J. Brouwer, *Beweis der Invarianz des $n$-dimensionalen Gebiets*, Mathematische Annalen
  **71** (1911), 305–313.
- J. Leray, *La théorie des points fixes et ses applications en analyse*, Proc. ICM 1950, Vol. 2,
  202–208.
- K. Deimling, *Nonlinear Functional Analysis*, Springer-Verlag, 1985 (Chapter 1, Section 5).
- I. Fonseca and W. Gangbo, *Degree Theory in Analysis and Applications*, Oxford University Press,
  1995 (Theorem 2.10, Theorem 3.29, Theorem 3.30).
- E. Outerelo and J. M. Ruiz, *Mapping Degree Theory*, Graduate Studies in Mathematics **108**,
  American Mathematical Society, 2009 (Chapter IV, Sections 5 and 7).

## License

All Lean files in this directory carry `/- SPDX-License-Identifier: MIT -/` and are pure MIT files
with zero Apache-2.0 `TruthMines/Core/` imports: all external imports are standard Mathlib modules
and pure-MIT `TruthMines/Core/Topology/BrouwerDegree/`.
