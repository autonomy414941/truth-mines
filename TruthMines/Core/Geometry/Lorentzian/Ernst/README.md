# The vacuum Ernst–Mazur identity

This is classical infrastructure for the approved
`lorentzian-einstein-pde` track, target 4. It proves the local Robinson–Mazur
comparison for two actual Ricci-flat stationary-axisymmetric vacuum
Weyl–Papapetrou charts. The first cyclic coordinate is adapted to the
**axial** Killing field, not the stationary Killing field. The input
requires a positive axial norm and a positive meridional factor `M/f`;
it does not assume absence of an ergoregion.

For positive axial norm `X` and real twist `Y`, the standard symmetric
potential and left current used here are

$$
\Phi(X,Y)=\frac{1}{X}\begin{pmatrix}1 & Y \\ Y & X^2+Y^2\end{pmatrix},
\qquad J_i=\Phi^{-1}\partial_i\Phi.
$$

The meridional chart uses `ρ=r√(1-y²)` and `z=ry` on the positive radial
branch. Pulling back the weighted flat divergence gives coefficients
`r²` and `1-y²`. The twist is independent of both cyclic coordinates,
and its differential is the dual of the actual Weyl frame-dragging
differential in this chart. Ricci flatness supplies the norm residual
through the first cyclic Ricci component. The defining twist differential
and equality of mixed derivatives of the dragging field supply the
conservative twist residual. Together they give matrix conservation.

For two solutions write `Dᵢ=J₂,ᵢ−J₁,ᵢ` and
`σ=tr(Φ₂ Φ₁⁻¹)−2`. The proved identity is

$$
\sum_i \partial_i(w_i\,\partial_i\sigma)
 = \sum_i w_i\,\left\lVert B_2 D_i B_1^{-1}\right\rVert_F^2,
\qquad
\Phi_j=B_j^{\mathsf T}B_j ,
$$

where the squared norm is the finite sum of squared real matrix entries.
The comparison also proves

$$
\sigma = \frac{(X_2-X_1)^2+(Y_2-Y_1)^2}{X_1 X_2}.
$$

**Native Core entries.**
[WeylErnstReduction.lean](WeylErnstReduction.lean) (namespace
`TruthMines.Core.Geometry.Lorentzian.Ernst.WeylNative`) connects Core's
native intrinsic circular Ricci reduction (`CircularRicci.lean`) directly
to the scalar Ernst equations and Mazur divergence identity with no
`TruthMines.Results.BlackHoleUniqueness` dependency:

- `weylOrbitBlock`, `weylGramBlock`, `weylMetricMatrix`,
  `weylMetricMatrix_lorentzian_signature` (a ZAMO signature `(−, +, +, +)`
  witness valid even inside ergoregions where `g_{tt} ≥ 0`), and
  `weyl_regularBlocks` (populating `CircularNative.RegularBlocks`).
- `ricCyclic_weyl_00_eq_normResidual` and
  `ricCyclic_weyl_01_eq_frameDragging`, equating the intrinsic cyclic Ricci
  components to `Ernst.normResidual` and the Weyl frame-dragging operator.
- `IsWeylTwistOn`, `twistResidual_eq_zero_of_isWeylTwist`, `weylTwistForm`,
  and `exists_weylTwist_of_frameDragging_zero` (constructing a smooth
  orbit-space twist potential on convex domains from vanishing cyclic Ricci
  `01` via the Poincaré lemma).
- `NativeWeylVacuumChartOn` (with `.regularBlocks`, `.cyclic_isKilling`,
  `.ricCyclic_eq_zero`, `.normResidual_eq_zero`, `.twistResidual_eq_zero`,
  `.current_conservation`, and `.of_convex_vacuum`) and
  `native_weyl_mazur_comparison`, returning the exact weighted divergence
  identity, its nonnegative Frobenius norm-squared sign, and the explicit
  relative trace `σ = ((X₂ − X₁)² + (Y₂ − Y₁)²) / (X₁ X₂)`.

On a convex orbit domain `of_convex_vacuum` constructs the twist potential
internally; otherwise a smooth orbit-space twist satisfying `IsWeylTwistOn`
is an input. Neither global spacetime circularity, production of a global
Killing action, nor derivation of rod-endpoint estimates from global
spacetime regularity is claimed here.

**Downstream entry.**
`TruthMines.Results.BlackHoleUniqueness.WeylMazur.vacuum_axial_weyl_mazur`
in [IntrinsicWeylMazur.lean](../../../../Results/BlackHoleUniqueness/IntrinsicWeylMazur.lean)
returns the exact divergence identity, its sign, and the explicit
relative trace in one statement. `VacuumAxialChartOn.of_intrinsic_chart`
uses the existing chart-germ characterization of intrinsic Ricci
flatness to populate the geometric input. An actual smooth orbit-space
axial twist satisfying its displayed differential relation is an input;
neither global existence of a single-valued twist nor circularity or
extension of a Killing action is asserted here. Axis, horizon and
asymptotic estimates are not assumptions or conclusions of this local
identity. The separate [single-rod boundary comparison](Boundary.md)
uses this identity to prove uniqueness of the reduced fields under
explicit rod and asymptotic data.

**Classical source.** Mazur, *Proof of uniqueness of the Kerr–Newman
black hole solution*, J. Phys. A 15 (1982), pp. 3173–3180,
[DOI:10.1088/0305-4470/15/10/021](https://doi.org/10.1088/0305-4470/15/10/021).
The real determinant-one vacuum specialization and the left-current
convention are described in Chruściel–Costa–Heusler,
[*Stationary Black Holes: Uniqueness and Beyond*,
§§3.2.4, 7.1 (equations 7.1–7.2), 8.4](https://doi.org/10.12942/lrr-2012-7).
The comparison is a formalization of that classical identity, not a
new theorem about rotating black holes.

Regular nondegenerate horizon-axis junctions: [local geometric Ernst estimates](RodCorner.md).

The [local Weyl construction](WeylCoordinates.md) gives the smooth
noncritical orbit coordinates from a supplied circular vacuum chart,
and their lift to the same spacetime atlas. The $(r,y)$ parameters and
the twist potential required by the existing Ernst–Mazur comparison
are not supplied by that construction.
