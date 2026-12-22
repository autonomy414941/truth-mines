# The vacuum Ernst–Mazur identity

This is classical infrastructure for the approved
`lorentzian-einstein-pde` track, target 4. It proves the local Robinson–Mazur
comparison for two actual Ricci-flat stationary-axisymmetric vacuum
Weyl–Papapetrou charts. The first cyclic coordinate is adapted to the
**axial** Killing field, not the stationary Killing field. The hypothesis
that the axial norm is positive in the orbit-space interior therefore
does not assume absence of an ergoregion.

For positive axial norm `X` and real twist `Y`, the standard symmetric
potential and left current are
[
  Phi(X,Y)=rac1Xegin{pmatrix}1& Y\Y&X^2+Y^2end{pmatrix},
  qquad J_i=Phi^{-1}partial_iPhi .
]
The meridional chart uses `ρ=r√(1-y²)`, `z=ry` on the positive radial
branch. Pulling back the weighted flat divergence gives coefficients
`r²` and `1-y²`. The definition of the twist uses the dual of the
actual Weyl frame-dragging differential in these coordinates. The
matrix conservation law is proved from the two scalar Ernst equations,
which are extracted from the exact existing Ricci component formulas.

For two solutions write `D_i=J_{2,i}-J_{1,i}` and
`σ=tr(Φ₂ Φ₁⁻¹)-2`. The proved identity is
[
 sum_i partial_i(w_i,partial_isigma)
 =sum_i w_ileft|B_2 D_i B_1^{-1}ight|_F^2,qquad
 Phi_j=B_j^mathsf{T}B_j ,
]
where the square is the finite sum of squared entries of the actual
matrix. The comparison also proves
`σ=((X₂-X₁)²+(Y₂-Y₁)²)/(X₁X₂)`.

**Downstream entry.**
`TruthMines.BlackHoleUniqueness.WeylMazur.vacuum_axial_weyl_mazur`
in [IntrinsicWeylMazur.lean](../../../../BlackHoleUniqueness/IntrinsicWeylMazur.lean)
returns the exact divergence identity, its sign, and the explicit
relative trace in one statement. `VacuumAxialChartOn.of_intrinsic_chart`
uses the existing chart-germ characterization of intrinsic Ricci
flatness to populate the geometric input. An actual smooth axial twist
satisfying its displayed differential relation is an input; neither
global existence of a single-valued twist nor circularity or extension
of a Killing action is asserted here. Axis, horizon and asymptotic
estimates and the global uniqueness conclusion are a separate boundary
argument, not assumptions or conclusions of this local identity.

**Classical source.** Mazur, *Proof of uniqueness of the Kerr–Newman
black hole solution*, J. Phys. A 15 (1982), pp. 3173–3180,
[DOI:10.1088/0305-4470/15/10/021](https://doi.org/10.1088/0305-4470/15/10/021).
The real determinant-one vacuum specialization and the left-current
convention are described in Chruściel–Costa–Heusler,
[*Stationary Black Holes: Uniqueness and Beyond*,
§§3.2.4, 7.1 (equations 7.1–7.2), 8.4](https://doi.org/10.12942/lrr-2012-7).
The comparison is a formalization of that classical identity, not a
new theorem about rotating black holes.
