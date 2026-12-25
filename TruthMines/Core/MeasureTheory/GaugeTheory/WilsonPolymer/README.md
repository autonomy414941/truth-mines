# Wilson strong-coupling thermodynamic pressure

The entry point is [RealPressure.lean](RealPressure.lean),
`wilson_strongCoupling_thermodynamic_pressure`.
For the genuine fundamental SU(N) Wilson model on a finite four-dimensional
rectangular periodic lattice, all N ≥ 1 and every positive period vector L,
put

$$
Z_L(\beta)=\int \prod_p \exp[-\beta(1-\operatorname{Re}\operatorname{Tr} U_p/N)]\,d\mu_{\mathrm{Haar}}(U).
$$

On the explicit common disk $\rho=\min(1/2,1/(1684e^2))>0$, $Z_L$
is nonzero even on the closed disk; the normalized cluster logarithm
$\ell_L$ satisfies $\exp\ell_L=Z_L$, $\ell_L(0)=0$.
On the open disk the pressure $p_L=\ell_L/|\Lambda_L|$ converges uniformly
as all four periods independently tend to infinity to a holomorphic
$p_\infty$, with

$$
|p_L(\beta)-p_\infty(\beta)|\le 12\sum_{\mu=0}^3 L_\mu^{-1}.
$$

The full directed-net statement is
`tendstoUniformlyOn_finitePressure`. The usual unshifted Wilson-action
pressure is exactly $p_\infty+6\beta$, and at real coupling $p_L$
equals the logarithmic pressure of the existing real
`partitionFunction` (not the logarithm of a comparison measure).
`tendsto_realWilsonPressure` gives the real thermodynamic limit.
This is a classical strong-coupling pressure result, not an
infinite-volume correlation, continuum or physical mass-gap proof.

* [HaarActivity](HaarActivity.lean): genuine bounded Wilson active factors
  and exact Haar factorization across disjoint link supports.
* [ConnectedPartition](ConnectedPartition.lean), [PolymerMeasure](PolymerMeasure.lean):
  exact connected-set representation by the existing abstract polymer partition.
* [GrowthBound](GrowthBound.lean), [Convergence](Convergence.lean):
  true rooted connected supports via the existing vortex walk count,
  degree bound 20; the actual activities and their envelope satisfy the
  existing Kotecký--Preiss criterion.
* [LogControl](LogControl.lean), [Analytic](Analytic.lean): exponentially
  weighted rooted cluster bound, uniform face deletion estimate, entire
  coefficients, summable complex envelope and holomorphic logarithm.
* [TorusGeometry](TorusGeometry.lean), [SurfaceCount](SurfaceCount.lean),
  [TorusMeasure](TorusMeasure.lean): exact positive-link and plaquette
  embeddings, product Haar restriction, preserved holonomy, surface
  density and exact normalized-log block identity.
* [Pressure](Pressure.lean), [RealPressure](RealPressure.lean): comparison
  through commensurate tori, explicit shape-independent uniform
  thermodynamic limit, holomorphy, real logarithm and conventional
  action normalization.

The proof uses the original compact-group measure and Wilson holonomies
from [Lattice4DWilson](../Lattice4DWilson.lean), the verified face incidence
and rooted-walk construction from [Vortex/](../Vortex/), and the established
abstract-polymer cluster expansion from
[ClusterExpansion/](../../../Probability/StatMech/ClusterExpansion/).

Classical references: K. Osterwalder and E. Seiler, *Gauge field theories
on a lattice*, Ann. Phys. 110 (1978), 440–471,
[doi:10.1016/0003-4916(78)90039-8](https://doi.org/10.1016/0003-4916(78)90039-8);
R. Kotecký and D. Preiss, *Cluster expansion for abstract polymer models*,
Comm. Math. Phys. 103 (1986), 491–498,
[doi:10.1007/BF01211762](https://doi.org/10.1007/BF01211762).
The target is the strong-coupling analyticity of the thermodynamic
pressure with an explicit conservative disk and surface estimate.
No new external result is claimed.
