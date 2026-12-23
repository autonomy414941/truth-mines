# Complete Wilson gradient flow, site-positive half, and local energy transport

This package implements the classical finite-volume Wilson flow on the
existing `GaugeConfig N L`, native plaquette holonomy and local gauge
change. It provides the exact finite-cutoff construction and a
volume-independent energy localization estimate (Foundation track 5, item 3),
with an application to the existing site reflection positivity (item 2).

- [`Force.lean`](Force.lean) differentiates the native Wilson action on its
  finite matrix-link extension. The negative left logarithmic force is the
  traceless skew-Hermitian projection of the real trace gradient.
- [`LocalFlow.lean`](LocalFlow.lean) constructs solutions on every compact
  symmetric flow-time interval. Picard iteration uses a Lipschitz cutoff.
  Unitarity and determinant one are exactly preserved, hence the cutoff
  is inactive on the special-unitary trajectories.
- [`GlobalFlow.lean`](GlobalFlow.lean) and [`Symmetry.lean`](Symmetry.lean)
  give the named complete `wilsonGradientFlow`, its uniqueness,
  autonomous composition law, joint continuity and gauge and site-reflection covariance.
  The coefficient-one version is normalized by the real trace metric and
  the action with normalized plaquette traces. It is independent of the
  probability coupling.
- [`SiteHalf.lean`](SiteHalf.lean) derives the weighted first variation and
  dissipative evolution from the mirror across **both** fixed site
  slices. The half action is `S₊ + S_boundary/2`; positive interior links
  have metric mass one and fixed spatial links have metric mass one half.
  `closedSiteHalfFlow_hasDerivAt` and `closedSiteHalfFlow_unique` give
  the intrinsic ODE on the closed positive-half link coordinates.
  `wilsonSiteHalfFlow_spec` gives the lifted flow, gauge covariance and
  exact site reflection positivity of its continuous observable
  pullbacks for the original Wilson law at any real coupling. The last
  step uses continuity and half support to invoke the existing native
  positivity; it is not a separate positivity proof for the dynamics.
- [`EnergyTransport.lean`](EnergyTransport.lean) proves weighted energy
  growth quadratic in the local log-weight oscillation, with a
  volume-independent constant `48/N` in this normalization. Every oriented
  plaquette-edge occurrence is counted, even for positive thin periods
  with repeated links. The proof uses a finite-degree Frobenius
  complete-the-square estimate, factored in
  [`TransportAlgebra.lean`](TransportAlgebra.lean), and the existing
  [Core Hilbert–Schmidt defect identities](../../../LinearAlgebra/Unitary.lean).
  The time integration uses Mathlib's one-sided Grönwall theorem directly.
  `wilsonGradientFlow_diffusiveEnergy_le` separates near and far initial
  energy with Gaussian factors `exp(k)` and `exp(-k)`, where
  `k = r²/(16(48/N)t)` for buffer size `r ≤ 8(48/N)t`. The observable
  profile has differences at most one across plaquettes sharing a link.
  The same estimate applies to the reflected preparation by taking its
  initial field to be the mirror of the closed positive half.

The classical theorem formalized here is global finite-lattice existence
and uniqueness for the Wilson flow of
[Martin Lüscher, *Properties and uses of the Wilson flow in lattice QCD*, Eq. (1.4)](https://arxiv.org/pdf/1006.4518v3).
Writing the action over one orientation per plaquette, Eq. (1.3) gives
`g₀² S_W = 2 N · wilsonAction 1`. The trace metric of his Eqs. (A.2)
and (A.4) is twice ours. Hence his velocity is `N` times ours,
so `t_here = N t_Lüscher` and `k = r²/(768 t_Lüscher)`.
The weighted site-half construction adapts
[Dylan Z. Liu, Lemma 2.4 and Propositions 2.7–2.8](https://doi.org/10.5281/zenodo.23970365).
Both fixed time slices carry the boundary weights on an even torus.
The corresponding boundary-link weight also occurs for the open end of
[Lüscher's open-SF flow, Eqs. (4.2)–(4.3)](https://arxiv.org/pdf/1404.5930v2);
the other end of that flow is fixed and is not the second mirror slice used here.
The weighted-energy localization argument is motivated by the transport
part of [Orson Mengara's preprint, December 14, 2026 revision](https://www.alphaxiv.org/abs/2610.yang-mills-mass-gap-problem).
Our incidence estimate uses a conservative constant and handles repeated
link occurrences; no novelty or optimal constant is asserted.

[Eriksson's finite heat-flow revision](https://airr.science/papers/ARR-2026-6GVNY9YDSY8V9B86/versions/v2/)
formalizes linear kernels, not the nonlinear Wilson ODE.
His [global energy/Hessian estimates](https://airr.science/papers/ARR-2026-1WPNN388AB912SKV/)
are different conclusions from the buffered local energy bound; their
included Lean benchmark source verifies the numerical comparisons.

Flow time is not Euclidean lattice time or physical Minkowski time.
The underlying Wilson probability is not asserted to be invariant under
flow. The ordinary unreflected flow is not assumed to preserve positive-half
support. The transport estimate is for **sums** of energy; it does not give
a sitewise curvature bound, a continuum flow or mass gap. In particular
it does not bound the unflowed initial energy uniformly as the lattice
spacing tends to zero.
