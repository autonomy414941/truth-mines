# The finite Wilson gradient flow and its site-reflecting half

This package acts on the existing `GaugeConfig N L`. It uses the existing
plaquette holonomy, Wilson action, native local gauge change, site reflection,
and Wilson expectation. No auxiliary configuration law or reflection-positive
measure is introduced.

- [`Force.lean`](Force.lean) extends the Wilson action to the finite matrix
  link space. Its negative left logarithmic force is the traceless
  skew-Hermitian projection of the ambient real trace gradient. The exact
  first variation is proved for all Lie-algebra directions.
- [`LocalFlow.lean`](LocalFlow.lean) supplies existence on every finite
  symmetric flow-time interval and uniqueness on special-unitary trajectories.
  A globally Lipschitz cutoff produces the ODE solution. Orthogonality and
  determinant one are preserved by the true logarithmic evolution, so the
  cutoff is exactly inactive on these trajectories.
- [`Symmetry.lean`](Symmetry.lean) treats site reflection, including temporal
  link reversal, and local gauge covariance of the ambient Wilson gradient.
- [`GlobalFlow.lean`](GlobalFlow.lean) patches the compatible intervals.
  `exists_globalWilsonGradientFlow` gives the true autonomous link flow,
  continuous dependence on initial data at each flow time, the composition
  law, and compatibility with native site reflection.
- [`SiteHalf.lean`](SiteHalf.lean) has the exact weighted first variation
  of the reflected half action and
  `exists_globalGaugeCovariantWeightedSiteHalfWilsonFlow`. Starting from the
  closed positive half, mirror the field across both fixed site slices.
  Boundary plaquettes have one half the action weight and boundary spatial
  links have one half the metric mass. The complete flow stays fixed by
  reflection and depends only on the original positive-half links. Gauge
  changes on that half are mirrored on sites. Every continuous observable
  pulled back through this deterministic operation has the original
  Wilson site-reflection-positive quadratic form.

The underlying link ODE is the Wilson gradient of
[Lüscher, Eq. (1.4)](https://arxiv.org/abs/1006.4518), with the global factor
of gradient-flow time fixed here by the real trace pairing. The weighted
half-space mirror construction and reflected-observable argument are the
finite periodic version of
[Liu, Lemma 2.4 and Propositions 2.7–2.8](https://zenodo.org/records/23970365).
Both fixed time slices of the even torus are treated with that boundary
weight. The site-reflection positivity theorem is the existing project
formalization of the classical Wilson property; it is reused, not reproved.

Related constructions are distinguished by the dynamics and the domain.
[Eriksson, AIRR v2](https://airr.science/papers/ARR-2026-6GVNY9YDSY8V9B86/versions/v2/)
formalizes linear discrete heat kernels, and its revision explicitly
withdraws the original nonlinear Wilson-flow claims. The
[Dirichlet-flow construction, Theorem 39](https://www.alphaxiv.org/abs/2610.yang-mills-mass-gap-problem.pdf#page=40)
uses an unweighted action on a strictly positive infinite half-space. The
theorem here implements the reflected closed half of the finite even
periodic Wilson lattice, with the metric and action weights dictated by the
two fixed slices.

Flow time is not Euclidean lattice time or physical Minkowski time. The
Wilson probability is not asserted to be invariant under gradient flow.
In particular the unmodified full-space flow is not assumed to preserve
positive-half dependence. There is no continuum or infinite-volume flow
claim, no non-vacuum limit, and no mass-gap assertion.
