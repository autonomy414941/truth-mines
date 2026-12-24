# Gaussian normal coordinates

The classical local construction is described by E. Gourgoulhon,
[3+1 Formalism and Bases of Numerical Relativity](https://arxiv.org/abs/gr-qc/0703035),
section 4.4.2, with equation (4.77) giving the metric in Gaussian normal
coordinates. The present result starts from the actual smooth embedded
spacelike hypersurface and its prescribed unit timelike normal: it does
not assume a coordinate metric of the desired block form.

* `NormalFlow.lean`: a single smooth normal-geodesic phase flow in an
  ambient atlas chart gives the initial slice and its exact transverse
  derivative. The inverse function theorem produces an actual two-sided
  product collar in the original spatial parametrization; the vertical
  curves solve the intrinsic geodesic equation in every smooth chart.
* `MetricBlock.lean`: metric compatibility preserves unit timelike speed.
  The commuting coordinate frame and torsion-freeness then propagate
  time-space orthogonality along every normal geodesic. The actual
  pullback bilinear form is minus the squared time differential plus a
  smooth symmetric positive definite spatial metric throughout the chart,
  not only on the initial slice.
* `Intrinsic.lean`: `SpacelikeMarking.exists_gaussianCoordinatesOn`
  constructs the collar, the original `NormalCoordinatesOn` interface,
  the genuine Levi-Civita connection with local smoothness and the full
  Gaussian metric formula, at each point of an arbitrary genuine
  codimension-one spacelike marking. The dimension equality is the
  standard codimension-one condition; the ambient and spatial model
  spaces may differ.

The whole-hypersurface extension follows the classical normal tubular
neighborhood theorem (B. O'Neill, *Semi-Riemannian Geometry*, Academic
Press, 1983, Proposition 7.26), including the metric portion of
C. Gérard, [Microlocal Analysis of Quantum Fields on Curved Spacetimes](https://arxiv.org/abs/1901.10175),
§5.4.3, Proposition 5.4.7.

* `LocalPatch.lean`: passes from the local Gaussian coordinates for one
  fixed smooth compatible torsion-free connection to maps on the
  actual product of time with the hypersurface, including their exact
  initial differential and Gaussian metric block.
* `PatchGluing.lean`: proves that the local normal-geodesic maps agree as
  germs on their common initial slice by uniqueness of the genuine
  chart geodesic equation. Existing whole-marking gluing then produces
  a single open partial homeomorphism with both forward and inverse
  local germs.
* `TubeWidth.lean`: uses Mathlib's smooth convex selection theorem
  (partition of unity) to select a strictly positive smooth radius on
  the whole hypersurface in any open neighborhood of the zero section.
* `GlobalCollar.lean`: `SpacelikeMarking.exists_globalGaussianCollar`
  constructs the genuine smooth Levi-Civita connection, a smooth
  positive radius $δ(s)$, and one smooth diffeomorphism from
  $\{(t,s):|t|<\delta(s)\}$ onto an open ambient neighborhood of
  the whole embedded spacelike hypersurface, inside any prescribed
  open neighborhood of the marking. The actual geodesic equation
  holds throughout every time fiber; the full initial derivative,
  unit lapse, zero shift, positive spatial metric and smooth spatial
  coefficients in actual product charts are all proved. The surface
  may be noncompact, and no Cauchy hypothesis is required.

The package reuses the intrinsic geodesic spray and its atlas transfer,
`SmoothMetricConnection`, the shared smooth flow, `SpacelikeCollar` and
`SpacelikeMarking` and `NeighborhoodGluing`. The global neighborhood
is global over the entire hypersurface, but is small in the normal
direction. It makes no claim of a uniform width for noncompact
hypersurfaces, geodesic completeness, causal compatibility, or a global
Einstein evolution theorem.
