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

The package reuses the intrinsic geodesic spray and its atlas transfer,
`SmoothMetricConnection`, the shared smooth flow, `SpacelikeCollar` and
`SpacelikeMarking`. The result is local; it makes no assertion about a
uniform collar of a noncompact hypersurface, global injectivity of the
normal exponential, or geodesic completeness.
