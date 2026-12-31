# The fundamental theorem on maximal manifold flows

Classical target: [J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed.,
Theorem 9.12 (Fundamental Theorem on Flows)](https://doi.org/10.1007/978-1-4419-9982-5).

For every smooth tangent vector field on a finite-dimensional real
smooth Hausdorff manifold without boundary, the main interface
[`fundamental_theorem_on_flows`](FundamentalTheorem.lean) constructs
a `NativeMaximalFlow`. Its actual domain in real time times the
manifold is open, and the time slice at each initial point is an
open order-connected interval containing zero. Its curves are
genuine maximal Mathlib integral curves, its infinitesimal generator
is the prescribed vector field, and the flow is jointly smooth in
initial point and time. The exact translated-domain equivalence and
composition law hold, and every time slice is an actual Mathlib
`OpenPartialHomeomorph` whose map and inverse are smooth on precisely
their respective domains. The theorem `exists_unique_maximal_flow`
also proves uniqueness of the maximal domain and values on it, where
the total representatives outside this domain are immaterial.

## Proof architecture

* [Local](Local.lean): transport the existing
  `TruthMines.Core.Analysis.ODE.exists_autonomous_smooth_flow`
  from its open Banach space box through a genuine smooth chart.
  Reuse the native chart coordinate-velocity bridge and verify the
  true manifold derivative and `IsMIntegralCurveOn` equation.
  Both time and initial point vary smoothly in a uniformly defined
  open neighborhood.
* [MaximalDomain](MaximalDomain.lean): take all actual integral
  curve witnesses over bounded open intervals containing zero.
  Every pair of shared time witnesses agrees by Mathlib's
  intrinsic manifold integral curve uniqueness; hence the
  canonical maximal curve is locally equal to every witness
  and is a true integral curve throughout its entire time interval.
  Openness and order-connectedness follow from the union of the
  overlapping intervals. Any actual integral curve on an
  arbitrary open order-connected domain through zero is included,
  by restricting it to a bounded open interval containing the
  two necessary parameters.
* [Composition](Composition.lean): reuse Mathlib's time translation
  and overlapping open interval gluing theorems for actual integral
  curves. Forward extension gives the exact composition value and
  existence of the sum of times; translation within the maximal
  time interval gives the reverse domain implication.
* [SmoothDomain](SmoothDomain.lean): a good time has an actual
  open neighborhood of initial points on which its time slice
  exists and is smooth. Every good time extends in both time
  directions by composition with a uniformly defined native local
  smooth flow. Good times are open and relatively closed in the
  connected maximal interval: at a limit event, continuity of the
  already constructed integral curve places nearby good times in
  the local flow neighborhood. Thus every maximal time is good.
  Applying the same local composition with a variable additional
  time proves openness of the full domain and joint smoothness.
* [FundamentalTheorem](FundamentalTheorem.lean): bundle the native
  domain, smoothness, integral equation, maximality and exact
  group laws, then derive smooth inverse time slices from the
  opposite-time law and uniqueness from each maximality assertion.
  The generator and smooth maximal trajectories are available as
  direct corollaries of the bundle.

This is a native manifold theorem, not a fixed-chart solution and
not a flow assumed complete. It requires no Lorentzian metric;
the module reuses the chart/tangent derivative interfaces in this
geometry layer. Complete rescalings, boundary-tangent vector fields
on manifolds with boundary, and smooth time-dependent maximal
flows are not asserted here.

[CompactEscape.lean](CompactEscape.lean) proves the finite-time escape lemma (Lee 9.19): a phase cluster point at a finite proposed missing time would extend the native maximal flow, so each compact set is eventually escaped. This is used by the [global geodesic completeness section](../GeodesicFlow/README.md).

[GlobalFlow.lean](GlobalFlow.lean) complements the finite-dimensional `𝓘(ℝ, E)` maximal-flow bundle above for arbitrary boundaryless smooth Banach manifolds (`[CompleteSpace E]`, arbitrary `[I.Boundaryless]`): given any global flow `Φ : ℝ → M → M` of a smooth vector field, it proves the exact group law (`globalFlow_add`), automatic joint `C^∞` smoothness (`contMDiff_globalFlow`, via `TruthMines.Core.Analysis.ODE.exists_autonomous_smooth_flow` and clopen continuation in time), and spatial-differential invertibility (`globalFlow_isInvertible_mfderiv`) without `[FiniteDimensional ℝ E]` or Lorentzian chart-connection dependencies.
