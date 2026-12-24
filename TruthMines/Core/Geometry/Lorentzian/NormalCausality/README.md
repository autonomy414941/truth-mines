# Causal characterization of normal neighborhoods

The piecewise smooth version of [Minguzzi, Lorentzian causality theory
(2019), Corollary 2.10](https://doi.org/10.1007/s41114-019-0019-x) uses the
actual native time orientation and genuine exponential chart. In every
normal chart given by `GeodesicExponential.NormalChartAt`, the exponential
images of the strict future timelike cone, closed future causal cone and
future null cone with zero are exactly the relative chronological future,
causal future and horismos of its base point. Every such curve piece is
required to remain in the chart domain. The normal chart has the genuine
Levi-Civita connection and actual radial affine geodesic witnesses. Gauss
pairing is derived for the full arbitrary star-shaped source from these
fields, not assumed. Existence at each point is a consequence of the
existing construction of normal charts.

* [Basic](Basic.lean): relative relations are the existing curve pieces
  with the image restricted to the region, followed by the same finite
  transitive or reflexive-transitive closures. The actual normal chart has
  a star-shaped velocity domain, the identity differential at its origin,
  radial geodesics, and the Gauss pairing theorem (not a field).
* [Radial](Radial.lean): Gauss's identity preserves the squared norm and
  continuity preserves future orientation of every nonzero radial causal
  vector. The radial curve itself is a native causal or timelike piece.
* [Timelike](Timelike.lean): differentiating the base squared radial norm
  gives twice the actual metric pairing with the curve tangent. A first
  exit from the strict radial future is impossible; at the origin the
  initial derivative yields strict future entrance.
* [Causal](Causal.lean): local positive-axis shifts of short causal curves
  give timelike curves staying in the true domain. The closed base cone
  and continuous induction then preserve the causal cone along arbitrary
  smooth pieces. The same affine metric estimate used for global push-up
  is factored into a form permitting a nonzero initial shift.
* [Characterization](Characterization.lean): finite concatenations give
  the forward implications, the actual radial curves and trivial base
  path give the reverse implications, and horismos is the difference of
  the causal and chronological futures. The three equivalences hold in a
  genuine normal chart around every point.

No global causality or global hyperbolicity is assumed. These are relative
relations, not ambient causal relations for curves allowed to leave the
normal neighborhood. The separate [Lorentzian length maximization theorem](../NormalLength/README.md)
uses this relative characterization. Equivalence with lower-regularity
curve conventions is not asserted.
