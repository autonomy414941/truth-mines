# Global proper-time maximization and the Avez–Seifert theorem

Classical target: [Minguzzi, *Lorentzian causality theory* (2019),
Theorem 4.123 (Avez–Seifert)](https://doi.org/10.1007/s41114-019-0019-x),
and [Minguzzi and Sánchez, *The causal hierarchy of spacetimes* (2008),
Theorem 3.83](https://arxiv.org/abs/gr-qc/0609119) the maximizing-geodesic
and finiteness assertions.

In the established finite piecewise smooth regular causal curve
convention, every two distinct causally related events in a smooth
time-oriented Lorentzian manifold satisfying strong causality and
compactness of their causal diamond are joined by a genuine future
causal affine geodesic. Its proper time, calculated from the true
Lorentzian tangent norm, is at least that of every ambient causal
chain between the events. The actual Levi-Civita connection is
constructed from the given metric, and the geodesic has a genuine
smooth affine extension to an open interval containing its parameter
domain. The extended nonnegative Lorentzian time separation is attained
and equals this proper time. A strongly causal equal-endpoint pair has
time separation zero; the traditional global hyperbolicity condition
(strong causality and compactness of all causal diamonds) gives finite
time separation for all pairs.

Main theorems in [AvezSeifert.lean](AvezSeifert.lean):
`avez_seifert`, `avez_seifert_timeSeparation`,
`zero_endpoint_maximum`, and `globallyHyperbolic_timeSeparation_finite`.

## Proof architecture

The proof avoids passing to lower-regularity limit curves. It uses
a compact *continuous* weighted relation of true geodesic chords,
not a finite grid or a discretized causal model.

* [NormalFiber](NormalFiber.lean), [AllCenterChart](AllCenterChart.lean):
  restrict the already-proved joint Whitehead endpoint equivalence to
  each fiber, and transport its initial velocity through the native chart
  differential. All centers share the whole convex normal target,
  with actual geodesic witnesses and derived Gauss pairing.
* [LocalPairs](LocalPairs.lean): the genuine tangent-bundle logarithm
  depends continuously on the two endpoints. Its closed future cone is
  precisely the established relative causal relation; local proper time
  is continuous. These results reuse the existing native tangent bundle
  and local proper-time maximizing theorem.
* [CutPaths](CutPaths.lean), [NormalCover](NormalCover.lean):
  actual interval integrals and chain concatenation are exact. Each chain
  stays in its ambient causal diamond. Strong causality gives smaller
  open sets with even their closures' endpoints capturing entire causal
  paths in the larger common normal regions. Compactness gives a finite
  such cover.
* [ColoredChains](ColoredChains.lean), [Subdivision](Subdivision.lean):
  real pieces are cut into genuine restrictions with both endpoints
  in one member of the cover, using the compact parameter interval's
  Lebesgue number. This subdivision preserves exact proper time. When
  a color repeats, concatenate the entire intervening block chain
  with the new block, preserving proper time and having both endpoints
  in that color's compact vertex domain. The compressed path uses at
  most the number of cover cells many blocks.
* [CompactEdges](CompactEdges.lean), [GlobalMaximum](GlobalMaximum.lean):
  the closed causal relation on each compact vertex pair space and its
  continuous proper time define compact weighted chords. Finite
  compositions preserve compactness. Since blocks are captured in their
  larger normal regions, each weight is attained by a genuine affine
  radial geodesic (or trivial path), and dominates the corresponding
  block's proper time. Taking the greatest weight at the endpoint pair
  therefore gives a global maximizing piecewise affine causal chain.
* [AffinePieces](AffinePieces.lean), [JunctionCuts](JunctionCuts.lean),
  [Junction](Junction.lean): actual affine geodesic extensions give
  causal pieces by equality of one-sided derivatives on the closed
  interval. At a maximizing junction, restrict both curves inside
  a common normal region. A better radial replacement would contradict
  global maximality. Equality therefore forces a single true radial image,
  with positively proportional actual junction tangents including the
  endpoints (unique one-sided differentiation).
* [AffineReparam](AffineReparam.lean), [GeodesicGlue](GeodesicGlue.lean):
  positive affine changes of parameter preserve the actual covariant
  geodesic equation, causal tangents and proper time. Matching tangents
  give equality on an open junction neighborhood by the established
  geodesic initial-jet uniqueness theorem. This glues two pieces into
  one genuine affine geodesic, with exact proper-time addition.
  Induction removes every junction.

All paths are actual manifold paths in the existing smooth curve
convention. No equivalence with absolutely continuous causal curves,
global continuity of the time separation, weaker global-hyperbolicity
axiomatizations, or merely numerical path optimization is claimed.
