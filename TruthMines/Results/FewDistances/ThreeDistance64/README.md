# Three distances in real three-dimensional normed spaces

[MainThreeDistance64.lean](MainThreeDistance64.lean) proves
`threeDistance64 : ThreeDistance64Statement`, the full upper bound
stated in [Questions.lean](Questions.lean). [SharpGrid.lean](SharpGrid.lean)
separately proves `grid64_witness`, a 64-point set with distances in
`{1,2,3}` in the maximum norm. Both results are also exposed as `Claim.threeDistance64` and
`Claim.grid64_witness` in [`../Statement.lean`](../Statement.lean) and proved in
[`../Solution.lean`](../Solution.lean). The Lean kernel checks both results.

[Proof.md](Proof.md) gives the author argument for mathematical review.
[ProofAlternatives.md](ProofAlternatives.md) records alternative packing
and terminal steps.

## Scope and prior work

The target is the cardinality part of
[Swanepoel's Conjecture 1](https://arxiv.org/abs/0712.0953) in dimension
three at three distances, also
[Conjecture 15 of the later survey](https://arxiv.org/html/1702.00066#S8).
Every finite subset of an arbitrary real three-dimensional normed space
with at most three positive pairwise distances has at most 64 points. Unused palette entries are allowed. The grid `{0,1,2,3}^3`
attains 64 in the maximum norm. No equality rigidity or result in other dimensions is claimed.

The [two-distance result](https://hexagonmath.org/2612.04233v1)
([PR #853](https://github.com/tomato414941/truth-mines/pull/853)) is
distinct and explicitly excludes three or more distances. A
[2005 workshop report by Füredi, p. 947](https://ems.press/content/serial-article-files/45990#page=23)
says that the conjectured bound was proved in dimension three, but
does not give or cite the proof. The later Swanepoel survey does not
list the general three-dimensional case among the proved cases. No
priority claim is made.

## Author argument and review targets

1. Lean proves the signed-cell bound using finite coordinate-box
   content. The author argument in [Proof.md](Proof.md) instead uses
   reflected lattice compression. Neither route uses a Gaussian-to-volume
   implication. A signed transformation rules out the non-ultrametric ratios.
2. In the strict ultrametric case an equilateral pentad at either
   internal scale would force the exterior onto a projected chain
   longer than the angular bounds allow. This yields at most four
   sites of at most four points in each remaining outer group.
3. With six or more outer groups, fix five representatives outside a
   group. Apply the six-point parallel-triangle split separately for
   each sixth point, using one fixed affine relation among the five.
   No uniform split under representative replacement is assumed.
   In the five-group case a maximal transversal forces a singleton
   omitted group and four groups of 16.
4. A projected cycle of the three base groups would have 48 edges.
   In the formal proof, the middle distance is normalized by the top
   distance. Translated-site packing treats the case at least one third.
   Below one third the angular argument excludes the cycle; forbidding
   two-color alternation suffices to cap the cross edges at five.

The key checks for a reader are the signed packing comparison, the
preservation of cyclic order under tilted projection, and the link
between the local height estimates and the angular counts. The main
geometric reference lemmas are already in
[SixGeometry.lean](../LargeRatio/SixGeometry.lean) and
[Barycentric.lean](../SharpThree/Barycentric.lean).

## Lean proof map

- [Normalization.lean](Normalization.lean): reduction from the exact
  statement to the ordered palette.
- [MetricReduction.lean](MetricReduction.lean): strict ultrametric
  triangle law, label stability, and signed-centre separation and
  diameter estimates.
- [Hierarchy.lean](Hierarchy.lean): strict ultrametric group and site
  relations, and label constancy across unit-edge components.
- [SignedPacking.lean](SignedPacking.lean): the exact signed packing bound
  for separated cells, expressed in linear coordinates of an arbitrary
  finite-dimensional real norm. It uses finite box centering and is
  independent of the Gaussian marginal inequality.
- [RatioReduction.lean](RatioReduction.lean): the signed packing argument
  proves the bound for every ordered normalized palette outside
  (2 < b) and (2b < c), including the boundary ratios. It uses the
  finite partitions in [ClassPartition.lean](ClassPartition.lean) and
  the metric packing interface in [PaletteCells.lean](PaletteCells.lean).
- [ProjectionNormers.lean](ProjectionNormers.lean): the mixed
  diameter-anchor normer and the longer-step comparison initiating
  the strict ultrametric geometry.
- [AngularArithmetic.lean](AngularArithmetic.lean) checks the central
  credit comparisons. [TailSupport.lean](TailSupport.lean) checks the
  formal tail comparison with a 3/20 shift and a 27/80 lower bound;
  the separate author alternative uses different tail constants.

- [StrictMetric.lean](StrictMetric.lean) connects the ratio reduction
  to the exact three-dimensional theorem. [StrictClusters.lean](StrictClusters.lean)
  checks the bounds of eight outer groups and twenty-seven points per
  group, and extracts an equilateral pentad when a group has too
  many sites or an overfull site.
- [TiltCertificate.lean](TiltCertificate.lean) rules out a projected
  convex combination under the opposed normer signs. [ProjectionDet.lean](ProjectionDet.lean)
  verifies the determinant variation under tilt and its quantitative
  two-tilt height comparison. [SupportPlane.lean](SupportPlane.lean)
  formalizes the planar two-anchor line constraint.
- [CentralRun.lean](CentralRun.lean) and [TailCounting.lean](TailCounting.lean)
  verify the conditional central and tail counts; [TailSupport.lean](TailSupport.lean)
  verifies the exact same-color normer inequality. The geometric
  estimates are established in [CentralSectorVariation.lean](CentralSectorVariation.lean)
  and [TailRunGeometry.lean](TailRunGeometry.lean).
- [SharpGrid.lean](SharpGrid.lean) verifies the 64-point example in
  the maximum norm.

- [UltrametricPlane.lean](UltrametricPlane.lean) gives the planar
  ultrametric cardinality bound. [PlanarQuad.lean](PlanarQuad.lean)
  uses the bound for the exterior of a coplanar equilateral quadruple.
  [PentadSource.lean](PentadSource.lean) then obtains a source pentad with
  every four vertices affinely independent from an equilateral source
  pentad in a sixty-five-mark configuration.
- [ManyGroups.lean](ManyGroups.lean) proves that a strict configuration
  with six or more outer groups has at most forty-eight marks. The
  six-point split is applied pointwise; the fixed foreign relation and
  the two-anchor bound give at most three pairs of at most two marks.
- [UnitOmittedFrame.lean](UnitOmittedFrame.lean) and
  [UnitOmittedCap.lean](UnitOmittedCap.lean) control an omitted group
  in a maximal chart even when its own distances are not all equal.
  [UnitTransversal.lean](UnitTransversal.lean) then proves the exact
  profile one plus four sixteens from the sixteen-per-group cap at
  unit top scale, without assuming a four-color affine chart.
- [BipyramidBalance.lean](BipyramidBalance.lean) extracts the positive
  base–apex dependence from an equilateral pentad. The axial chart
  and [ProjectedExterior.lean](ProjectedExterior.lean) certify strict
  convex position at every strict tilt, with weak orientation signs
  persisting up to each admissible boundary
  ([ProjectionOrientation.lean](ProjectionOrientation.lean)).
- [SourceAngularPatch.lean](SourceAngularPatch.lean) constructs the
  large-group source patch and its all-source chord supports.
  [CentralSupportPatch.lean](CentralSupportPatch.lean) proves a common
  positive horizontal direction for the central supports.
  [PlaneCyclicOrder.lean](PlaneCyclicOrder.lean) certifies the cyclic
  ordering in a separating planar chart.
- [UniversalDirection.lean](UniversalDirection.lean) gives the global
  half-gauge norm witness. [HexPhase.lean](HexPhase.lean) certifies the
  oriented phase comparison on the exact six-side chart, with the
  admissible base-edge tilts in [HexCoordinates.lean](HexCoordinates.lean).
- [FullExteriorWalk.lean](FullExteriorWalk.lean) constructs the cyclic
  walk, and [ProjectionOrientation.lean](ProjectionOrientation.lean)
  preserves the weak signs for every admissible projection. The
  silhouette estimates in [LocalHeight.lean](LocalHeight.lean) and
  [LocalZeroHeight.lean](LocalZeroHeight.lean) prove both the local
  height inequality and the horizontal base-edge exception.
- [AngularVariation.lean](AngularVariation.lean) proves the exact
  change bound across side corners. Its telescoping potential
  yields at most 23 half-turn gaps or 47 full-turn gaps in the
  large-epsilon regime for a walk with the required tilt signs and
  normalized step separation ([LargeAngularCount.lean](LargeAngularCount.lean)).
  For small epsilon, [SmallCentralNorm.lean](SmallCentralNorm.lean)
  supplies the weak and strong norm envelopes; the tail constants
  are checked in [TailNormEnvelope.lean](TailNormEnvelope.lean).

- [ExteriorLargeEps.lean](ExteriorLargeEps.lean) applies the half-turn
  count to actual large-epsilon exterior patches: they have at most 25
  points. [BipyramidRelabel.lean](BipyramidRelabel.lean) removes the need
  to supply sorted labels when all three base weights are large.
- [SmallSectorGeometry.lean](SmallSectorGeometry.lean) certifies the
  signed tail and central cones. [TailRunGeometry.lean](TailRunGeometry.lean)
  checks the same-color positivity for physical normers, and
  [CentralSectorVariation.lean](CentralSectorVariation.lean) checks the
  growth estimate for consecutive rays in a central chart.
- [TranslatedSitePacking.lean](TranslatedSitePacking.lean) checks
  normer separation for the translated site centers.

- [ExteriorSmallEps.lean](ExteriorSmallEps.lean) bounds an actual local
  exterior half-turn by 30 edges. [SiteCaps.lean](SiteCaps.lean) rules out
  an equilateral source pentad in any outer group of a strict 65-point
  candidate, giving at most four sites of at most four marks.
- [BalancedSitePacking.lean](BalancedSitePacking.lean) proves the
  signed-cell bound for balanced sites when the normalized middle
  distance is at least one third.

- [StrictScaledPacking.lean](StrictScaledPacking.lean) assembles the
  balanced-site proof when the top-normalized middle distance is at
  least one third.
- [StrictSmallMiddle.lean](StrictSmallMiddle.lean) assembles the other
  terminal branch. [FullExteriorWalk.lean](FullExteriorWalk.lean)
  retains the closing turn of a 48-edge projected cycle. In the
  small-epsilon regime, [MacroCrossing.lean](MacroCrossing.lean) forbids
  two-color alternation, [ColorAlternation.lean](ColorAlternation.lean)
  gives at most five cross edges, and [FullSmallEps.lean](FullSmallEps.lean)
  bounds the sector sum by 47 edges. [FullLargeEps.lean](FullLargeEps.lean)
  independently excludes 48 edges when epsilon is large.

The two branches and the non-ultrametric packing reduction exhaust all
distance palettes. The upper bound imposes no geometric hypothesis on
the unit ball.
