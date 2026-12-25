# Projections of Remainders of Two-Point Sets

For any planar two-point set $S \subseteq \mathbb{R}^2$ (meeting every affine line in
exact cardinality $2$, with no measurability assumption on $S$) and any Borel subset
$E \subseteq S$ with $\sigma$-finite $1$-dimensional Hausdorff measure, the omitted
remainder $S \setminus E$ projects to a set of positive outer Lebesgue measure in almost
every direction. In particular, no Borel two-point set can have $\sigma$-finite
$1$-dimensional Hausdorff measure.

## Formalized Claims

The claim specifications live in [Statement.lean](Statement.lean) and are proved in
[Solution.lean](Solution.lean):

- `Claim.no_sigmaFinite_core` (proved as `no_sigmaFinite_core` in [Solution.lean](Solution.lean)):
  for every two-point set $S$ and every Borel subset $E \subseteq S$ with $\sigma$-finite
  $\mathcal{H}^1$-measure, `0 < volume (Projection.level m '' (S \ E))` holds for almost every
  slope $m \in \mathbb{R}$.
- `Claim.no_sigmaFinite_twoPoint` (proved as `no_sigmaFinite_twoPoint` in [Solution.lean](Solution.lean)):
  no Borel two-point set $S$ has $\sigma$-finite $1$-dimensional Hausdorff measure.

## Proof Structure

- [Basic.lean](Basic.lean), [Length.lean](Length.lean), [Planar.lean](Planar.lean):
  parameterized differentiable curves and 1-dimensional Hausdorff length bounds.
- [PureBound.lean](PureBound.lean), [PureNull.lean](PureNull.lean), [Projection.lean](Projection.lean),
  [Pieces.lean](Pieces.lean), [Paste.lean](Paste.lean): sparse Besicovitch projection and
  rectifiable decomposition of the $\sigma$-finite Borel part.
- [Chords.lean](Chords.lean), [Cone.lean](Cone.lean), [AngularDensity.lean](AngularDensity.lean),
  [Density.lean](Density.lean), [Escape.lean](Escape.lean), [Pencil.lean](Pencil.lean),
  [Parallel.lean](Parallel.lean), [Remainder.lean](Remainder.lean), [Sheets.lean](Sheets.lean),
  [Slopes.lean](Slopes.lean), [SlopeIntegral.lean](SlopeIntegral.lean), [Strips.lean](Strips.lean),
  [Window.lean](Window.lean), [Incidence.lean](Incidence.lean), [Normalize.lean](Normalize.lean):
  double-coverage obstruction on curves and affine normalization of thick slope sets.
