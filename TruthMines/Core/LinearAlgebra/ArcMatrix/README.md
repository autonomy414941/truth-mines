# Projective arc configurations and normal rational curves

These modules consolidate the existing general projection and normal rational curve proofs from the arc-matrix results. They share the canonical matrix construction in [ArcMatrix.lean](../ArcMatrix.lean).

- [ProjectiveArcs.lean](ProjectiveArcs.lean): the ordered determinant condition, explicit coordinate elimination and projection, determinant and coordinate-change formulas, and the native homogeneous Vandermonde comparison.
- [NormalRationalCurves.lean](NormalRationalCurves.lean): projective invariance, standard frames, the framed Cremona-collinearity criterion, and gluing of a normal rational curve from two distinct point projections.

## Predicate conventions

`ArcMatrix.IsArc` is the native size-sensitive matrix predicate and includes the condition `k ≤ m`. The inherited `ProjectiveArcs.IsArc` is only the ordered-minor condition on a curried configuration. It is vacuous for `m < k`, and `isArc_iff_core_isArc` identifies it with the native matrix arc precisely under the size condition. Use the native predicate or state the size condition when genuine arcs are required. Qualify these names rather than opening both namespaces simultaneously.

`LiesOnNRC` retains the original homogeneous moment witness and pairwise projective-distinctness condition. In isolation it does not assert nonzero point representatives in every degenerate configuration: for example, a singleton with ambient vector dimension two can satisfy the predicate with its zero vector and zero homogeneous parameters, since the pairwise condition is vacuous. The geometric results use actual arc and dimension/cardinality hypotheses; the inherited predicate is not strengthened or treated as a nonvacuity witness on its own.

The original `det_homMomentVec` interface retains its distinctness assumption for exact compatibility with the adopted lemma. For new applications without that assumption, `homMomentMatrix_eq_rectVandermonde` followed by Mathlib's `Matrix.det_projVandermonde` gives the unconditional native formula. The row-minor comparisons use `ArcMatrix.discriminant` and `ArcMatrix.minor_normalRationalCurve` directly.

The application-specific six-point conic bridges remain in the result package.

