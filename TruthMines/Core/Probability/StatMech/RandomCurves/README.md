# Random Curves and Tightness

## Scope and track alignment

This directory belongs to Target 3 (*Critical scaling limits & Loewner evolution*) of the approved
`lattice-statmech-critical` foundation track in [`FOUNDATIONS.md`](../../../FOUNDATIONS.md), under
the namespace `TruthMines.Core.Probability.StatMech`. It covers the item *Tightness / Prokhorov
compactness for discrete interface curves*: the space of curves modulo reparametrization, its
compact sets, and the theorem of Aizenman and Burchard that bounds for crossing probabilities imply
tightness. The application to critical percolation is in
[`TriangularLattice/`](../TriangularLattice/README.md). The theorems are classical, and no new
result is claimed.

## Main results

Let `X` be a metric space. The distance of two curves `f, g : [0, 1] → X` is the infimum of
`sup_t |f(t) - g(φ(t))|` over the increasing bijections `φ` of `[0, 1]`. Curves at distance zero are
identified in `CurveSpace X`.

1. `CurveSpace X` is a metric space. It is complete if `X` is complete, and separable if `X` is
   separable. So Mathlib's form of Prokhorov's theorem applies to laws on `CurveSpace X`.
2. **Compact sets of curves** (`isCompact_closure_image_mk_iff`). Let `X` be proper. A set of curves
   is relatively compact in `CurveSpace X` if and only if the curves stay in a common bounded set
   and, for each `ℓ > 0`, there is `N` such that each of the curves is divided into pieces of
   diameter at most `ℓ` by at most `N` points.
3. **Tight families** (`isTightMeasureSet_curve_iff`). The laws of a family of random curves are
   tight if and only if the two conditions in item 2 hold up to small probabilities, uniformly in
   the family.
4. **Theorem of Aizenman and Burchard on tightness** (`isTightMeasureSet_of_crosses`). Let
   `f_0, f_1, …` be random curves in a bounded subset of a normed space of dimension `d`. Suppose that
   there are `k`, `K` and `s > d` such that for all `0 < r < R ≤ 1`, all `n` which are large enough,
   depending on `r` and `R`, and all `x`, the probability that `k` separate segments of `f_n` cross
   the annulus with the radii `r` and `R` about `x` is at most `K (r / R) ^ s`. Then the laws of the
   curves `f_n` in `CurveSpace` are tight.
5. A more general form (`isTightMeasureSet_of_crosses_away`) needs these bounds only for annuli
   which stay away from finitely many exceptional points. This is useful for interfaces between two
   given boundary points.

Aizenman and Burchard state the theorem for random systems of curves, with the bound for all `k` and
exponents which tend to infinity with `k`. They remark that one `k` with an exponent larger than `d`
is enough. Here each `f_n` is a single random curve.

## Proof

A curve which has no partition with few points makes many steps of size `ℓ`. Cover the bounded set
by at most `C r ^ (-d)` balls of a small radius `r`. By the pigeonhole principle, many steps meet
the same ball, and each of them crosses the annulus with the radii `r` and `R` about its
centre, where `R` is a fixed multiple of `ℓ`. So the probability that there is no partition with few
points is at most a constant times `r ^ (s - d)`, which tends to zero with `r`. If there
are exceptional points, each step contains a point which is far from all of them, and the balls are
chosen with these points.

## Modules

- [`CurveSpace.lean`](CurveSpace.lean): item 1.
- [`Compactness.lean`](Compactness.lean): item 2.
- [`Tightness.lean`](Tightness.lean): items 3 to 5.
- [`Polygon.lean`](Polygon.lean): polygonal curves, and the crossings of annuli by them.

## Not treated here

- Hölder continuous parametrizations and the bounds for the dimension of the curves in the scaling
  limit, which are the other main results of Aizenman and Burchard.
- Random systems of several curves, with the Hausdorff distance on closed sets of curves.

## References

- M. Aizenman, A. Burchard, *Hölder regularity and dimension bounds for random curves*, Duke Math.
  J. 99 (1999) 419–453 ([arXiv:math/9801027](https://arxiv.org/abs/math/9801027)), Theorem 1.2,
  Section 2 and Section 4.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Section 5.
