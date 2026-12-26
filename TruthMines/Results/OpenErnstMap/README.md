# Quantitative openness at the critical stationary limit

[Statement](Statement.lean) and [solution](Solution.lean) for
`TruthMines.Results.OpenErnstMap.critical_ernst_open`.

Let T be a nonzero Killing vector on a smooth four-dimensional vacuum
chart, X its squared norm and ψ a local twist potential. At every point
where X = 0 and dX = dψ = 0, except on local Killing prehorizons, each
sufficiently small spatial ball of radius r maps by (X,ψ) onto a set
containing a ball of radius c r^N about the central value, for c > 0
and a positive integer N. These constants may depend on the chart and
point. Equivalence of norms permits the use of the 1-norm on the target
and the coordinate sup norm in the domain. In particular each such point
can be approached on the stationary limit by twist values of both signs
relative to its own. The result imposes no condition on a single
separately selected branch of that limit.

The spatial coordinates are arbitrary in a stationary chart with T = ∂t
and g₀₃ > 0 at the given point. This last condition is obtainable by
permutation and choice of sign since T is null and nonzero. The
Papapetrou four-form specifies the twist with a choice of orientation,
as in [ErnstFiberRigidity](../ErnstFiberRigidity). Reversing the sign of
the potential makes no difference. No symmetry beyond stationarity,
regularity of the stationary limit, finite type, or analyticity is assumed.

## Proof

Write W = X + i(ψ−ψ(p)) using the sign in the formal statement. Take
the smooth disk obtained by horizontally lifting radial segments in
the first two spatial coordinates, with horizontal plane ker(T♭) on
the section. The coordinate z transverse to this disk is vertical
displacement from the graph, not the original coordinate. Use w for
the planar coordinates, and put F(w) = W(w,0), V(w) = ∂z W(w,0).

* The vector U = (X,dW) restricted to the disk vanishes to some finite
  positive order k, where dW includes the ambient vertical component.
  If it vanished to all orders,
  [the flat-center theorem](../ErnstFiberRigidity/Continuation.lean)
  would give a prehorizon. The differentiated horizontal system and
  the radial error identity of
  [StationaryPrehorizonClosure](../StationaryPrehorizonClosure)
  give an error O(|w|^{k+1}) in the lifted horizontal fields and
  (∂x + a(w) ∂y)U = O(|w|^k) with Im a(0) positive.
* For any smooth complex function u with u and (∂x + a(w) ∂y)u of
  order at least n > 0, its leading term through degree n is
  b (y−a(0)x)^n, possibly zero. To justify differentiating order
  bounds, use a sequence of disjoint short segments parallel to a
  fixed direction. The mean value theorem gives a point of small
  directional derivative between any two samples with controlled
  values. Iteration gives samples for higher derivatives, and downward
  induction moves each estimate back to the starting point. Freeze a
  at 0, differentiate the frozen equation in y and integrate the
  resulting estimate. This proves the monomial assertion by induction.
* The scalar equation on the disk has the form
  (∂x + a(w) ∂y)F = B(w) Re F + O(|w|^{k+1}) V. Hence if F has a
  nonzero term through degree 2k its first term is such a monomial. If
  F = O(|w|^{2k+1}), the normal derivative V has order exactly k,
  since otherwise the two graph derivatives would force U to have
  order at least k+1. The differentiated equation gives a nonzero
  monomial for V itself.
* In the linear coordinate ζ = y−a(0)x, use z = 0 in the first case
  and the single continuous disk z = ε |ζ|^k in the second. In the
  second case the uniform O(z²) transverse remainder can contribute at
  order 2k. Choose ε positive and small first. On every small circle
  |ζ| = r the resulting complex function stays within half the modulus
  of b r^m ζ^n from that monomial, where b is nonzero, n > 0 and m ≥ 0.
  The first case has m = 0. The second has m = n = k.
* A missed target value of modulus less than |b| r^{m+n}/2 would give a
  continuous logarithm of the difference divided by b r^{m+n} on the
  disk of radius 2r. On the circle r the cosine of its imaginary part
  minus n times the angle would be positive throughout, in contradiction
  with the intermediate value theorem. Control of the disk displacement
  gives the claimed spatial estimate.

## Context and tests

Chruściel, Greuel, Meinel and Szybka
([gr-qc/0603041](https://arxiv.org/abs/gr-qc/0603041)) and the
[electrovacuum extension](https://arxiv.org/abs/0708.1169) analyze the
two-dimensional axisymmetric Ernst equation in Weyl coordinates. The
three-dimensional stationary quotient here permits a purely transverse
first covector jet. In particular the ordinary leading scalar term need
not be a power of a planar complex coordinate. A local example is

    g = 2 dt dz + dx² + dy² + x² dt dy + (y z + x⁴/6) dt²
    ψ = ±(x z − y x³/6),     T = ∂t.

Direct substitution gives Ric = 0. The quadratic part is z times a
complex linear form in x,y. On a spacelike section t = c z, c > 0,
the radial lift at zero changes z by O(|(x,y)|³), missing this quadratic
order on the central disk. For an arbitrary n ≥ 2 the vacuum metric

    g = 2 dt dz + dx² + dy² + Re((x+i y)^n) dt²

has twist ±Im((x+i y)^n) up to translation. The smallest admissible
exponent is n, so there is no universal exponent. In both examples the
regular portions of the stationary limit are noncharacteristic and no
local Killing prehorizon passes through the origin. Conversely a parallel
null translation in flat spacetime gives a constant map everywhere and
illustrates the need for the local exception. These local tests and the
literature discussion are separate from the formal proof.

In the global setting the exception is related to the closedness theorem
[#1675](https://github.com/tomato414941/truth-mines/pull/1675) and the
exclusion theorem of Chruściel and Galloway
([1004.0513](https://arxiv.org/abs/1004.0513)). A dimension bound on an
Ernst fiber alone does not imply openness, as even the smooth map
(x,y,z) ↦ (x²,y²) shows. The present theorem concerns the singular
stationary limit, excluded by regularity hypotheses such as (E) of
[Alexakis](https://arxiv.org/abs/2612.32747).

## Files

[Sample](Sample.lean), [Bounds](Bounds.lean), [Leading](Leading.lean)
prove the order estimates. [Frozen](Frozen.lean), [Scalar](Scalar.lean),
[Capture](Capture.lean) give the two alternatives.
[Normal](Normal.lean), [Growth](Growth.lean) and [Graph](Graph.lean)
construct the continuous disk. [Winding](Winding.lean) and
[Image](Image.lean) prove the image inclusion.
