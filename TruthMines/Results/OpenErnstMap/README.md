# Quantitative openness at the critical stationary limit

[Statement](Statement.lean) and [solution](Solution.lean) for
`TruthMines.Results.OpenErnstMap.critical_ernst_open`.

Let T = ∂t be the nonzero stationary Killing vector on a smooth four-dimensional vacuum
chart, X its squared norm and ψ a local twist potential in the orientation and normalization of the statement. At every point
where X = 0 and dψ = 0, except on local Killing prehorizons, each
sufficiently small spatial ball of radius r maps by (X,ψ) onto a set
containing a ball of radius c r^N about the central value, for c > 0
and a positive integer N. These constants may depend on the chart and
point. Equivalence of norms permits the use of the 1-norm on the target
and the coordinate sup norm in the domain. In particular each such point
can be approached on the stationary limit by twist values of both signs
relative to its own. The result imposes no condition on a single
separately selected branch of that limit.

The theorem concerns an arbitrary constant-time coordinate section of a stationary chart with T = ∂t
and g₀₃ > 0 at the given point, with no spacelike-section requirement. This last condition is obtainable by
permutation and choice of sign since T is null and nonzero. The
Papapetrou four-form specifies the twist with a choice of orientation,
as in [ErnstFiberRigidity](../ErnstFiberRigidity). Reversing the sign of
the potential makes no difference. No symmetry beyond stationarity,
regularity of the stationary limit, finite type, or analyticity is assumed.

## Proof

Write W = X + i(ψ−ψ(p)) in the twist convention of the statement.
Horizontally lift radial segments in the first two spatial variables to
the plane field ker(T♭) on the section. Write w = (x,y) for disk
coordinates, z for vertical displacement from this graph, λ for the
pullback of T♭ to the section, and c for the nonzero vertical component
of λ. Set F(w) = W(w,0), V(w) = ∂z W(w,0).

### A finite first jet

At the center the horizontal twist identities give dW + Kλ = 0 for the
fixed real K = −∂z X(p)/c(p). The vector U = (X,dW + Kλ) on the disk has
some finite positive order k. Its covector includes the transverse
derivative. Infinite order gives a prehorizon by the
[flat-center theorem](../ErnstFiberRigidity/Continuation.lean).
Use the disk system of
[StationaryPrehorizonClosure](../StationaryPrehorizonClosure) with
this same K. The height derivative minus the corresponding horizontal
lift coefficient is a pair D = (D₁,D₂) of order at least k+1. In fact
the radial derivative plus identity applied to D is O(|w| (|U|+|D|)),
which raises the estimate successively to order k+1. For smooth
coefficients a, B with Im a positive the equations are

    (∂x + a ∂y)U = O(|w|^k),
    (∂x + a ∂y)F = B Re F + (D₁ + a D₂) V.

Set A = a(0) and ζ = y−Ax. If u and (∂x + a ∂y)u are smooth and both
O(|w|^n) with n > 0, then u = b ζ^n + O(|w|^{n+1}).
For explicit control of derivatives of remainders the proof uses
successive samples on short intervals parallel to a fixed direction.
The mean value theorem supplies a small derivative between any two
well-separated samples with controlled values. Iterate, then move each
bound back to the starting point by downward induction from the bounded
higher derivative. Thus differentiation loses at most one order. Freeze
a, differentiate the frozen equation in y, apply induction and integrate
the resulting gradient estimate. This proves the monomial assertion.

### The three alternatives

1. If F has a first nonzero term through order k+1, it is such a
   monomial, by the scalar equation. When ∂z X(p) = 0 one has K = 0
   and V has order at least k, so this argument works through degree 2k.
2. If ∂z X(p) = 0 and F has no term through degree 2k, V must
   have order exactly k. Otherwise the two graph derivatives would
   imply U has order at least k+1. The differentiated system gives
   V = b ζ^k + O(|ζ|^{k+1}) with b nonzero. Take the continuous disk
   z = ε |ζ|^k. The uniform O(z²) remainder in W can contribute at
   degree 2k. Choose ε positive and small first to control it.
3. If ∂z X(p) ≠ 0 and F = O(|w|^{k+2}), the first term of the
   transverse component of dW + Kλ is again b ζ^k, b nonzero. In
   this case V(0) ≠ 0. The error D in the scalar equation must be
   retained. With ρ the metric volume density and C = ρ(p)/c(p)^3,
   the coefficient of the commutator of the two horizontal lifts on
   the disk is C Im(b ζ^k) + O(|w|^{k+1}). This follows from the
   vertical twist formula since the horizontal derivatives of X are
   O(|w|^{k+1}). The radial equation for D has leading right side
   (y,−x) C Im(b ζ^k). Thus, putting l = C ∂z X(p),

       (∂x + A ∂y)F = l ζ Im(b ζ^k)/(k+2) + O(|w|^{k+2}).

   Subtract an explicit polynomial primitive and apply the monomial
   assertion. For d = −l/(4 Im(A) (k+2)) ≠ 0, some complex e and
   q = b ζ^k the result is

       F = d |ζ|² (q − conjugate(q)/(k+1)) + e ζ^{k+2} + O(|ζ|^{k+3}).

   The imaginary part of the homogeneous term has both signs. Add its
   values at ζ and αζ for α = exp(iπ/(k+2)). The e terms cancel and
   1+α^k ≠ 0, so the sum takes both signs. This gives two points at
   scale r with opposite imaginary parts of magnitude at least δ r^{k+2}.
   Use X as a coordinate by the inverse function theorem. Changing X to
   any prescribed value of size at most r^{k+2} costs O(r^{k+2}) in
   position and o(r^{k+2}) in ψ since dψ(p) = 0. Use the intermediate
   value theorem on the intervening planar ball at this fixed X.
   This also explains the occurrence of a biharmonic leading
   polynomial without appealing to analytic or formal preparation.

In alternatives 1 and 2 the selected disk gives a continuous function
on every small circle |ζ| = r differing from b′ r^m ζ^n by at most half
its modulus, where b′ is nonzero, n > 0 and m ≥ 0. A missed target of
modulus less than |b′| r^{m+n}/2 would give a continuous logarithm of
the difference divided by b′ r^{m+n} on the disk of radius 2r. The
cosine of its imaginary part minus n times the angle would be positive
on the circle of radius r, contradicting the intermediate value
theorem. In all cases the selected spatial points are within O(r) of p.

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
order on the central disk. At x=z=0 and y≠0 in this same solution, dψ=0
and dX=y dz is nonzero. On X=0 the twist has leading cubic term −yx³/6.
This is the third, nonzero-norm-gradient case of the theorem. For an arbitrary n ≥ 2 the vacuum metric

    g = 2 dt dz + dx² + dy² + Re((x+i y)^n) dt²

has twist ±Im((x+i y)^n) up to translation. The smallest admissible
exponent is n, so there is no universal exponent. In the first
example, a prehorizon through zero would have zero surface gravity.
The nonzero horizontal derivative of dW at zero rules this out by the
vacuum zeroth law. In the second example the regular pieces of the
stationary limit are timelike. Conversely a parallel
null translation in flat spacetime gives a constant map everywhere and
illustrates the need for the local exception. These local tests and the
literature discussion are separate from the formal proof.

In the global setting the exception is related to the closedness theorem
[#1675](https://github.com/tomato414941/truth-mines/pull/1675) and the
exclusion theorem of Chruściel and Galloway
([1004.0513](https://arxiv.org/abs/1004.0513)). A dimension bound on an
Ernst fiber alone does not imply openness, as even the smooth map
(x,y,z) ↦ (x²,y²) shows. The present theorem concerns a case not covered by the nondegeneracy hypothesis (E) in
[Alexakis, arXiv:2612.32747v1, Lemma 3.2](https://arxiv.org/html/2612.32747v1).
The regularity in that lemma, and in [Radu, arXiv:2609.23872v3, Lemma 2.2](https://arxiv.org/html/2609.23872v3),
is unavailable at points where the twist covector vanishes. Here the quantitative
image ball is proved at every such non-prehorizon point, whether dX vanishes or
not. This advances the local analysis needed to understand failure of (E), not
a proof that (E) holds or that compact ergosurface components cannot exist.
The full dψ=0 hypothesis is essential even in flat spacetime. For an
illustrative independent coordinate check, take

    g = 2 dt dz + (dx − y dt)² + (dy + x dt)² + 2 z dt².

This is the flat metric 2 dU dV + dP² + dQ² in the coordinates
U=−z exp(t), V=exp(−t), P=x cos(t)−y sin(t), Q=x sin(t)+y cos(t).
Here X=2z+x²+y², and the volume-normalized four-form in the statement
gives ψ=x²+y²−2z up to an additive constant (and orientation reversal).
At the origin both gradients are nonzero with dψ=−dX; (E) fails.
On X=0, ψ=2(x²+y²) has a strict minimum on the constant-time section,
so the joint map is not locally open. Moreover
T♭∧dT♭=2 dz∧dx∧dy at the origin, which precludes a smooth Killing
prehorizon there. This coordinate example is a paper comparison, not
an additional machine-checked headline.

In particular the theorem does not assert regular preimages, connected
one-sided arcs, or openness in a chosen complementary sector. The additional
fiber-covering theorem is proved separately in [ErnstFiberRigidity](../ErnstFiberRigidity).

The closest classical comparison is Chruściel–Greuel–Meinel–Szybka,
[Theorem 5.6](https://arxiv.org/html/gr-qc/0603041v2), which classifies
the leading two-dimensional Weyl-base polynomials. The displaced-disk and
nonzero transverse-norm cases here arise without axisymmetry or a given
finite-order jet. The finite jet is derived using the existing flat-cylinder
estimate of [#1723](https://github.com/tomato414941/truth-mines/pull/1723);
finite order of X alone would not give the image ball for the pair (X, ψ).

A substantially stronger global classification is claimed by Dehao Lin,
[Theorem 1.2, *Classification of Smooth Stationary Einstein–Maxwell Black Holes in Four Dimensions*](https://github.com/LeoLam233/einstein-maxwell-black-holes/blob/ac84bdc014bfad2a01b9e24c619d36029f6d975c/02-exterior-classification/exterior-classification.tex#L124-L222)
([Hexagon manuscript 2612.08140v1](https://hexagonmath.org/abs/2612.08140v1)).
The [public Lean theorem `c30r_exterior_classification`](https://github.com/LeoLam233/einstein-maxwell-black-holes/blob/ac84bdc014bfad2a01b9e24c619d36029f6d975c/02-exterior-classification/lean/src/Main/C30RPaperClassification.lean#L28-L49)
asserts a classification under a complete stationary field, inherited Maxwell
stationarity, an asymptotically flat end, globally hyperbolic exterior, and
original acausal spacelike compact-core cut hypotheses. The author reports
Lean verification; the source and the theorem statement were inspected,
but the complete external proof has not been independently rebuilt or audited
here. If correct, its vacuum specialization resolves that global exterior
classification, so no unresolved-global-classification claim is made on
the basis of the local analysis here. Neither the global assumptions nor
the global conclusion applies to arbitrary local stationary charts.

Literature and prior formalization scope checked on 2026-12-28: primary
sources identified above, recent smooth uniqueness work including
[Huang–Li–Li–Zhu, arXiv:2611.16853v1](https://arxiv.org/abs/2611.16853),
topic-scoped public literature and repository searches, and upstream
open/recent pull requests. No prior theorem implying this exact unrestricted
local image estimate was identified in the accessible material. The scope
of the searches is not exhaustive, and the global uniqueness problem is
not claimed to be settled by this work.

## Files

[Sample](Sample.lean), [Bounds](Bounds.lean), [Leading](Leading.lean)
prove the order estimates. [Frozen](Frozen.lean), [Scalar](Scalar.lean),
[Capture](Capture.lean), [Pole](Pole.lean) handle the disk system.
[Late](Late.lean) isolates the transverse term.
[Curvature](Curvature.lean), [Radial](Radial.lean) and [Source](Source.lean)
control the angular error. [Polynomial](Polynomial.lean), [Profile](Profile.lean)
and [Signs](Signs.lean) compute the two frequencies. [Rectify](Rectify.lean),
[Change](Change.lean) and [Transfer](Transfer.lean) treat nearby norm levels.
[Normal](Normal.lean), [Growth](Growth.lean), [Graph](Graph.lean) and
[Winding](Winding.lean) give the other two alternatives.
[Image](Image.lean) assembles the result.
