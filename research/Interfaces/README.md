# Killing germs across interfaces

This is a paper argument for smooth Lorentzian metrics. It includes a sufficient criterion for global rigidity in dimension five. It does not deduce the criterion from the black-hole hypotheses alone.

## The global result

Take the vacuum domain of outer communications $D$ with the end and regularity hypotheses of [Continuation](../StationaryLimit/Continuation.md), in dimension $d\ge4$. Let $T$ be its complete stationary field and suppose the horizon rotates. Write
$$
 X=g(T,T),\qquad P=\{X<0\},\qquad J=D\setminus\overline P.
$$
Let $k(p)$ be the dimension of the vector space of all Killing germs at $p$ and
$$
 F=\{p\in D:\ k\text{ is not locally constant at }p\}.
$$
Use the full jets of the fields, including their first derivatives, when computing $k$. The rank of their values can drop even for an analytic metric.

**Theorem.** Assume the following two conditions.

1. In every nonempty open subset of $J$ there is a point with a neighborhood carrying Killing fields whose span is a regular timelike distribution with integrable orthogonal complement. Here timelike means containing a timelike vector. One may use a different family on each neighborhood.
2. Away from a relatively closed set $Z$ of codimension at least three in the sense specified below, $F$ is locally contained in a finite union of smooth hypersurfaces with pairwise distinct tangent hyperplanes at intersections. Containment suffices. No non-null condition on the hypersurfaces is imposed.

Then $F$ is empty. Every Killing germ on $D$ extends uniquely to a global field. There is an effective isometric circle commuting with $T$.

For condition 2 it suffices that $Z$ be covered by countably many images of smooth maps from manifolds of dimension at most $d-3$. One can take $Z=\varnothing$. A version of condition 1 allowing nonintegrable orthogonal complements is given below.

These hypotheses concern local symmetry and its possible failures. They allow whole open pieces of smooth hypersurfaces as possible interfaces, including crossing null sheets. There is no specified circle acting on any prescribed open set. On the other hand, condition 1 gives substantial symmetry in the ergoregion. For instance a single rotation commuting with $T$ need not give an integrable orthogonal complement in dimension five. We have no reason to assume finite smooth interfaces for a general smooth solution. The theorem does not settle the unrestricted problem.

## Proof

On the complement of $F$, the attainable Killing jets form a parallel subbundle with flat induced connection. On any simply connected open subset there, a basis of germs extends to a basis of fields by Killing transport. Also, $P$ is analytic by strict stationarity and vacuum, so $F\cap P$ is empty. The stationary flow preserves $F$ and $F$ is closed. These facts and the global end assumptions are detailed in [Continuation §§1–2](../StationaryLimit/Continuation.md).

* [One-sided realization](Realization.md) shows how to realize formal Killing fields at an interface using a transverse symmetry, a timelike symmetry or a simple loss of timelikeness on the side being entered. The opposite side may have different symmetries. A linear algebra argument along normal geodesics handles integrable orthogonal complements. Consequently every relatively open smooth hypersurface part of $F$ is null.
* [Corners](Corners.md) excludes a pair of null half sheets ending at one another with neither sheet continuing. In brief, the fields from the three connected sectors extend into the fourth by a wave and transport estimate. Any increase of germ dimension inside the fourth sector would force every field on the other side to be tangent to both faces. This would prevent a timelike span in an open set of timelike normal geodesics. The remaining configurations have an entire local null sheet through the point, except on a set covered by countably many smooth images of dimension at most $d-3$.
* [Passage of causal curves](Passage.md) treats stationary closed sets with precisely this local property. Generic timelike homotopies avoid the exceptional set. The time-of-flight argument excludes a nonempty such $F$.

For the last step, a nonempty $F$ entirely inside $Z$ would be removable by the parallel subbundle lemma of [Continuation §2](../StationaryLimit/Continuation.md) if $Z$ were made of embedded lower-dimensional patches. To include arbitrary smooth images one may instead use the direct path argument of [Corners §1](Corners.md). It shows that the null sheet points outside $Z$ are dense in any nonempty $F$.

With $F$ empty, simple connectedness gives global continuation of every germ. Rotation makes $\{X>0\}$ nonempty. By condition 1 some timelike field there is independent of $T$. The jet bracket, completeness and compactness arguments of [Continuation §§3–4](../StationaryLimit/Continuation.md) give a circle.

## A version allowing twist

The proof needs density of points with some timelike Killing germ in $J$. In addition it needs the exclusion of a smooth timelike patch of $F$ inside $J$. For this second requirement one may replace integrability in condition 1 by the following test at each proposed such patch. On each side and in every subpatch there is a point where the one-sided algebra, continued up to the patch, satisfies at least one of the following tests.

* Some field is transverse.
* Some field has timelike trace.
* Some field is null and nonzero at the point and the derivative of its squared norm strictly into that side is negative.

The tests involve independent choices on the two sides. Transversality is open. Where all fields are tangent on an open patch, the derivative condition works at null points which are limits of no timelike traces, by the Hessian argument of [Realization §3](Realization.md). The same local hypotheses with density in $J$ suffice in condition 1. No such extra tests are needed at the boundary of $P$.

## Other local results and scope

[Boost coordinates](Boost.md) treats formal Killing data on a nondegenerate one-sided Killing horizon by a corner estimate. It is separate from the global argument. It does not require a compact section or a bifurcation surface in the given spacetime. The result concerns extension into a side where the horizon generator is already Killing. It gives no extension into a side with no known symmetry.

[Tests on smooth vacuum metrics and corners](Tests.md) record limitations of the arguments. The analytic alternative in [Derivative bounds](Derivatives.md) gives a curvature criterion with no continuous choice of timelike jets. The geometric implications use ordinary smooth or analytic arguments. No formal verification of the geometric statements is claimed.
