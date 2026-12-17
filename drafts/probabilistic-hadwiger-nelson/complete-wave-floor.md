# Defect floor for complete six-colour waves

[O'Neill, Kirkby, Astra and Fable, *Six colours suffice for every
unit-distance graph with at most 10,689 vertices or 245,510 edges*,
24 November 2026](https://charlesponeill.com/maths-releases/hadwiger-nelson/hadwiger-nelson.pdf)
construct a periodic six-colouring with average monochromatic
unit-edge probability below \(4.07715\cdot10^{-6}\). This is an
upper bound on defect, not a proper six-colouring. Below we give a
matching-to-within-0.18% lower bound for their complete wave family,
including arbitrary measurable profiles. The family under
consideration is their Definition 4 with \(H=1/2\), \(\ell=0\),
\(9/10\le x\le1\), \(4/5\le r\le1\), and symmetries (W1), (W2)
almost everywhere. The endpoint relaxation here can only help
minimization. Other six-colour geometries are not covered.

**Theorem.** Every such complete wave has average monochromatic
unit-edge probability at least \(4.07\cdot10^{-6}\).

## Exact height objective

Let \(P(\theta)\) denote the monochromatic probability for a unit
displacement with argument \(\theta\), averaging over a period.
O'Neill et al.'s Lemma 10 gives, for \(0\le\theta\le\pi/2\),
\[
 xH P(\theta)=\gamma(\cos\theta,\sin\theta)
       +\gamma(2x-\cos\theta,|3/4-\sin\theta|),
\]
where \(\gamma(D,\delta)\) is the tile covariogram. The formula
extends to the measurable widths above by the same slicing
argument: each colour is a translate of the tile or reflected tile
over the fixed wave lattice; same-colour overlaps can only be from
one tile or a tile in the immediately adjacent column at the
indicated height. Boundary cases at equality have zero area.
The average probability is \(2/\pi\) times the integral in
\(\theta\) on that quadrant.

The slice bound in the proof of their Proposition 13 is actually
an equality here. A slice overlap at source height \(y\) and
vertical offset \(\delta\le y\) is
\(\min((r(y)-D)_+,r(y-\delta))\). For the first term a nonempty
height overlap requires \(\sin\theta\le1/2\), so \(D\ge\sqrt3/2\)
and \((r(y)-D)_+<4/5\). For the second term \(D\ge4/5\), so
\((r(y)-D)_+\le1/5\). Thus there is never clipping by the target
width. Moreover the second hinge vanishes if \(\sin\theta>3/5\),
so \(|3/4-\sin\theta|\le y\) can be replaced inside the integral by
\(\sin\theta\ge3/4-y\). Put
\[
 \begin{split}
 F(x,y,a)={}&\int_0^{\arcsin y}(a-\cos\theta)_+\,d\theta\\
 &+\int_{\arcsin(3/4-y)}^{\pi/2}(a-2x+\cos\theta)_+\,d\theta .
 \end{split}
\]
Then the exact objective is
\[
 \overline p=\frac4{\pi x}\int_0^{1/2} F(x,y,r(y))\,dy .
\]
No smoothness or role of piecewise-linear breakpoints is used.

For \(0\le y\le1/8\), fold the height integral into the four
arguments \(y,1/2-y,1/4-y,1/4+y\). At the first two heights the
width is \(a=r(y)\), and at the other two it is \(2x-a\).
For fixed \(x\), these heights may be optimized together pointwise
over \(2x-1\le a\le1\). This is a convex scalar optimization,
since the hinge is convex in its affine argument. The integrated
optimal numerator is convex in \(x\) by joint convexity and the
convex height-wise feasibility constraints. This explains why the
experimental search can use univariate convex minimization at each
height and then search \(x\); the theorem does not rely on that
optimization succeeding.

## Certificate

Partition the base interval \([0,1/8]\) into \(N=32768\) equal
cells. In each cell, for each of its four corresponding height
ranges choose a rational test interval inside each of the two
angle integrals (allowing an empty interval). The first test
interval must end at an angle whose sine is at most the minimum
height in that range. The second must begin at an angle whose
sine is at least \(3/4\) minus that minimum height. Thus the
chosen intervals are valid simultaneously for every height in the
cell. On each they give affine lower bounds: simply use the
unclipped integrand. Nothing requires it to be nonnegative for
other choices of \(x,a\).

All endpoints are integer multiples of \(10^{-12}\). Trim the
intervals so the total length in the first two height ranges
equals the total length in the other two. Then the coefficient of
the unknown width \(a\) cancels identically, cell by cell. The
remaining terms are affine in \(x\), with constant contribution
given by sines at interval endpoints. Directed truncation of the
alternating Taylor series, in integer units of \(10^{-28}\), both
checks the required height inequalities and bounds the affine
constant from below. The result is a single certified affine
minorant \((A x/10^{12}+B/10^{28})/(8N)\) for the height
integral. After division by \(x\), the minimum of the minorant
on \([9/10,1]\) is at an endpoint; use \(355/113>\pi\) in the
final comparison. These last comparisons are integer arithmetic.

Run the certificate with no external dependencies:
\`\`\`sh
node drafts/probabilistic-hadwiger-nelson/verify-complete-wave-floor.cjs
\`\`\`
nonempty intervals and certified the claimed threshold; the
rational affine bound before replacing \(\pi\) corresponds to
approximately \(4.07208958\cdot10^{-6}\). The floating-point
optimization and inverse trigonometric calls in the program
merely propose intervals; none can make the checker accept an
invalid lower bound.

For a partial wave with blank density \(\beta\) in the same family,
filling its blank strips by the complete wave with the same
\(x,r\) changes edge outcomes only if some endpoint was blank,
an event of probability at most \(2\beta\). Thus its defect
plus \(2\beta\) is at least \(4.07\cdot10^{-6}\). Neither
more complicated profiles in this fixed geometry nor partial
profiles with vanishing holes can produce the defect-zero
sequence that would imply a proper six-colouring by the
finite-witness duality. This is a restriction of the proposed
approximation route, not a lower bound for arbitrary
periodic or arbitrary measurable six-colourings.
