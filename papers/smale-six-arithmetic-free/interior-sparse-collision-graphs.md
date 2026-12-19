# Sparse collision graphs

Author continuation of interior-collision-graph-endgame.md. The
collision graph is the union of distance zeros at *all* places of a
physical component, equivalently the graph of its nonconstant
distances. All force and potential arguments below are on the
physical real arc; no signs of complex residues are assumed.

## One moving point cannot persist

If all but one body are fixed after a direct isometry, choose any
fixed body p. The normalized force equation including the centre
term requires that the one moving point X satisfy

    (X-p)(|X-p|^(-3)-1/M) = constant vector.

The positive moving mass has been divided out. If the constant
vector is nonzero, X lies on a fixed line through p; the scalar
function s/|s|^3-s/M is strictly decreasing separately on both
half-lines and hence allows at most two locations. If the constant
is zero, X lies on the circle about p of radius M^(1/3).
Using two distinct fixed bodies gives only finitely many X
(either one finite condition or intersection of distinct circles).

## Isolated label and at most six variations

An isolated collision-graph vertex is a point O with fixed
positive distances to every other body. Work relative to O. On
the other five labels, let H be the graph of constant distances.
Each connected component of H rotates as one fixed shape about
O: an edge with the two fixed radii fixes the cosine of the angle
difference, hence the angle difference is constant on a continuous
arc. This remains true for a collinear edge or singleton component.

If H is connected all positions are fixed up to a common rotation.
If H has exactly two components, their only possible motion is
relative rotation. This cannot preserve the positive Newtonian
potential U. With fixed multiplier U is constant on any physical
arc since U=I and d(U+I/2)=0. Let t be the relative angle.
The varying cross terms of U are positive multiples of

    (r^2+s^2-2*r*s*cos(t+phi))^(-1/2),   r,s>0.

If one such pair has equal radii, analytic continuation on the
maximal real interval avoiding collisions gives a divergence to
+infinity at an endpoint; positive terms cannot cancel. Otherwise
the sum is real analytic on the full circle. Write q=min(r,s)/
max(r,s) in (0,1); each unshifted reciprocal distance is a positive
constant times
(1-q*exp(it))^(-1/2)(1-q*exp(-it))^(-1/2).
Both Taylor sequences have strictly positive coefficients, so the
unshifted Fourier coefficient for every n>=1 is strictly positive
(the product series converges absolutely). After phases, pick
n>=1 with every cos(n*phi)>0: put the vectors of multiples
0,...,N^m of the m phases in N^m half-open torus boxes of width
2*pi/N, with N>4, and subtract two in the same box.
The real part of the combined nth coefficient is then strictly
positive, a contradiction. This eliminates two components for
any graph H, not just the sparse case.

Thus H needs at least three components. The fewest cross-component
edges on five vertices in at least three groups occurs at 3+1+1
and equals seven. Since these are all varying distances, an
isolated collision label implies at least seven varying distances.
This direction does not handle collision graphs with no isolated
label.

## Exact sparse classification and a force exclusion

If the graph has no isolated labels, the five-label-component
criterion forces it to be connected: a size-five component would
leave an isolated sixth vertex. A connected graph on six vertices
has at least five edges.

The companion verify-sparse-collision-graphs.py checks every
connected labelled graph with five or six edges (1296 and 3660,
respectively). Start with each fixed-distance edge as an anchor
pair. Repeatedly fix any point having two fixed distances to
already fixed distinct points: the two circle intersections are
finite and the arc is continuous. If at least five bodies are
fixed, the previous single-moving-point argument finishes.
All 1296 five-edge cases are eliminated. Six-edge residuals are
60 labelings of C6 and 180 labelings of a 4-cycle bearing leaves
at opposite vertices. All enumerations are exact; the script
checks these counts and their underlying graph types.

For the latter residual, let fixed leaves L,K have varying
neighbours P,Q, respectively; L and K are the anchor pair.
The two other labels on the 4-cycle have fixed distances to
both leaves, so they are fixed as well. By the opposite-vertex
description P,Q have fixed mutual distance, and K-P and L-Q
also have fixed distances. Let r=|P-L| vary and take a place of
its actual signed distance curve with r=0. The complex vector
P-L has finite entries there: placing L=(0,0), K=(D,0) with
D>0, its first entry is (D^2+r^2-r_KP^2)/(2D), and
its second entry has finite square r^2 minus the first square.

Dot the Newton equation at L (including its centre term) with
P-L. The P term is m_P*(1/r-r^2/M) and must diverge.
The Q term stays finite, since its dot numerator is
(r^2+r_LQ^2-r_PQ^2)/2 and its force scalar is constant.
Every other term stays finite because its vector and force
scalar are constant and P-L is finite. Identities extend from
the real subarc to this same complex distance/coordinate curve
in the fixed anchor gauge. This contradicts the pole.

Therefore any hypothetical physical curve with at most six
varying distances has precisely six and its collision graph is
C6. In this residual case the fixed graph is the triangular
prism: two fixed triangles with three matching bars. The
possible exceptional self-motions of a planar 3-RPR linkage
cannot be ruled out by two-circle propagation. The fixed
physical inertia gives an additional fixed length between the
two triangles' weighted barycentres, since their internal
second moments are fixed. If the relative orientation is
constant, this is a pure circular translation and the same
positive Fourier argument excludes it (zero-radius offset
terms are simply constants). If the barycentres coincide, a
relative rotation has the previous Fourier exclusion. The
remaining obstacle is a moving relative orientation with
nonzero fixed barycentre separation satisfying the three bars
and Newtonian forces. The author graph and analytic arguments
here have not been independently reviewed.
