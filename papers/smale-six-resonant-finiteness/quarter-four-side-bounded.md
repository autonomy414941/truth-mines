# Four-label side at the quarter resonance: bounded-limit and slope tests

This note continues the quarter-mass obstruction and the middle-body
balances. It does not settle the unbounded complex four-body limit
or the noncollinear partially forced side. The new tests concern
the *physical* original curve, for which the complexified potential
is constant and greater than its physical Jensen lower bound.

## 1. Uniform control of collinear signed clusters

Let positive masses stay bounded, some tending to zero, and let
\(x_i\in\mathbb C\) be the scalar coordinates of a collinear signed
normalized configuration, with \(\lambda=1\), weighted centre zero
and signed distances \(\pm(x_i-x_j)\). These scalar coordinates
are bounded uniformly along any such sequence (any fixed number
of labels). Otherwise let \(L=\max_i|x_i|\to\infty\) and pass
to a subsequence where all \(x_i/L\) converge. Choose a class \(C\)
with a common limiting value \(\xi\ne0\), including exactly
those labels with this value. In the sum of the force rows
weighted by \(m_i\) over \(C\), all internal forces cancel.
Every external scalar separation is bounded below by a positive
multiple of \(L\), so the force sum is \(O(M_C/L^2)\), with
\(M_C=\sum_{i\in C}m_i\). But the weighted position sum divided
by \(M_C L\) tends to \(\xi\), using positive masses, even
when \(M_C\to0\). This is a contradiction.

When just one mass stays nonzero, the weighted centre and
\(U=I=\sum m_i x_i^2\) give \(U\to0\). When two masses
\(a,b>0\) stay nonzero, either the two heavy coordinates
coalesce (then \(U\to0\)), or their two limiting clusters have
distinct centres. Summing the rows over each cluster, internal
forces cancel, and light exterior contributions vanish.
The two heavy limits thus form a normalized signed binary and
\(\lim |U|=ab/(a+b)^{1/3}\). The same bound covers a collinear
four-label block with a missing coordinate row from an
attached middle body: the other coordinate equations are
complete. If \(w_i=\kappa z_i+\beta\), nonzero signed distances
imply \(\kappa\ne0\); translating \(w\) by \(-\beta\) yields
the second full set of equations by multiplying the first by
\(\kappa\). Signed distances and hence potential are unchanged.

Thus real light-mass ratios are not needed for the collinear
branch or the earlier 3+3 obstruction. A noncollinear signed
normalized three-body limit likewise has \(r_{ij}^3=M\) by
the two-dimensional mass-centred eigenvector argument.

## 2. Noncollinear honest four-body side with bounded positions

The following is a local limit statement with a genuine boundedness
hypothesis. Let the signed four-body configurations be noncollinear,
normalized with \(\lambda=1\), and suppose their complex
coordinates can be kept bounded by complex rotations. There are
at most two fixed positive masses; light masses tend to zero in the
original real boxes
\[
 m_4/\epsilon\in[1,1.1],\quad
 m_5/\epsilon\in[2,2.1],\quad
 m_6/\epsilon\in[3,3.1].
\]
If there is one fixed mass, \(U=I\to0\) by the centre equations.
With two fixed masses \(a,b\), the limit of \(U\) equals
\(\tfrac{ab}{a+b}r_{12,0}^2\) by the mutual-distance inertia
identity, with zero limit if \(r_{12,0}=0\).
The fixed unit-unit distance has a pole in the *six-body*
curve, hence a four-label finite-distance block cannot contain
both mass-one labels: \(a,b=1,1/4\).

The computation below shows that each nonzero limiting \(U\)
has modulus less than \(11/10\). For example, to formalize the
passage from a putative violating sequence, the existence of
a violating fibre with bounded coordinates and arbitrarily
small positive \(\epsilon\) is a first-order real statement
(the signed coordinates can be written in real and imaginary
parts). Transfer it to a real closed Puiseux extension with a
positive infinitesimal, where the signed coordinates lie in its
complexification. Equivalently use semialgebraic curve selection
and a Puiseux parametrization. The arc need not retain any
p-adic condition of the six-body sequence: this four-body test
relaxes those conditions. A heavy distance with nonzero limit
permits the bounded gauge based on its ordered pair. Normalize
the Puiseux order so \(\nu(\epsilon)=1\), and write the light
masses as \(u\epsilon(1+o(1)),v\epsilon(1+o(1))\).
The disjoint light boxes ensure \(u\ne v\). See Bochnak, Coste
and Roy, [Real Algebraic Geometry](https://doi.org/10.1007/978-3-662-03718-8),
for real closed transfer and semialgebraic curve selection.

### Dziobek rank-one equations

Writing \(M_\epsilon=\sum m_i\), the symmetric stress matrix with
off-diagonal entries
\(-m_i m_j(r_{ij}^{-3}-1/M_\epsilon)\) and row sums zero annihilates
\(\mathbf 1,z,w\). Their rank is three on noncollinear solutions.
Its rank is at most one, so (taking a square root algebraically)
\[
 r_{ij}^{-3}=M_\epsilon^{-1}+\alpha_i\alpha_j,\qquad
 \sum c_i=\sum c_i z_i=\sum c_i w_i=0,\quad c_i=m_i\alpha_i .
\]
If the stress is zero, the limiting fixed distance is binary.
Likewise if \(r_{12,0}^{-3}=1/(a+b)\), the limiting binary
energy is \(ab/(a+b)^{1/3}\). Assume instead that
\(\eta=\lim\alpha_1\alpha_2\ne0\). Let \(A_i=-\nu(\alpha_i)\)
(and \(-\infty\) for an identically zero entry). Then
\(A_1+A_2=0\), and the largest light exponent
\(L=\max(A_3,A_4)\) satisfies \(L-1\ge h=\max(A_1,A_2)\)
by the weighted stress centre.

In fact \(A_3=A_4=L>h+1\), and both light labels approach
the same isotropic corner of the rectangle spanned by the heavy
positions in z and w. To check this, any light label with
\(A_i\ge h+1\) has both heavy distances tending to zero, hence
approaches one of the two cross corners. Both heavy positions
are distinct in both coordinates, because the heavy distance
has nonzero limit. For \(h>0\), if \(L-1=h\) the leading stress
affine relation uses the more singular heavy and one or two
cross corners. These are either two distinct points or three
noncollinear points, so a relation with nonzero coefficient of
that heavy point is impossible. For \(h=0,L-1=0\), the leading
relation uses both heavies and at least one corner. The only
remaining possibility is two distinct cross corners, but their
mutual distance would then be nonzero, in conflict with
\(A_3+A_4>0\). If \(L-1>h\), the two dominant light coefficients
must have the same order and cancel to leading order. The
stress affine relation then forces their limiting positions
equal, proving the assertion.

Swap heavy labels and, if needed, exchange z and w to take
\(A_1=h\ge0,\ A_2=-h\), and the corner \((z_1,w_2)\).
For \(i=3,4\) the coordinate approach orders are exactly
\[
 p=\nu(z_i-z_1)=\tfrac23(h+L),\qquad
 q=\nu(w_i-w_2)=\tfrac23(-h+L).
\]
This follows from the Dziobek equations for the two heavy-light
pairs. Rewrite the stress relation relative to light label 4:
\[
 c_3(z_3-z_4)=-c_1(z_1-z_4)-c_2(z_2-z_4)
\]
and analogously for w. In w the smaller force order is
\(-h\), uniquely (compare \(h+q\)), so
\(\nu(w_3-w_4)=L-1-h\). In z compare the two orders
\((-h+p)\) and \(h\), which tie exactly if \(L=2h\).
The distance order \(\nu(r_{34})=2L/3\) now gives:
- \(L>2h\): \(L=3\);
- \(L<2h\): \(L-h=3/2\);
- \(L=2h\): \(L\le3\), allowing further cancellation
  in the z-relation.

If \(h>0\), in each branch the two heavy-1/light terms in the
potential are the unique group at the smallest, negative
order. Their order is \(1-(h+L)/3\); the heavy-2/light
order is \(1-(-h+L)/3\), the light-light order is
\(2-2L/3\), and the heavy binary order is zero.
The displayed cases and \(L>h+1\) give the strict comparisons.
Cancellation of the two leading terms requires the leading
ratio \(r_{14}/r_{13}=-v/u\). But the cubes of these distances
have leading ratio \(-v/u\), from \(c_3/c_4\sim-1\) and
Dziobek. Cubing \(-v/u\) would require \(u=v\), excluded
by the distinct light boxes. This contradicts bounded \(U\).
Hence \(h=0\) and \(L=3\).

### Surviving bounded corner and its exact potential bound

Write \(Z=z_{2,0}-z_{1,0}\ne0\), \(W=w_{2,0}-w_{1,0}\ne0\).
Let the finite nonzero heavy multipliers be \(\alpha_1,\alpha_2\)
(their leading coefficients here), and the light multipliers
be \(P\epsilon^{-3},Q\epsilon^{-3}\) to leading order.
Then \(uP+vQ=0\). Let \(x_i,y_i\) be the coefficients of
\(\epsilon^2\) in the light coordinate differences \(z_i-z_1\)
and \(w_i-w_2\). The metric and stress equations give
\[
\begin{gathered}
 uP(x_3-x_4)=-b\alpha_2 Z,\qquad
 uP(y_3-y_4)=a\alpha_1 W,\\
 (x_3W)^3=(\alpha_1P)^{-2},\qquad
 (-Zy_3)^3=(\alpha_2P)^{-2},\qquad
 [(x_3-x_4)(y_3-y_4)]^3=(PQ)^{-2}.
\end{gathered}
\]
Put \(t=x_4/x_3,\ s=y_4/y_3\), so \(t^3=s^3=(v/u)^2\).
Cubing and multiplying the difference equations and eliminating
\(P,Q\) gives the checkable identity
\[
 (\alpha_1\alpha_2)^2(ZW)^3
  =-(u/v)^2[(1-t)(1-s)]^3,\qquad
 \left(1-\frac{r_{12,0}^3}{a+b}\right)^2
  =-(u/v)^2[(1-t)(1-s)]^3.
\]
Here \(ZW=r_{12,0}^2\) and
\(\alpha_1\alpha_2=r_{12,0}^{-3}-(a+b)^{-1}\).

For \(\delta=v/u>0\), the complex cube-root phases give
\[
 \lvert 1-t\rvert,\lvert 1-s\rvert
 \le (1+\delta^{2/3}+\delta^{4/3})^{1/2}.
\]
Since \(\delta\in[1/3.1,3.1]\),
\(\delta^{2/3}+1+\delta^{-2/3}<4\). Taking absolute values in
the last identity gives \(\lvert r_{12,0}^3/(a+b)\rvert<9\).
Therefore \(\lim |U_4| < \tfrac14 9^{2/3}<11/10\).
The complementary binary side has limiting energy zero when
the four-body side carries both fixed masses; otherwise it
carries the fixed \(1,1/4\) pair and the four-body side
contributes zero. Either way this is below the six-body
physical lower limit \(1.5/(2.25)^{1/3}>11/10\).
This exhausts the **bounded-position honest** four-body side
in the small comparable unequal light-mass boxes, not all signed
four-body configurations.

## 3. The precise remaining one-sided attachment slope

Return to the original curve-place valuation with two sets
of sizes \(3,2\), balanced minima \(-g\). Suppose the sole
middle body \(K\) attaches to the three-body \(Z\)-side only.
Thus \(b_K\ge g\), \(a_K<g\). The opposite \(W\)-side is an
honest two-body limit. Its two leading w-coordinates \(y_j,y_k\)
are nonzero and \(m_j y_j+m_k y_k=0\). The incoming w-force
from them onto \(K\) has order \((g-3a_K)/2\).
Its leading coefficient is nonzero: cancellation between these
two terms would imply
\(m_j^2/y_j=m_k^2/y_k\) on squaring (their leading squared
distances have common factor \(-z_K\) times \(y_j,y_k\)).
The weighted centre would then give \(m_j^3+m_k^3=0\),
impossible for positive masses.

Internal w-forces and the tail coordinate itself have order at
least \(g\). If \(a_K>-g/3\), the sole earlier external term
contradicts the force equation. If \(a_K<-g/3\), the
external term is later and the four-label side is an honest
normalized signed block. Only \(a_K=-g/3\) can yield a
genuinely partially forced one-sided block. If the middle
attaches to both sides, this argument does not remove the
partial four-label block. All collinear four-label blocks,
including those partially forced ones, have already been
excluded by the first lemma in the small-light limit.

The concrete blockers are thus unbounded complex honest
four-body limits and noncollinear partial blocks at the
one-sided critical slope or with a double attachment.
No general positivity assumption on the signed four-body limit
has been used.
