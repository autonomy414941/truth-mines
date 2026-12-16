# The exact quarter-mass resonance: a global residual condition

This is not a finiteness proof. It supplements the fixed-valuation
certificate in corrected-proof.tex. Use p=7 or 31 and
\[
 m=(1,1,1/4,p u,p^{12}v,p^{144}w)
\]
with rational positive p-adic units u,v,w. The fixed triple satisfies
both of the signed-triangle resonances in fixed-three-generic-addendum.md.

## Routes that fail and the surviving signature

The mixed-tree proof remains valid for these fixed residues:
both 1 and 1/4 are squares in the prime field, -1 is not, and
every sum of a nonempty subset of (1,1,1/4) is a unit. It follows
that at a place where the primary valuation detects either a zero
of a distance or a pole of a coordinate product \(z_iw_i\), the
selected graph contains the fixed triangle. The three fixed
distances therefore have equal, strictly positive primary order.

The no-shared-depth fourth-root test genuinely has a
solution in this case. Normalize \(u_{12}=1\). Both remaining
fourth-root magnitudes are \(1/2\), up to fourth roots of unity.
Since -1 is nonsquare in the two prime fields, residues along
the real and imaginary axes cannot cancel. The only possible
signs summing to zero are both negative. Thus
\[
 \mathrm{res}(r_{13}/r_{12})
 =\mathrm{res}(r_{23}/r_{12})=-1/2
\]
in the composite valuation. These are finite-field residue
identities, not equalities of the rational functions.

If an auxiliary depth is shared, the cube condition forces the
nonzero auxiliary labels to be the two unit-mass labels. Indeed
for \(a=1/4,b=1,c=1\) the cube identity difference is
\(-33248961/80^3\), nonzero modulo both 7 and 31. When
\(a=b=1,c=1/4\), setting \(u_{12}=1\) gives \(x^3=y^3=-1/8\)
and \(x+y=-1\). Either \(x=y\), giving \(-1/2\), or the difference
of cubes gives \(xy=1\); the sum of cubes would then be \(2=-1/4\),
impossible at these primes. The same distance residues follow.
The modified Roberts signed *static* three-body component actually
has these leading data. Therefore the local coefficient tests
alone cannot remove this case; using the physical r-sign on a
real arc is not valid at a nonreal boundary place.

## Pole alternative

For an infinite signed fibre some distance is nonconstant, so some
distance has a zero on the smooth projective model. The previous
signature implies \(r_{12}\) is nonconstant. At any pole of \(r_{12}\)
the signature therefore cannot apply. Consequently no distance
vanishes there and every \(z_iw_i\) is regular. This is a global
consequence of excluding the mixed trees even on the resonance.

At such a pole, rotate algebraically on a finite cover if needed
to balance the primary depths of the two coordinates, so that
both minima are \(-g<0\). The sum of their old minima was negative
because \(r_{12}^2=z_{12}w_{12}\) had a pole. Let \(Z,W\) be the
body sets attaining the respective minima. Each has at least
two labels by the appropriate centre equation, and they are
disjoint because each coordinate product is regular.
For any two bodies of \(Z\), the z-difference has depth at least
\(-g\) and the w-difference at least \(g\), hence the distance
has order zero since no distance vanishes. In fact those two
differences have depths exactly \(-g,g\). Likewise for \(W\).
Between a label in \(Z\) and one in \(W\), both differences
have depth \(-g\), hence the distance has a pole.
A body outside \(Z\) which has w-depth at least \(g\) can attach
to \(Z\) by finite distances; there can be at most one such
outside body because the mutual distance of two of them would
be a zero. The analogous bound holds for \(W\).

## Energy excludes a 3+3 escape in a small positive mass box

In addition to the p-adic assumptions, impose
\[
 m_4/\epsilon\in[1,1.1],\quad
 m_5/\epsilon\in[2,2.1],\quad
 m_6/\epsilon\in[3,3.1]
\]
with sufficiently small positive \(\epsilon\). Every positive
real interval contains positive rationals with any prescribed
valuation at a fixed prime (use large denominators prime to
that prime and numerators in a fixed unit residue class).
Thus these are nonempty conditions.

If a hypothetical infinite physical fibre exists, choose an
irreducible signed curve in a component containing positive
physical points. The potential \(U=\sum_{i<j}m_im_j/r_{ij}\)
is constant and real positive there. Indeed in characteristic
zero, the normalized force equations give \(U=I\)
where \(I=\sum m_i z_iw_i\), and differentiating along the
component gives \(\mathrm dU=-\frac12\mathrm dI\). On its
physical points, put \(A=\sum_{i<j} m_im_j\), \(M=\sum_i m_i\).
Jensen's inequality on the distance squares gives
\[
 U\ge A(A^{-1} M I)^{-1/2},\qquad U\ge A/M^{1/3}.
\]
As \(\epsilon\to0\) this lower bound tends to
\(1.5/(2.25)^{1/3}\).

Suppose at the chosen \(r_{12}\)-pole there are exactly three
labels in each of \(Z,W\). Then all labels are in the two
sets. Rescale coordinates in each set by the powers \(s^g,s^{-g}\)
(or reversed in \(W\)) of a local parameter. The resulting
leading signed distances inside each set are finite nonzero;
interactions from the other set have force order \(2g\) in both
coordinates, strictly after the respective leading orders
\(-g,g\). Thus each set has an honest normalized signed
three-body limit. Inter-set reciprocal distances contribute
zero to the constant potential. In each cluster the potential
limit is a characteristic-zero signed three-body potential,
not a real one. Since \(r_{12}\) has a pole, the two mass-one
labels must be in different sets.

The following direct three-body calculation applies uniformly
along any sequence of such boxes with \(\epsilon\to0\).
For a noncollinear signed three-body configuration, the weighted
Laplacian acts as the identity on the two-dimensional
mass-centred subspace (the two coordinate vectors span it).
Hence every \(r_{ij}^3=M_{\mathrm{cl}}\). The limiting potential
is bounded in modulus by the contribution \(ab/(a+b)^{1/3}\)
of the two fixed masses if there are two, and tends to zero
if there is just one.

For a collinear signed configuration, translate and choose scalar
coordinates \(0,d,du\), with signed distances
\(d,sdu,td(u-1)\) for \(s,t\in\{+1,-1\}\).
For masses \(a,b,c\) the two force differences give
\[
\begin{aligned}
 d^3&=a+b+cs/u^2-ct/(u-1)^2,\\
 ud^3&=b+(a+c)s/u^2+bt/(u-1)^2.
\end{aligned}
\]
Eliminating \(d^3\) gives the polynomial
\[
 [(a+b)u-b]u^2(u-1)^2+(cu-a-c)s(u-1)^2+(-cu-b)tu^2=0.
\]
Its leading coefficient stays nonzero as long as \(a\) is
fixed positive. If \(a,b\) are fixed and \(c\to0\), the limiting
values of the polynomial at 0 and 1 are nonzero, so bounded
roots stay away from both. Then \(d^3\to a+b\) and
\(\lvert U_{\mathrm{cl}}\rvert\) tends to at most
\(ab/(a+b)^{1/3}\).

If only \(a\) is fixed, both \(b,c\to0\), and the limit
polynomial is \(a(u-1)^2(u^3-s)\). The roots stay bounded
away from 0. Unless \(u\to1\) the potential tends to zero
immediately. With \(\delta=u-1\to0\), the exact identity is
\[
 \delta^2\bigl[
  \delta(a+b+cs/u^2)-a(s/u^2-1)
 \bigr]=t[(b+c)+c\delta].
\]
For \(s=+1\) the bracket is \(3a\delta(1+o(1))\), giving
\(\lvert\delta\rvert\asymp\epsilon^{1/3}\) and \(d^3\to a\).
For \(s=-1\) the bracket tends to \(2a\), giving
\(\lvert\delta\rvert\asymp\epsilon^{1/2}\) and
\(d^3=a(b-c)/(b+c)+o(1)\), bounded away from zero because the
real light ratios lie in disjoint ranges. In either case
\[
 U_{\rm cl}=\frac{ab+acs/u+bct/(u-1)}{d}\ \longrightarrow\ 0.
\]
The arguments pass to subsequences to keep signs constant;
all finite choices of signs and label placements are covered.

Thus the limiting constant potential for the two three-body
sets has modulus at most
\((1/4)/(5/4)^{1/3}\), because the only possible surviving
fixed binary within a set pairs a mass 1 with the mass 1/4.
This is strictly below the physical Jensen lower bound.
A sequence of arbitrarily small boxes admitting a 3+3 pole
would contradict the gap, showing that such a pole is
impossible for all sufficiently small boxes.

## Remaining blocker

This eliminates the pure 3+3 escape, but not the 2+4, 2+3+1,
or 2+2+2 supports. With a middle body a normalized leading
equation from a different scale can feed into its finite
distances; one may not replace those components by genuine
CCs without proving the missing balances. With four extreme
bodies a signed four-body potential bound with up to two fixed
heavy masses and vanishing lighter masses is needed. Neither
bound follows from a generic-finiteness result or from
nonnegativity of physical distances at a complex pole.
