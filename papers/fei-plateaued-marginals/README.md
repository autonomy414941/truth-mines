# Plateaued spectral marginals and a strict-gap formulation of FEI

We construct a Boolean plateaued sign with any specified dyadic
Fourier marginal. A cost identity yields a strict-gap reformulation of
unrestricted FEI inside these lifts, and a counterexample to obtaining
the gap from convex spectral tests alone. The unrestricted conjecture
remains open.

## Exact lift and its auxiliary price

Let p be a dyadic law on binary labels s, with denominator 2^D.
Write each p(s) as a sum of its distinct binary chunks 2^(-d);
the refined label is (s,j), with j indexing the chunks of this atom
from zero in decreasing order. Kraft equality gives a complete binary
prefix code for all chunks (start with shortest lengths, placing
consecutive intervals of the prescribed dyadic lengths). On a
2D-bit auxiliary cube the prefix fibers have the prescribed masses.
For y in the depth-d fiber of (s,j), set
F(x,y)=(-1)^(x dot (s,j)) h(y), where on that fiber h is a quadratic
bent sign on the next 2(D-d) free bits, independent of the rest.

Summing over x selects the refined label; on the prefix fiber the
first d Fourier bits are unrestricted and the bent part has flat
amplitude 2^(-(D-d)). Multiplying by the fiber mass gives absolute
amplitude 2^(-D) at each nonzero coefficient. Thus F is plateaued,
H(F)=2D, and the first label marginal is exactly p. The support of
the auxiliary spectrum given the refined label is a coordinate
subspace of dimension 2D-d. Therefore, if L=(s,j) is the refined
law, the total influence is exactly
I(F)=E_p |s|+E |j|+D-H(L)/2.
Use the usual binary encoding for j. The conditional chunk weights
decrease by a factor at least two, so Pr[j>=k | s]<=2^(-k);
E |j|<=E j<=1 and H(j|s)<=2 (use a unary code).

For any sign of the form (-1)^(x dot L(y)) h(y), its auxiliary
influence is at least H(L)/2, whether or not it is plateaued.
Indeed the signed function supported on each label fiber has
squared directional differences at least those of its indicator.
The Dirichlet normalization is one fourth, and edge isoperimetry
charges each fiber at least half its mass times the logarithm of
inverse mass. Distinct first frequencies sum these charges without
interference. A flat lift in this architecture with amplitude 2^(-D)
also requires D>=log2(1/a) on every nonempty fiber of mass a,
because no coefficient from that fiber can exceed a.

## Strict-gap reformulation

For a fixed nonconstant Boolean source f, let p be its squared Fourier
law and let P_t=p^t. Keep surprise values within t^(2/3) of tH(p),
round those atoms down to multiples of 2^(-D_t), where
D_t=ceil(tH(p)+2t^(2/3)), and place the residual at the zero label.
The rounded law p_t is exponentially close in t^(1/3) in total
variation by bounded-summand concentration and the cardinality
bound 2^(tH(p)+t^(2/3)) on the kept atoms. Entropy continuity on
an alphabet of at most 2^(nt) labels and the degree bound nt give
H(p_t)=tH(p)+o(t) and E_(p_t)|s|=tI(f)+o(t).
The rounded marginal is not asserted to be a Boolean spectrum.

The displayed influence identity gives, for these specific lifts,
H(F_t)/I(F_t) -> 4C/(C+2), with C=H(f)/I(f).
Thus a universal positive gap below four for the limiting ratios of
these canonical lifts is equivalent to unrestricted FEI. Potapov's
sharp upper bound four on all plateaued signs does not imply that
gap. In particular, the square root sensitivity cost of a truth-table
perturbation is not being used to flatten the source. The operation is
an exact marginal dilation with an explicitly charged auxiliary cube.

## Why convex response tests do not certify the source

Take 2l groups of r bits, l>=2, r a power of four. Independently
choose one bit per group. Form A from the first l chosen positions
and B from the rest. The AND sign of the two disjoint parities with
labels A,B has uniform Fourier law on {0,A,B,A+B}. Average these
laws over the choices. All constituent Boolean signs have the same
bias, degree histogram and influence. The resulting law p has:
- mass 1/4 at zero,
- mass 1/(4 r^l) at each transversal of either side,
- mass 1/(4 r^(2l)) at each union of two transversals.

Every atom is a square of a dyadic rational, H(p)=2+l log2 r, and
E|S|=l. Thus the ratio is unbounded even in a convex hull of actual
Boolean spectra with the same bias and degree histogram.

This law also passes two families of necessary tests after every
character modulation and invertible linear change. First, if s is
the signed center, the two-valued indicator hypercontractive estimate
has minority density b=(1-sqrt(p(s)))/2 and requires
E[rho^|L(S+s)| | S!=s] <= R_b(rho), where
R_b(rho)=(exp(2 log(1/b) rho/(1+rho))-1)/(exp(log(1/b))-1)
and the exponential and logs in this formula are natural.
At s=0 this affine noise inequality is linear in p at fixed bias and
passes by the convex mixture. At other centers b>=exp(-1) for r>=4.
Putting u=2 log(1/b) rho/(1+rho), the logarithmic derivative
rho (ln R_b)' is u/((1+rho)(1-exp(-u))) <=1, using
1-exp(-u)>=u-u^2/2 and log(1/b)<=1. Therefore R_b(rho)>=rho,
which bounds every nonzero-label spectral noise average in any basis.

Second, each signed directional test requires
Pr[(S+s) dot d=0]>=sqrt(p(s)), since the mean of the Boolean
two-point average is bounded by its squared norm. Let a,b' be the
parity-odd probabilities of the two random transversals in direction
d. Then the unmodulated odd probability is (a+b'-a b')/2<=1/2.
At a positive-mass nonzero center with odd parity, at least one
transversal has a positive odd probability. Any such probability
is >=1/r: a nonconstant group parity has both outcomes with
probability at least 1/r, and otherwise the parity is deterministic.
Hence the odd probability is >=1/(2r), which is >=sqrt(p(s)).
Centers of even parity and zero mass satisfy the condition immediately.

Nevertheless p is not a squared Boolean spectrum for r>16.
If a sign realized it, flip every input in a single selected group
on each side. At each physical point the resulting four values
form a Boolean two-bit table with constant coefficient fixed at
+1/2 or -1/2 (only the zero Fourier label survives the orbit mean).
Such a table has all three remaining coefficients of magnitude 1/2.
Twice its A-only coefficient therefore defines a Boolean sign with
uniform squared spectrum on the r^l A-side transversals. Its entropy
is l log2 r and influence l. Potapov's plateaued bound forces
r<=16, a contradiction. This use of the two-flip orbit is a
nonconvex Boolean consistency test; the convex panel above misses it.

## Closest work and verification

[Potapov, Theorem 2](https://arxiv.org/abs/2609.21563) gives the
sharp plateaued constant four. Generalized Maiorana-McFarland signs
and their entropy ratios are studied by
[Li and Tang](https://doi.org/10.1016/j.dam.2026.02.052).
The row-character architecture and using bent signs on fibers are
not claimed new. The results here concern arbitrary dyadic marginals,
their influence price, the strict-gap formulation for tensor sources,
and the explicit limits of source certification. The checker uses
integer Walsh transforms; finite checks do not certify the analytic
general proof. No priority claim beyond the comparisons investigated.
