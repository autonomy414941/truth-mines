# Symmetric and nearly symmetric primary bands

**Restricted-Hessian certificate and Draft corollary.**
Consider primary masses (1-d,1+d,c) with |d|<=1/8192 and c in
the closed bands below. The interval certificate establishes
that every restricted equilibrium of every three-primary
shape has a nonsingular Hessian with distinct eigenvalues.
For each fixed such primary triple, the companion analytic
argument then gives finiteness of physical planar spectra
for all sufficiently small positive trailing triples,
without arithmetic or relative-ratio assumptions.
It is a Draft analytic corollary: no explicit smallness
threshold is provided, nor is the statement an all-mass
solution.

The certified bands are

- [1/32, 53/200];
- [3/10, 99/100];
- [101/100, 73/50];
- [37/25, 353/100];
- [181/50, 11];
- [56/5, 64].

The previous near-equal mass box also supplies a different,
overlapping local result near equality. The omitted intervals
are **not** asserted wholly exceptional. They are excluded
from this certificate, whether because of actual exceptional
points or because the simple-Hessian interval test was not
pursued there.

## Verification over mass bands and shapes

Normalize the sum of the primary masses to one. Use the
equilateral primary shape of circumradius one, multiplier
1/(3 sqrt(3)), or an Euler shape with endpoints 0,1 and
middle coordinate t. For the latter the middle position
is bracketed by the signed Euler force equation with
the exact mass intervals as in the preceding certificates.
All Euler orders are covered by two interval assignments,
with c in the middle or at an end; true reflection or
relabeling reduces the others to those boxes. The band is
subdivided as needed, with simultaneous enclosures for
every value of d in its stated interval. No external
root approximations are inputs. Since the parameter set
is invariant under interchanging the two near-equal masses,
the reflection exchanging their two vertices reduces the
equilateral check to one half-plane; the Euler primaries
are collinear and reflection always preserves them.

The common outer exclusion and small collision disks are
analytical. Primary sites are in [-1,1]^2 and their center
is in their convex hull, the test search is in [-4,4]^2,
and the checked multiplier is >1/6 and <32. Thus outside
the search box the linear term has norm at least 1/2,
which exceeds the attraction bound 1/9. Primary separations
exceed 1/8 and masses exceed 1/256; within 1/256 of a site,
its own term exceeds 256, while the other contributions
are bounded by 1/(1/8-1/256)^2<69 and the linear term by
32(2 sqrt(2)+1/256)<91. All remaining boxes are certified
by excluding force zero or checking both Hessian
invariants. The mass-dependent site, force, and Hessian
estimates are dyadic intervals with outward rounding.
Run `python3 verify-symmetric-primary-bands.py`.
The replay certifies 316 accepted parameter slabs in total (the final band is split at 16 in the replay). It reports the number of accepted parameter slabs
and the total leaf counts (collision, force, Hessian).
A Hessian leaf is not an equilibrium count.

## Exact symmetry-axis exceptions when d=0

This second result concerns strictly the **reflection-axis
equilibria of the equilateral primary shape**. It is
independent of the mass-band interval proof, and classifies
their exceptional Hessians over *all* c>0. Write the
equilateral sites as (-1/2,0),(1/2,0),(0,k) with
k=sqrt(3)/2 and the test point as (0,y). The unnormalized
multiplier is 2+c. Set r=sqrt(y²+1/4), d0=y-k, s=|d0|.
The axis force equation is
2y(1-r^-3)+c d0(1-s^-3)=0.
For s=1 its first term is nonzero; s=0 is a primary
collision. Thus solving linearly for c loses no roots.
The Hessian is diagonal, with entries

- H_xx=2(1-r^-3)+3/(2r^5)+c(1-s^-3),
- H_yy=2(1-r^-3)+6y²/r^5+c(1+2s^-3).

Use t>0 with y=(t-1/t)/4 and r=(t+1/t)/4. On each
sign choice for d0, the force-eliminated expressions for
H_xx, H_yy, and H_xx-H_yy are rational over Q(sqrt(3)).
For each reduced numerator take its norm to Q and isolate
all real roots of that univariate polynomial in rational
intervals. Interval signs exclude wrong signs of d0,
nonpositive c, poles, and roots belonging only to the
conjugate numerator. In the accepted cases the conjugate
is bounded away from zero, so the retained root of the
norm is an exact root of the intended numerator. This
proves the following complete axial list (rounded here;
the replay verifies narrower exact rational brackets):

| Axis event | c (approx.) |
|---|---:|
| H_xx=0 | 0.271686396094 |
| H_yy=0 | 1.468895553994 |
| H_xx=H_yy | 1 (exact by symmetry), 3.575296474654, 11.123992988303 |

A scalar Hessian on the list is nonsingular: its trace is
2(2+c)+sum m_i/r_i³>0. At the first singular ratio the
other eigenvalue is nonzero; after eliminating the vertical
coordinate along its regular equation, the fourth
horizontal energy derivative is
E_xxxx-3 E_xxy²/E_yy, which lies in (-686,-685).
The derivative of its quadratic term H_xx along the
axis branch in c lies in (11,12).
Reflection therefore gives a nondegenerate pitchfork
with the off-axis pair emerging as c increases.
At the second singular ratio the horizontal eigenvalue
is nonzero; the vertical cubic energy derivative is in
(90,91) and the vertical force derivative in c in (1,2),
so there is a nondegenerate fold, with the two axis
solutions on the smaller-c side.

Run `python3 verify-symmetric-axis-events.py` (SymPy
for rational root isolation). This claim does not say that
there are no events at off-axis equilibria. For prior
context see [Leandro's bifurcation and enumeration
result](https://doi.org/10.1137/130911342) and the
numerical equilibrium work of Baltagiannis–Papadakis,
as compared in [Zotos, p. 3](https://arxiv.org/pdf/1702.07279#page=3).
They address the equilibrium-count transitions in this
restricted problem. Their common equal-primary fraction is
1/(2+c) in our normalization. The contribution used for the six-body
argument is the certified pair of Hessian invariants over
all primary shapes on the explicit thickened bands;
no novelty is claimed for the existence of count transitions.
