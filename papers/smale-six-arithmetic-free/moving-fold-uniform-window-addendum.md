# A uniform small-light window at a moving ordinary fold

**Draft candidate.** Fix a positive primary mass triple whose equilateral
restricted problem has one ordinary fold and whose other restricted
sites are regular and simple. Let \(g(\sigma)\) denote the reduced soft
force at its nearby extremum for primary masses \(\sigma\), as in the
moving comparable-triple chart. For each fixed \(L>0\), there is a
neighbourhood of that primary triple and a positive \(M_0\) such that
all primary vectors in the neighbourhood and all positive trailing
triples of mass sum \(M<M_0\) with
\[
                  g(\sigma)\ge -L\sqrt M
\]
have finite physical fibres. No relative light mass bound is needed.
This is uniform on the positive side and over a shrinking transverse
window on the negative side, not over the whole fold neighbourhood. The analytic proof remains Draft.

We use the coordinates and common-field estimates from the moving
comparable-triple note: \(z=t-\psi_\sigma(s)\),
\(\kappa=|\psi'_\sigma(0)|\to0\), stiff force \(h_\sigma(s,z)z\),
and soft force \(f_\sigma(s)+A_\sigma(s,z)z\), with
\(f_\sigma(s)=g(\sigma)+K_\sigma s^2+O(s^3)\), \(K_\sigma\to K>0\),
and \(A_\sigma=O(\kappa+|s|+|z|)\).
The heavy perturbation is analytic with an \(M\) factor.
Write \(\epsilon=M^{1/4}\) and \(\gamma=g/\epsilon^2\).
The previous note handles the comparable-distance soft outer chart.
The issue here is a much shorter pair in that same soft outer scale.

## Nested soft outer diameter

Let \(r=o(R)\) be the short gap, \(R\) the whole diameter,
\(S\) the pair mass, \(\nu=S/r^3\), and \(\lambda=M/R^3\to0\).
Subtraction of the pair force rows bounds \(\nu\) since the
external derivatives, including the distant singleton, are
bounded. Let \(X=\max |s_i|\). Stiff forces give
\[
 \max|z_i|\le C\bigl(M+\lambda(\kappa+X)R+\nu r\bigr)=o(R);
\]
use \(\nu r=O(M^{1/3})=o(R)\), and absorb the exterior coefficient
\(O(\lambda)\). The Cartesian intergroup stiff difference is then
\(o(R)\), and the intergroup soft difference has magnitude
comparable to \(R\).

Use the pair's mass-weighted Cartesian centre and the singleton
as the two group positions, and denote their maximum flattened
stiff deviation by \(Z_c\). Weighted pair averaging cancels the
internal force before any coordinate projection. Replacing an
averaged smooth field by its value at the pair centre costs
\(O(r^2)\); for the distant kernel the additional error is
\(O(Mr^2/R^4)=O(\lambda r^2/R)\), by Taylor subtraction of
its first moment. Thus the stiff group equations give
\[
 Z_c\le C\bigl(M+r^2+\lambda(\kappa+X)R+\lambda r^2/R\bigr).
\]
In their soft difference the mutual term has magnitude at
least \(c\lambda R\), including when either group fraction
vanishes. Its error \(O(\lambda r^2/R)\) is absorbed.
The smooth difference is bounded by
\[
 C\{XR+(\kappa+X+Z_c)Z_c+Z_cR+MR+r^2\}.
\]
Dividing by \(R\), the estimate for \(Z_c\) absorbs the terms
proportional to \(\lambda\) with vanishing multipliers,
using \(M/R=\lambda R^2\). It follows that
\(\lambda\le C(X+R+M)\).
The full weighted mean soft equation similarly bounds the
weighted group soft square by
\(C(|g|+M+r^2+(\kappa+X)Z_c+Z_c^2)\).
The last terms beyond \(O(|g|+M)\) are \(o(X^2+R^2)\):
use \(r=o(R)\), the preceding \(\lambda\) bound, and
\(2XR\le X^2+R^2\). Since all the positions are within
\(CR\) of either group centre, \(X=O(\epsilon+R)\).
If \(R\le\epsilon\), the bound on \(\lambda\) forces
\(R\ge c\epsilon\). If \(R/\epsilon\to\infty\), then
\(\lambda=o(R)\), \(Z_c=o(R^2)\), and \(g=o(R^2)\).
On division by \(R^2\) each group equation would say that
its limiting soft square is zero; their scaled separation
is nonzero. So
\[
 R\asymp\epsilon,\qquad X=O(\epsilon),\qquad Z_c=O(\epsilon^2).
\]

## The outer two-point central equations

Let \(\omega=S/M\), and write the pair centre and singleton
soft coordinates as \(\epsilon Y,\epsilon U\).
Their stiff graph defects use the scale \(\epsilon^2\).
The forces divided by \(\epsilon^2\) are analytic in the
usual extended parameter \(\gamma\), using
\(f_\sigma(\epsilon Y)-g(\sigma)\) for the nonconstant part.
In the central limit the stiff equations are regular with
derivative \(h\), and the two outer soft equations are
the quadratic-force two-point system with fractions
\(\omega,1-\omega\), including either endpoint.

Indeed, order the two limiting soft coordinates \(x_-<x_+\).
Put \(D=x_+-x_-\), unweighted midpoint \(v\), and
\(\ell=w_+-w_-\). Subtraction and the weighted mean give
\[
 2Kv=D^{-3},\qquad K(v^2+D^2/4+\ell vD)+\gamma=0.
\]
Thus \(K^2D^8+4K\gamma D^6+2K\ell D^4+1=0\).
Every physical nonzero outer gap is complex-isolated in these
central equations, independently of the two fractions.

## Stiff short pair

If \(\nu\) has a positive limit, it is \(h\), the pair gap
is stiff, and its scale is \(l=S^{1/3}\). Use
\(\rho=M^{1/12}\), \(\tau=\omega^{1/3}\), so
\(\epsilon=\rho^3,\ l=\rho^4\tau\) and \(l/\epsilon=\rho\tau\).
Take the pair's Cartesian gap \(l(x,y)\) and the group
centres from the previous chart. The relative equations
divide analytically by \(l\) (Taylor subtraction for the
outer force; \(S=l^3\) for the mutual term). The correction
from replacing the weighted field by the pair mean is
divisible by \(\epsilon^2\), since \(l^2/\epsilon^2=\rho^2\tau^2\).
The same holds for the distant kernel in outer scaled
coordinates, where the shift is \(O(l/\epsilon)\) and its
first moment cancels. This is uniform even at \(\tau=0\).
The relative block has limiting eigenvalues \(3h,-h\);
solve it, leaving the isolated outer two-point system.
The same compact complex-ball argument gives finite nearby
fibres. The scale parameters are fixed by the masses.

## Soft short pair: resolving the relative graph

Now \(\nu\to0\), and the gap tends to the soft direction.
The external singleton has force \(O(\epsilon^2)\)
and derivative \(O(\epsilon)\) at the pair neighbourhood.
The ordinary stiff difference then gives, writing \(\Delta\)
for the pair gap,
\[
 |\Delta t|/r=O(\kappa+\epsilon),\qquad
 |\Delta z|/r=O(\epsilon+\nu(\kappa+\epsilon)).
\]
For the first estimate use \(\max |z_i|=o(\epsilon)\)
from the outer estimate and absorb \(\nu|\Delta t|\);
substitute the result in the stiff difference to get the second.
For the soft difference one may project the external field
onto \((\psi'_\sigma(s),1)\): the primary field becomes
\(f_\sigma(s)+O(z^2)\), because its first derivative in \(z\)
vanishes on the graph. The error in its difference, divided
by \(r\), is \(O(Z^2+Z|\Delta z|/r)\), \(Z=\max |z_i|=o(\epsilon)\).
The outer force gives a difference \(O(\epsilon r)\)
also after projection. The projected mutual difference has
magnitude at least \(c\nu r\) since the gap is soft and
\(\psi'_\sigma\to0\). These estimates give \(\nu=O(\epsilon)\)
by absorption, hence
\[
   N=\nu/\epsilon=O(1),\quad
   \omega=S/M=N(r/\epsilon)^3\to0,\quad
   \max|z_i|=O(\epsilon^2),\quad |\Delta z|=O(\epsilon r).
\]
Projection is used here only for bounds, not in the weighted
mean equations used to define the fibre.

Write \(d=(s_+-s_-)/\epsilon>0\). Put the stiff mean
and difference in the flattened graph variables at scales
\(\epsilon^2,\epsilon^2d\), keeping \(N\) temporarily
independent. The flattened mean can be weighted or unweighted,
using the corresponding soft centre.
If \(W\) is the normalized flattened stiff difference, the
Cartesian stiff slope is
\[
 B_\sigma=\frac{\psi_\sigma(s_+)-\psi_\sigma(s_-)}
                   {\epsilon d}+\epsilon W.
\]
The physical mass relation is exactly
\[
              \omega=N d^3(1+B_\sigma^2)^{3/2}.
\]
Use the weighted stiff mean, the singleton stiff equation
and the stiff pair difference, divided respectively by
\(\epsilon^2,\epsilon^2,\epsilon^2d\). The differences are
analytic by subtracting evaluations of the same smooth field
and using the displayed graph coordinates. The mutual
stiff difference divided by \(\epsilon^2d\) is \(N B_\sigma\);
the mean has zero mutual term. Their normal derivatives
in the central fibre are \(h\); \(B_\sigma=0\) there and
the derivative of \(B_\sigma\) in \(W\) has a factor
\(\epsilon\). The soft difference divided by
\(\epsilon^2 d\) has mutual term \(N\). These normal
equations use no division by either internal fraction.

At the central two-point solution \(U,Y\), with \(\omega=0\),
define the soft test force relative to the dominant singleton
by
\[
 \Psi(y)=K y^2+\gamma-(y-U)/|y-U|^3 .
\]
The limiting relative soft equation is \(N=\Psi'(Y)\).
If its right hand side is positive, use \(d=\tau v\)
with \(\tau=\omega^{1/3}\); the mass relation gives
\(N v^3(1+B_\sigma^2)^{3/2}=1\). The divided difference
solves for the positive relative gap (the derivative in
\(v\) is nonzero), leaving the finite outer two-point
system. This does not require its real outer roots to be
nonsingular.

## The only secondary singularity is again an ordinary fold

If \(N\to0\), the limiting equations imply
\[
 KU^2+\gamma=0,\qquad
 K(Y+U)=|Y-U|^{-3},\qquad KY=-|Y-U|^{-3}.
\]
The second equality follows by dividing the test force equation
after subtraction of the singleton equation by \(Y-U\).
For \(D=|Y-U|\) these identities give
\[
 KY=-D^{-3},\qquad KU=2D^{-3},\qquad KD^4=3,\qquad
 \Psi''(Y)=2K+6/D^4=4K>0.
\]
The secondary unfolding value is \(\gamma=-4\sqrt{3K}/9\).
In particular the dominant singleton soft derivative \(2KU\)
is positive. Thus it can be removed regularly along with the
stiff equations, leaving a new simple soft fold for the pair.
The following use of the logarithmic gap is uniform in all
rates of \(\omega\) relative to the primary parameters.

Retain unweighted soft midpoint \(u\), positive gap \(d\)
and the independent coefficient \(N\).
After stiff and singleton elimination solve the normalized
soft difference equation for \(u\); its limiting derivative
is \(\Psi''(Y)\ne0\).
The remaining weighted mean soft force is an analytic
function \(F(d,N;\omega,\sigma,\epsilon,\gamma,a)\),
where \(a\in[0,1]\) is one internal fraction. At \(\omega=0\)
the two tests have no effect on the solved heavy and singleton
positions. At \(d=N=0\) the solved \(u\) is the extremum
of the one-body reduced test force, for every small fixed
external parameter, not just at the limiting parameters.
Consequently both first derivatives \(F_d,F_N\) vanish at
\((d,N,\omega)=(0,0,0)\). For the \(N\) derivative, at
\(d=0\) the coincident stiff mean is just the one-body graph
regardless of \(N\). For the \(d\) derivative, take \(N=0\):
the two test positions each lie on that graph and the
one-body force derivative at their common point vanishes.

The limiting quadratic part is precisely the response-free
fold normal form
\[
 Q(d,N)=N^2/(4K_*)-\ell Nd/2+K_*d^2/4,\quad K_*=\Psi''(Y)/2=2K ,
\]
with \(|\ell|\le1\).
For fixed actual masses, the analytic factor
\((1+B_\sigma^2)^{3/2}\) in the physical mass relation
is positive and uniformly regular. Thus on that relation
\(d/d\log d\) acts to leading order as
\(d\partial_d-3N\partial_N\). The second derivative of
\(Q\) is \(9N^2/K_*-2\ell Nd+K_*d^2\), strictly
coercive. The first-order Taylor remainder has factor
\(\omega\), so its two logarithmic derivatives are
\(O(\omega(d+N))=o(d^2+N^2)\) by the physical relation.
All higher coefficients converge analytically as in the
response-free fold proof. It follows that the mean is
strictly log-gap convex in a neighbourhood of every such
physical sequence. Its fixed-mass zeros are locally
isolated even at a tangent zero.

## Large positive unfolding

The upper restriction on \(g/\sqrt M\) is unnecessary. In fact
any light cluster arriving at the fold requires \(g\le O(M^{2/3})\).
For each pair in a cluster of size at most three, \((\mu_i+\mu_j)/r_{ij}^3\)
is bounded: use the moment estimate at comparable distances and
subtract the short-pair equations if the distances are nested.
For a singleton cluster the following estimates omit the mutual
terms. The individual stiff equations give \(z_i=O(M^{1/3})\),
since \(\mu_j/r_{ij}^2\) is bounded by a constant times
\((\mu_i+\mu_j)^{1/3}\). Project each force onto its stiff-graph
tangent and take the weighted cluster mean. The projected
smooth force is at least \(g-O(M^{2/3})\) by the strict minimum
of \(f_\sigma\), the \(O(z_i^2)\) projected remainder and the
\(O(M)\) perturbation. The failure of exact pair cancellation
after projection is bounded by
\[
 \frac{C}{S_{\rm cl}}\sum_{i<j}\frac{\mu_i\mu_j}{r_{ij}},
\]
where \(S_{\rm cl}\) is the cluster mass: combine the opposite
pair contributions and use the Lipschitz bound on
\(\psi'_\sigma(s_i)-\psi'_\sigma(s_j)\).
The same bounded pair coefficients make this expression
\(O(M^{2/3})\), even with vanishing internal fractions.
Thus no light approaches the fold along a sequence with
\(g/\sqrt M\to+\infty\); only regular-site charts remain.

## Assembly and scope

The existing regular, single fold occupant, stiff pair,
and stiff-outer charts allow the primary masses as ordinary
analytic parameters. Where one unscaled soft mean is retained,
its central force is still the original fold force with a
quadratic zero. The regular separated clusters have unchanged
normal blocks. For exactly two fold occupants with a separated
regular singleton, the response-free log-gap proof likewise
allows those primary parameters: at pair mass zero the two
first derivatives of the mean vanish at the moving force
extremum before any limiting expansion, so no unfolding rate
enters that argument. Thus all remaining moving cases in the
specified window reduce to the comparable and nested
soft-outer charts.

To obtain the asserted window, if no neighbourhood and
smallness threshold worked, choose primary parameters tending
to the specified vector with \(M\to0\) in the one-sided window and
nonisolated points of infinite physical fibres. The standard
compactness theorem and the cluster cases above give an
isolated local chart along a subsequence, a contradiction.
Fixed normalized physical fibres are semialgebraic.

The exact replay checks the outer eliminant, the secondary
fold identities, and the monomial rescalings. This is not a
kernel proof of all the analytic estimates. The primary
restricted bifurcation results of
[Barros–Leandro](https://doi.org/10.1137/130911342) and
[Figueras–Tucker–Zgliczyński](https://doi.org/10.1007/s10884-022-10230-6)
do not establish this three-light shrinking window.
[Moczurad–Zgliczyński](https://arxiv.org/html/2109.09110v1)
supply the unrestricted-ratio compactness and the nondegenerate
restricted continuation on which the comparison is based.
No all-mass finiteness, unrestricted primary neighbourhood
uniformity, or priority claim follows.
