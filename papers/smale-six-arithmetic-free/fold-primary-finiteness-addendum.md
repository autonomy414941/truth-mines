# Fold primary ratio: the remaining soft triples and tiny pairs

**Draft candidate.** Let c_F be the exact fold ratio isolated by
the axis-event verifier, c_F approximately 1.468895553994.
For fixed primary masses (1,1,c_F) the physical planar spectra
are finite modulo orientation-preserving similarity for every
sufficiently small positive trailing triple, no matter the ratios.
The earlier singular-primary note already treats every regular
restricted site, singleton occupation of the fold site, pairs
whose total mass is bounded below relative to the trailing total,
and triple clusters with stiff outer scale. The present note
treats the two remaining fold regimes. It is not a global
all-mass theorem, effective threshold, or kernel proof.

Use coordinates (x,y) at the exceptional test point with x stiff
and y soft, measured from the point. With primary mass sum
normalized to one the unperturbed planar field is invariant
under x reflection, and its soft force is
K y²+B x²+O(|y|³+|x|²|y|+|x|^4), where K>0.
Its stiff force is h(x,y)x with h(0,0)>0.
Write M for the total trailing mass.

## Two first-order response certificates

At any possible site of a single exterior satellite, the
first-order perturbation G of the soft force at the fold is
nonzero. The interval checker excludes all restricted points
outside five candidate boxes in the symmetry half-plane and
the already isolated fold chart; every candidate box has
a G interval of strict sign. It includes the direct field and
the change caused by the heavy bodies responding to that satellite.
If instead *all* satellites approach the exceptional point,
the common first-order exterior soft force at that point is
M G_self + o(M) with **G_self in (4,5)**. Here only the heavy
response appears; the satellites' mutual forces are not part of
the exterior field. This follows by applying the same heavy
linearized response to the singular point as the common source,
omitting its direct field. The heavy response Hessian and the
chosen gauge are as in the pitchfork response checker.
The o(M) term is uniform along each converging sequence
(and its fixed-order spatial derivatives are O(M)); all
heavy-to-light distances remain bounded away from zero.
Run `verify-fold-response.py` (integer intervals only).

## Three satellites: an outer soft scale

Consider a triple at the fold whose outer diameter R is
much larger than M^(1/3); put lambda=M/R³→0.
At scale R it separates into either three singletons or a
unique short pair and a singleton. In the short-pair case
write r=o(R) for its gap and nu=S/r³ for its combined
mass S. The pair difference equation gives nu bounded
(the exterior third-body derivatives are O(lambda)), so
the inner stiff-force magnitudes are bounded by nu r
<=C S^(1/3). At fixed y the unperturbed stiff force
bounds |x| below by a positive constant times |x|.
The outer terms in the stiff equations are O(lambda max|x_i|).
Therefore absorption gives
max|x_i|=O(M+S^(1/3))=o(R),
with the S term absent for three separated satellites.
If nu→0 it can also be absorbed, giving max|x_i|=O(M).

The full weighted mean soft force equals zero. Using the
quadratic expansion and x=o(R) gives
sum_i w_i y_i²=o(R²), where w_i=m_i/M. Thus the
group containing the positive limiting mass fraction is
at scaled soft position Y=0 and every other group has
vanishing mass fraction. These other groups have nonzero
limiting Y=y/R because their separation is order R and
x=o(R). In any such group's weighted soft equation,
the exterior field divided by R² tends to K Y²; the
far mutual force, after division by M/R², tends to
sign(Y)/Y² from the unique dominant group (all its
members have scaled position zero). This shows that
M/R⁴ has a positive finite limit along the subsequence,
that Y>0, and that K Y^4=lim M/R⁴. Consequently there
is only one outlying group, since two would have the
same limiting Y and would not be separated at scale R.
In particular every soft outer sequence is nested,
with R comparable to M^(1/4), and its outlying group
lies on the positive soft side.

### The outlying group cannot be the short pair

Suppose the outlying group is the short pair, of total
mass S=o(M), and the dominant group is the singleton.
If its short-gap nu→0 then all stiff coordinates are
O(M) as above, and in particular the dominant singleton
has x²=o(M).

If nu has positive limit, it is the stiff eigenvalue
(the third-body derivative is O(lambda) and the fixed
Hessian has eigenvalues 0,h). Then r=O(S^(1/3)).
The pair's weighted mean stiff equation and the dominant
singleton's stiff equation give
|x_pair_mean|+|x_singleton|=O(M+r²).
For this estimate, the pair's external smooth field
average differs from its value at the pair mean by
O(r²); the outer force between pair and singleton
differs from its mean-separation value by O(M r²/R^4),
which is O(r²), since M/R^4 is bounded.
The mean-separation stiff force is O(lambda) times the
stiff separation and is absorbed. These estimates
use the pair total average, not an individual fraction.
It follows that the dominant singleton has
x²=O(M²+r^4)=o(M+S/R²).

Its soft force is at least c M+k y²-C x² locally, with
c,k>0 by the coalesced heavy response. Its required
mutual soft force, however, is -Theta(S/R²), since
the short pair is on the positive side. These two
bounds contradict the above estimate, including when
S/R² is much larger or smaller than M. Thus the
outlying group cannot be the short pair.

### The inner group is a stiff pair

Now the dominant group is a short pair, with total mass
asymptotic to M and a single outlier on the positive side.
If the inner gap coefficient nu→0, all stiff positions
are O(M), and the weighted mean soft force is strictly
positive by the same positive coalesced response. Thus
the inner pair is stiff, nu→h, and r comparable to M^(1/3).
Its weighted mean soft force is negative with magnitude
comparable to the outlier's mass divided by R².
The lower bound k y²-C x²+cM and the stiff coordinate
bound O(M^(1/3)) now show that its mean soft position
is O(M^(1/3)), and that the outlier mass fraction is
O(M^(1/6)).

To resolve this regime set rho=M^(1/12) and let the outlier
fraction be rho² gamma, gamma bounded. Use inner mean
(x,y)=rho^4(X,U) and inner gap rho^4 v, with analytic
weight coordinates for the pair. Use outlier coordinates
(x,y)=(rho^4 W,rho³ V); at the limit V=K^(-1/4)>0.
The leading inner gap is stiff and nonzero. The heavy
equations solve regularly with displacement O(rho^12).
Divide inner mean stiff, both inner difference equations,
and outlier stiff by rho^4, and outlier soft by rho^6.
They are analytic near the limiting resolved chart:
inner mutual terms have degree four, and outer distances
divided by rho³ are nonzero. In particular the subtraction
of the two distant outer fields in the inner difference
supplies the additional factor of rho coming from the
inner scaled displacement. At rho=0 the mean stiff and
outlier stiff derivatives are h, the inner difference
block is diag(3h,-h) in stiff/soft order, and the
outlier soft equation is K V²-1/V²=0 with simple positive
root. Solve all these normal equations by IFT.

Finally divide inner mean soft by rho^8. The internal
pair forces cancel, the outer force supplies gamma/V²
with the repulsive sign in the residual, and heavy
response is higher order. The limiting scalar equation is
K U²+B a b v_x²+gamma/V²=0, where a,b are the two
internal fractions. This nonzero quadratic gives locally
finite fibres, also at a double root and at zero limiting
internal fractions. This closes the triple soft-outer case.

## Tiny pair at the fold, with a singleton elsewhere

Let S=o(M) be the total of the pair, r its gap, and
nu=S/r³. A stiff gap was already regular in the previous
note; treat nu→0 with the gap soft. The normal stiff
comparison gives |x_i|=O(M) and |delta x|=O(Mr)
because the unperturbed stiff critical graph is x=0.
The weighted mean soft force gives a weighted mean
of y_i² bounded by C M. Use t=sqrt(M); the dominant
pair member has y=O(t). Removing the pair gives the
analytic heavy-plus-exterior-singleton solution
at its regular separated site; adding the pair changes
that smooth field by O(S), including derivatives.
The scalar reduced soft force of the ideal solution,
at y=tY and divided by M, tends to f(Y)=K Y²+G,
where the certificate gives G nonzero.

### Gap at most order t

In this case both y_i=O(t) and the difference bound gives
nu=O(t), hence kappa=S/M² bounded. If the scaled gap
D=r/t has a nonzero limit, eliminate the two stiff
coordinates after dividing their equations by M, and
divide the soft forces by M. For positive limiting
kappa their central fibre is the two point-mass equations
in f with interaction strength kappa. Order the points
so their signed soft gap D>0. Writing U for their
unweighted midpoint and l for the difference of
their fractions, the difference gives 2K U=kappa/D³,
and the weighted mean gives
K(U²+D²/4)+G+l K U D=0.
Elimination gives
K² D^8+4 G K D^6+2K l kappa D^4+kappa²=0,
a degree-eight polynomial of nonzero leading coefficient.
All identities hold in the local holomorphic chart, with
the prescribed sign branch of the physical distance.
The central fibre is finite, so nearby physical fibres
are finite by complex isolation. The degree-eight identity
is checked by `verify-fold-tiny-pair.py`.
If kappa→0 with D nonzero the limiting sites are distinct
simple roots of f (or no real roots for G>0), giving IFT.

If D→0, both points approach one root U of f. The same
field difference divided by t times the soft gap gives
nu/t→f'(U), using the O(S) derivative of the perturbed
smooth field, the stiff graph, and |delta x|=O(Mr).
Every real root is simple because G is nonzero, and only
a root with positive f' is possible. Put eta=kappa^(1/3)
and take soft mean t U and gap t eta v; then v has a
nonzero finite limit. Relative to the ideal stiff
graph, use stiff mean scale M and affine stiff gap scale
M eta. After dividing the stiff mean by M and the stiff
difference by M eta the limiting normal derivatives are h;
the mutual stiff terms carry nu=O(t). The soft mean divided
by M and soft difference by M eta extend analytically and
give f(U)=0, f'(U)v=v/|v|³. The quadratic f root and the
nonzero gap root are both simple in this chart. This
includes vanishing limiting internal weights.

### Gap much larger than t

Now the test member satisfies y_test~r and the dominant
member is O(t). The force on the test is positive to
leading order, so the test lies on the positive side and
r^4~S/K. Its fraction is O(M/r²) from the weighted soft
mean bound. Put Delta=S^(1/4), eta=t/Delta→0, and
zeta=Delta/eta→0 (the last limit is S/M→0).
Use independent analytic parameters eta,zeta, with
Delta=eta zeta, M=eta^4 zeta², S=eta^4 zeta^4.
Write the two soft positions as t U and Delta V,
their stiff coordinates as M W_i, and the test fraction
as eta² beta with beta bounded. This parameterization
preserves smooth divisibility through the simultaneous
small rates, including S/M=zeta². Divide stiff forces
by M and the test soft force by Delta². The stiff blocks
limit to hI and the test equation to K V²-1/V²=0
with simple positive root. The remaining dominant
soft force divided by M is, at the limit,
K U²+G+beta/V².
The leading field perturbation G is independent of U
as in the response calculation; the O(S) field
correction divided by M tends to zero. The normalized
equations are analytic (the physical gap divided by
Delta is nonzero), and the residual quadratic yields
finite local fibres whether or not a double root occurs.

These exhaust the two missing fold regimes. In combination
with the preceding regular-site and local singular-site notes,
they exclude sequences of non-isolated configurations for
fixed c_F as the trailing masses tend to zero. The
semialgebraic physical fibre is therefore finite in the
claimed candidate. The exact response and elimination
checks are not verifications of the analytic proof as a whole.

For the restricted degenerate locus see [Leandro](https://doi.org/10.1137/100789701). This addendum
uses the known fold of the restricted problem; it concerns
physical multi-satellite configurations there, where the
nondegenerate-convergence theorem of [Moczurad–Zgliczyński](https://arxiv.org/html/2109.09110v1)
does not directly apply. No claim about priority or a new
restricted-bifurcation classification is made here.
