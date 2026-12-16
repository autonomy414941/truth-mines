# Analytic local exclusions at two actual singular primary triples

This is **partial progress** at the two exact symmetric mass values
identified in the preceding axial-events certificate:
(1,1,c_P) for the pitchfork near c_P=0.271686396094, and
(1,1,c_F) for the fold near c_F=1.468895553994.
The regular-Hessian corollary cannot be applied at these two masses.
We isolate some physical fibres at their singular restricted sites
by soft-direction normal forms. We do not claim full six-body
finiteness at either ratio.

## Exactly one singular restricted equilibrium at each ratio

The preceding algebraic norm calculation isolates each value of c
and its axis coordinate. The new interval replay covers every
Euler order and the equilateral shape at both c enclosures,
certifying simple regular Hessian at every restricted equilibrium
except for a single small equilateral chart. Use the side-one
equilateral sites (-1/2,0),(1/2,0),(0,sqrt(3)/2), normalize the
primary mass sum to one, and use the force symmetries as before.
Each singular chart is a square of half-width 1/128 centered
at x=0 and y equal to the documented rational approximation
to the axis root. The axis replay verifies that the exact root
is within 10^(-10) of this y center.

At the pitchfork chart the vertical Hessian is positive, and
the implicit vertical solution has slope magnitude <1/4.
The graph through the axis root therefore extends across
the square without reaching its vertical boundary. It is
the unique solution of the vertical equation there by strict
monotonicity. Put p=-E_xy/E_yy and k=(1,p). The fourth
derivative of the resulting one-variable energy is
D^4 E[k,k,k,k] - 3(D^3 E[k,k,e_y])²/E_yy.
The checker bounds it strictly negative in the chart.
At the actual c_P its lower soft derivatives vanish as
required: the first and third by reflection and criticality,
the second by the singular axial equation. Thus the
restricted solution is unique in this chart.

At the fold chart the horizontal Hessian is positive,
so every critical point has x=0 by reflection and strict
horizontal monotonicity. The vertical cubic energy
derivative is positive in the chart, so the vertical
force is strictly convex. At c_F it has a zero at which
its derivative vanishes, unique in the chart. All other
restricted equilibria are regular and simple. Replay with
`verify-bifurcation-sites.py` and the preceding
`verify-symmetric-axis-events.py`.

## Statements about physical solution sequences

Let M be the total of the three trailing masses and let
M→0. Use the standard heavy-shape and restricted-site
compactness results and work in a local rotational slice.
If no satellite tends to the singular site, the earlier
regular-simple local theorem applies. The following are
also isolated near their limiting charts at either ratio:

1. a single satellite tends to the singular site;
2. exactly two satellites tend to it, and their combined
   mass S satisfies S/M bounded below by a positive constant,
   with no bound on their mutual mass ratio;
3. all three tend to it and the outer diameter R satisfies
   M/R³ bounded below by a positive constant. This includes
   an inner short pair on that outer scale.

In particular an unresolved pair at the singular site must
consist of both comparatively negligible satellites. With
three bodies there any unresolved sequence must have outer
diameter much larger than M^(1/3) and transverse to the
stiff direction at leading order. These are not existence
claims for the unresolved configurations.

Work in local coordinates (s,t) with s soft and t stiff,
centered at the exceptional test point. The heavy positions
are O(M) from their primary limit by the heavy implicit
equations. In the chart the external field (heavy bodies
and any other fixed separated cluster) is therefore
P_n=grad Phi+O(M) in every fixed C^k norm. The perturbation
is the same smooth field evaluated at each site of a
cluster; its derivatives with respect to observation position
are uniformly O(M). This estimate is not asserted for the
internal field of the approaching cluster.

### Single satellite and pairs with a stiff gap

For a singleton, solve its stiff equation as well as the
heavy equations and all other regular cluster equations.
The other two lights are either singletons or form a pair
at a simple regular site. In the latter case use its
weighted mean and divide its difference equation by the
pair total mass to the one-third power, exactly as in the
companion pair argument. All these normal equations
are regular at the limit. The remaining soft equation is
analytic and its central fibre is the reduced one-body
force, with a nonzero cubic at the pitchfork or a nonzero
quadratic at the fold. It has locally finite fibres by
the analytic finite-root argument.

For a pair at the singular site, let r be its gap and
nu=S/r³. Its difference equation is the average external
Hessian applied to the gap equals nu times the gap, so
nu is bounded. If its limit is positive it is the stiff
eigenvalue h, and the gap aligns in the stiff direction.
Scale the gap by S^(1/3) and solve the weighted stiff
mean, both differences, the heavy equations, and the
remaining light's regular equation, retaining the soft
mean. The difference block at the limiting stiff gap has
eigenvalues -h and 3h, and the mean stiff derivative is h.
Thus the same analytic finite-root argument applies,
again without a lower bound on either internal mass fraction.

### Pitchfork: a soft pair requires S/M→0

It remains to examine nu→0, in which case the gap is soft.
Write the unperturbed stiff critical graph as t=psi(s),
with psi'(s)=O(s) by reflection. Put z_i=t_i-psi(s_i),
X=max |s_i|, Z=max |z_i|, and let delta t, delta z denote
differences. The stiff equations give
Z<=C(M+nu |delta t|).
Their difference gives
|delta z|<=C(M r+Z r+nu |delta t|)
by bounded derivatives of the unperturbed stiff coefficient
and the O(M) perturbed field derivative. Since
|delta t|<=C X r+|delta z| and nu,r→0, absorb terms to obtain
|delta t|<=C(X+M)r and
Z<=C(M+nu(X+M)r).
Consequently |delta z|/r<=C(M+nu(X+M)).

Project each soft force onto (1,psi'(s_i)). In flattened
coordinates the unperturbed soft field is
g'(s_i)+O(z_i²), where g is the reduced pitchfork energy.
The error in its difference is bounded by
C(Z² r+Z |delta z|); the additional perturbed difference
is O(M r). The g' term is nonincreasing because g is even,
g''(0)=0, and g'''' is strictly negative. Its signed
difference cannot balance a positive internal pair force.
The projected internal difference is
nu (delta s+bar-psi' delta t), where bar-psi' is a
pair-mass convex average of the two slopes. Its magnitude
in the sign of delta s is >=const nu r for a soft gap.
It follows that
nu<=C(M+Z²+Z|delta z|/r)<=C'M+o(nu).
So nu<=C'' M, contradicting S/M bounded below since
nu/M=(S/M)/r³→infinity. This excludes the soft pair
in the stated regime.

### Fold: the unequal soft pair has its own analytic chart

At the fold the stiff critical graph is s varying with
t=0 exactly, by reflection. For a soft gap with nu→0,
the corresponding stiff comparisons give
|delta t|<=C M r and max |t_i|<=C M.
The mean soft force and the positive quadratic unperturbed
fold term give a pair-mass-weighted mean of s_i² bounded
by C M. If both mass fractions are bounded below, this
makes r=O(sqrt(M)), contrary to nu→0 when S/M is
bounded below. More generally the dominant member satisfies
s_d=O(sqrt(M)), and the same contradiction shows
r/sqrt(M)→infinity after passage to this regime.
Then the test member has |s_t|~r and its outgoing
positive quadratic force enforces s_t>0, and
nu~k_0 r where k_0>0 is half the vertical cubic energy
derivative at the fold. Consequently r~(S/k_0)^(1/4)
and the test mass fraction is O(M/r²)=O(S^(1/2))
by the mean bound and the positive S/M condition.

Take Delta=S^(1/4), and parameterize
s_d=Delta² U, s_t=Delta V, t_i=Delta^4 W_i,
test fraction=Delta² beta, and other satellite mass
=Delta^4 b. These parameters stay bounded and V approaches
k_0^(-1/4)>0. The normal heavy and off-site equations
are regular. Divide the stiff force equations by Delta^4
and the test soft equation by Delta². The first pair has
invertible derivative h in each W_i (their mutual stiff
effect is O(Delta)); the last has equation
k_0 V²-1/V²=0 at Delta=0 with simple positive root.
The divided equations extend analytically because the
test/dominant separation divided by Delta has nonzero
norm, the unperturbed soft force starts at degree two,
and the primary and off-site regular shifts are analytic
and O(Delta^4). After solving these normal equations,
the dominant soft force divided by Delta^4 at Delta=0 is
k_0 U²+G+beta/V².
Here G is the first-order smooth external perturbation at
the singular point due to the heavy shift and any off-site
light. It depends on b and the limiting regular site, not U:
the contributing bounded light masses have their indicated
zero-scale positions at this order. Its particular sign is
not needed. The residual nonzero quadratic gives finite
local fibres, even when its root is double.

### Whole triple with a stiff outer scale

With comparable distances at outer scale R~M^(1/3),
the leading soft coordinates agree: their weighted
graph Laplacian annihilates the coordinates, and its
kernel consists only of translations even if two mass
fractions are zero (each test row is connected to the
positive weights). Thus the leading relative placements
are stiff and collinear. In the mass-centered relative
variables the normal soft-difference block is minus
that graph Laplacian with translation removed, and the
stiff block is hI plus twice the Laplacian, both invertible.
The latter is strictly diagonally dominant; the former
is invertible on the weighted centered space by the
same kernel argument. Use a positive limiting weight to
choose analytic relative coordinates. After solving these
normal equations and the stiff mean, retain the common
soft coordinate, whose limiting equation is again the
nonzero one-body soft force.

For a nested pair, outer pair-mean/third difference requires
the limiting outer axis to be stiff when M/R³ has a positive
limit. The established scale identities imply inner-pair
weight divided by M tends to zero. Its effective Hessian is
diag(-h,3h) in soft/stiff axes, because the outer attraction
subtracts h times the derivative of the inverse-square vector
kernel at the outer axis. Relative normal blocks on this
scale are thus regular, including the inner stiff gap.
One can use outer scale delta=M^(1/3), inner scale
delta tau with tau³ equal to the short-pair fraction, retaining
the weighted mean soft coordinate. The outer forces divided
by delta are analytic because the outer scaled gap is nonzero;
the inner differences divided by delta tau are analytic as
well: the outer total mass supplies delta³, and subtracting
its two smooth scaled force values supplies tau. The inner
mutual term scales as delta tau since its mass is delta³ tau³.
The normal derivatives are block triangular in the successive
outer and inner differences, and the soft equation at zero
scales is the reduced one-body force. This gives the same
local finite-fibre conclusion.

These analytic local exclusions are Draft only. In particular
they do not imply finiteness at the singular mass parameters
without controlling the remaining soft-outer and tiny-pair
sequences. The complete Hessian-site certificate and local
normal forms refer to the two exactly isolated values, not
all nearby mass ratios.

For the underlying restricted bifurcations, see
[Leandro's degenerate-locus result](https://doi.org/10.1137/100789701)
and the earlier comparison in the symmetric-primary addendum.
The present local exclusions concern multiple small satellites at
an actually degenerate restricted equilibrium, outside the
nondegenerate hypotheses of [Moczurad–Zgliczyński, Theorem 11](https://arxiv.org/html/2109.09110v1).
