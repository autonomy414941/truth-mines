# Audit of the divisorial strongest-pole programme

Author progress and scope audit; not a codimension-two theorem. It
separates standalone detector profiles from prior computations
that only ruled them out as rivals over another prescribed divisor.

## Algebraic scope and established routes

The horizontal-incidence dimension step can take the complex
generic finiteness statement of Liu--Liu, Theorem 1(1) (arXiv
2612.21783v1); this is a signed-fibre assertion, not merely
generic physical finiteness. Then a dominant irreducible
component of the incidence over the normalized five-dimensional
mass space has dimension at most five, and any mass divisor's
inverse image is a proper subset. A generic positive-dimensional
fibre over a mass divisor must therefore arise on a vertical
component. Tomar, Hexagon 2611.00377v1, gives six-body generic
physical finiteness with a formalized proof, but does not claim
all positive masses and only describes part of its exceptional
algebraic set. Neither reference already supplies the general
three-codimension scope distinction required below, nor is
either a substitute for auditing the incidence/bad-locus
projections and strongest profiles.
References:
- https://arxiv.org/html/2612.21783v1
- https://hexagonmath.org/pdf/2611.00377v1

Use ordinary group sizes 3, 6, 10, 15 from the invariant
coarse-class bounds (2 cannot split and is not a clique count;
4 and 7 use the universal counts; 5 uses the extra two-column
argument in the pure triangle closure). Maximum strongest depth
groups form paths. The physical large-clique analysis eliminates
K5/K6 alternatives with nonzero normal on the clique and
separately handles the zero-normal cases and sourced K5. There
are also at most two ordinary groups, and if one is a literal
K4 the other, if it exists, is a literal triangle; if a
six-edge group splits into two literal triangles no separate
ordinary group can coexist.

Previously closed generic detectors (still authored and conditional
on the inherited classification) include: isolated auxiliary
rank-one or pure ordinary triangle; pure literal K4;
single sourced triangles with two to six auxiliaries (including
the five-label no-origin type); sourced K4+A4/A5/A6; the
central shared-label O3--A6--O3 path; same-depth *sourced*
split O6+A6 with two shared rows. Its three-shared-row case,
and the six-label cubic/mixed-eleven earlier paths as solo
detectors, now have the additional independent constraints
of the two-row split audit. Some mixed K4/triangle reductions
are only constraints on a specific mass image, not universal
impossibilities. For example the O3--A4--K4 L-shaped
mixed-thirteen resonance coincides with the sourced triangle
mass equation, and is eliminated by matching its real normal,
not by treating its three-mass relation as distinct. See
interior-sourced-triangle-divisor-audit.md, final L-shape
calculation. A complete standalone inventory must retain
precisely this distinction.

Two gaps found on the direct reread are below. In particular
the codimension-two claim must not be made yet.

## Standalone connected K4+A3

Here the ordinary K4 has an origin label O, three distinct
nonzero z rows with masses a,b,c, and three auxiliary labels
exactly on those rows with a common nonzero w site. There are
two unused labels. Prior tests such as the zero-normal branch
in the auxiliary-divisor audit and K4+A3 rival tests in
other audits only rule it out at prescribed other mass
varieties. Those tests do not eliminate its own mass image.
The following two additional facts do hold independently.

**No zero leading normal at positive masses.** Normalize W=1;
write z=0 at O. The ordinary force in z is m_i at each far
row (and minus their sum at O), and the exclusive force in
w vanishes. Let D_i be the ordinary degree sum. A zero
normal would say D_i=-m_i*z_i/2 on the far rows and D_O=0.
The centroid and z force moment give sum_far m_i*z_i=0
and sum_far m_i*z_i^2=0. The w force moment gives
sum_far m_i*z_i*w_i=0 (these w_i denote the deeper clique
positions, not the common absolute auxiliary leading site).
Therefore the three far w positions lie in the span of 1
and their far z positions, as these two independent vectors
span the nullspace of the nonzero functional with
coefficients m_i*z_i. By translating and rescaling this
internal w coordinate, the far w positions become z_i;
let w_O=s. Nonzero slopes are required by distinct ordinary
rows. If s=0, the row-wise z and w forces agree at far
labels, contrary to m_i and zero. Otherwise, subtracting
the two force rows gives

    U_iO = -m_i*z_i*(z_i-s)/s.

The squared metric identity, with a common nonzero scale
allowed by the coordinate normalization, therefore makes
[z_i*(z_i-s)]^3 the same nonzero constant at all three
far labels. But sum_far m_i*z_i*(z_i-s)=0. Since the
masses are positive, their product values must occupy
all three cube-root directions, with equal masses.
Then sum z_i=sum z_i^2=0 means the z_i are t times the
three cube roots of unity for a nonzero t. The sum of
the squares of their product values is -6*s*t^3,
nonzero, contradicting the three distinct cube roots
for those values. Thus zero normal is universally
impossible for this shape over positive masses, even
with complex leading coordinates.

**Properness of the active mass image.** On the leading
algebraic system the ordinary energy sum P=sum U_ij is
zero by the exclusive force moment. Differentiating
the squared metric equations with varying masses
(common scalar variations contribute only a multiple
of P) gives

    0=dP=sum_i D_i dm_i/m_i - (1/2)*sum_i f_i dz_i.

The w force term is absent. Normalize W=1 and keep z_O=0;
the far centroid gives sum_i f_i dz_i=-sum_i z_i dm_i.
Thus the leading mass differential is
sum_i N_i dm_i/m_i=0. If an irreducible leading component
dominated the four active masses, independence of their
differentials would force N=0 identically. A dominant
leading component would have a generic Zariski-open set
of active masses in its image, necessarily meeting the
strictly positive orthant, where the zero-normal shape
has just been ruled out. Hence the active mass image is
proper. The two unused masses remain free, and this
argument does not exclude a dimension-five mass image
in six masses, nor exclude infinite fibres generically
on such an image.

The next problem here is the structure of such a
hypersurface, including whether its conormal has full
four-label support and whether leading-type rivals keep
the same two unused labels. Existing weak-exterior
arguments for the sourced triangle deal with different
label counts and cannot simply be imported without
checking the two-exterior case.

## Pure split O6 with three shared rows

This is distinct from the split O6+A6 cases recently
closed. For a pure split, two disjoint literal triangles
have distinct w coarse sites but may share the z coarse
class of the given ordinary depth group. If they share
at most two fine z rows, the shared-column ordinary
force in either triangle has at most two possibly
nonzero entries (unmatched rows have zero force).
The sum and z-weighted sum in each triangle are zero
(the latter is its residue sum), so both entries vanish.
Each triangle then has its separate pure ordinary
mass resonance on disjoint masses, of codimension two
together.

With three shared rows, the separate auxiliary
centroids used to prove codimension two in O6+A6 do not
exist. The common affine shape alpha, two independent
cyclic weight ratios, and two overall triangle masses
give a five-dimensional possible mass image in this
case. This is not merely a problem of a rough upper
bound: the local leading force/cube conditions admit
positive-mass examples. For example take common rows
(0,1,-1), first cyclic ratios (-3,2,1), second
(-4,3,1), and shared-first-row base masses 1 for both.
The positive other masses are obtained from the cube
equations as
h^2=2*(1+theta)^3 and y^2=h^2/theta^3 with theta=2
or 3, respectively. The exclusive force conditions
allow their deeper w differences proportional to
their cyclic weights with the scale fixed by the
squared metric. At the shared z rows both force
vectors are orthogonal to 1 and z; their nonzero
third-row coefficients are -1/2 and -1 before
rescaling. Set the weight scale of the second
triangle to minus one half of the first, so the
shared-column forces cancel. Translate the common
rows to satisfy the full (not individual) z barycentre,
and take two coarser w sites with opposite signed mass
totals to satisfy the w barycentre. One can give the
coarser w-site separation depth -gamma and take the
ordinary internal depths (gamma,gamma); matched cross
z rows can separate at any intervening depth strictly
between gamma and 3*gamma so they are not extra strongest
ordinary edges. With absolute z depths at least gamma
the auxiliary products are all of smaller order.
This is an admissible leading profile, not a physical
curve or a counterexample.

For fixed six masses the parameter choices of both
triangle shapes are finite by their sextic conditions,
so the generic five-parameter cover does give a
dimension-five mass image in the leading system (one
can vary real positive parameters near the example).
Thus the missing pure split branch needs its own closure,
not a vertex-count or automatic extra-codimension claim.
The earlier common cross-distance proof for O6+A6 relies
on the w separation depth -2*gamma; in this pure profile
it can instead be strictly greater than -2*gamma, so a
weaker cross zero need not dominate ordinary internal
w-force terms. A promising substitute is to use
constant physical inertia and the summed cluster force:
at any pure split pole with internal distances shrinking,
the between-cluster potential tends to the entire
constant U, because multiplying the summed z force
by the coarse w separation has vanishing error
(the difference of its reciprocal weights is smaller by
at least gamma minus that coarse depth). This limit does
not by itself yield a contradiction, since the two
internal potentials could tend to opposite complex values.

## Subsequent author closures and the codimension gate

The standalone K4+A3 gap recorded above is now addressed in
interior-three-aux-sourced-clique-closure.md (9992dea91):
zero entries at an active mass lead to zero-mass specializations
with separate resonance constraints, and two exterior anchors
close the supported divisor. The pure split O6 gap is addressed
in interior-pure-split-divisor-closure.md: its generic partition
and three-row correspondence are fixed. Cross distances between
nonmatching rows cannot have zeros; the two reversed-row squared
distances then either have poles or have opposite nonzero limits,
incompatible with positive constants. This avoids the weak
matching-row obstruction recorded above.

This closes both *identified inventory gaps*, conditionally on
the inherited pole classification and its technical lemmas. It
does not by itself establish codimension at least two. A final
audit must check at least:

1. Every positive-dimensional physical component over a real
   mass divisor has a generic smooth physical arc on which the
   rank-one leading-normal constraint is valid; signed projective
   completion and chart changes preserve the physical inertia
   identity and chosen distances.
2. Every pole giving a positive strongest order is covered by the
   claimed list. In particular the historical edge-count notes
   contain explicitly withdrawn sign arguments; only the
   coarse-class replacements and later repaired rival arguments
   can be used. The mixed K4/O3 and detached-auxiliary cases
   need a line-by-line transfer of what was formerly checked
   only on the rank-one auxiliary surface.
3. Every local competing-profile exclusion is used generically
   on the proper irreducible mass image actually detected, not
   on an incidental real branch or with a lost finite-field
   specialization degree. Zero normals cannot be discarded
   simply from the first-variation condition.
4. If these gates are verified, semialgebraic dimension of the
   positive bad-mass locus agrees with the dimension of its
   Zariski closure; the horizontal dimension argument and the
   vertical divisorial exclusions would then give codimension
   at least two. That inference would still not handle the
   remaining exceptional intersections or all positive masses.
