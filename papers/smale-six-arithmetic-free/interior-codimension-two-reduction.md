# From the generic pole audit to the physical bad-mass dimension

This is a compilation of the author argument and its remaining
verification requirements. It does not announce an independently
reviewed theorem or a proof at exceptional intersections.

## Physical family and a signed curve at a generic divisor

Work in the open positive simplex of normalized masses (dimension
five). Fix physical multiplier lambda=1 and the mass centre at
zero by translation and positive scale. Use q_1-q_2 along the
positive real axis as rotation gauge and introduce positive
mutual distance variables. The equations and inequalities are
semialgebraic, and on a physical collision-free configuration
this gauge removes orientation-preserving similarities. The
resulting real incidence set X has as its fibres the physical
shape sets (reflection pairs, if not identified, make no
difference to their finiteness). The set B of masses with
infinite fibre is semialgebraic: in a semialgebraic family
infinite is equivalent to positive dimension, and the fibre
dimension loci are semialgebraic by stratification or Hardt
triviality. Standard real-algebraic dimension and stratification
facts can be taken from Bochnak--Coste--Roy, *Real Algebraic
Geometry*, sections 2.3 and 2.8 (https://doi.org/10.1007/978-3-662-03718-8)
and Coste's notes (https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf).

Tomar's physical generic finiteness theorem for these six-body
equations, https://hexagonmath.org/pdf/2611.00377v1 , already
implies dim B<=4. It is not necessary for this deduction or
the following local argument to claim generic finiteness of
*all complex signed solutions*. Suppose a four-dimensional
part of B remains. Choose a smooth four-dimensional real
analytic semialgebraic stratum B_0 inside the smooth locus of
its real algebraic closure D, after discarding its lower
dimensional pieces. Use a finite smooth semialgebraic
stratification of the physical incidence over B_0 making
the mass projection constant rank on the strata. Off a
lower-dimensional set every relevant rank is four. Since
fibres over B_0 have positive dimension, some stratum of
dimension at least five projects submersively onto an open
piece of B_0. Otherwise there are only finitely many
zero-dimensional stratum fibres at a generic point.
Choose a local submersion chart (m,t) on that stratum.

On this physical family use

    U=sum_(i<j) m_i*m_j/r_ij,
    I=sum_i m_i |q_i-c|^2, c=(sum_i m_i q_i)/(sum_i m_i),
    Phi=U+I/2,
    A_i=sum_(j!=i) m_j/r_ij + |q_i-c|^2/2.

Stationarity of Phi in positions holds at lambda=1 by the
physical equations. In the partial mass derivative of I,
the derivative of c drops out by the weighted-centre
identity, so A is the partial mass derivative of Phi at
fixed positions. For fixed m, Phi is constant on each
local connected t-fibre. Differentiating in base mass
directions shows that differences of A along such a fibre
annihilate T_m B_0. The virial equation U=I also gives
m dot A=2U+I/2=5I/2 constant on the fibre. T_m B_0 in
sum(dm_i)=0 and the vector m are independent, so A lies on
an affine line whose direction is fixed by D and mass scale.
Equivalently, multiplied componentwise by m_i, its pole
coefficients lie in the log-normal line of the homogeneous
mass divisor (including the possibility of a zero coefficient).

Take a real semialgebraic one-dimensional arc in that
local fibre on which some distance varies. Such an arc
can be selected using a varying distance coordinate and
semialgebraic choice on an interval, then refined to a
smooth analytic arc. A distance must vary on a
positive-dimensional gauged physical fibre, since the
squared distance matrix determines the Euclidean Gram
matrix up to translation and reflection after rotation
is removed. The arc's algebraic closure has dimension
one by semialgebraic dimension, and an irreducible
complex curve carries an open subarc (shrink away from
other components if needed). On its smooth projective
normalization the signed distance and coordinate
functions are meromorphic. Polynomial identities and
the affine-line relations for A continue from the
physical subarc to this same component. Thus I=U=C>0
there, with the positive value inherited from the
physical subarc (not assumed for arbitrary signed
complex fibres). Positive masses remain fixed on this
curve.

At least one varying distance has a zero on the
complete curve; a zero creates a pole in an ordinary
weight. At a point of positive strongest order one may
make the usual complex rotation gauge to balance the
requested internal depths, using a finite ramified
cover if rational half-depths require it. Products
z_i*w_i, signed distances, inertia, force equations,
and the A_i are unchanged by the rotation. In the
generic cases requiring auxiliary mass coordinates for
a finer valuation, choose a generic positive point of
D with the stipulated free mass variables algebraically
independent over the active mass field. This is possible
on its real open stratum when the detector and its
rivalry description grant that projection; it is not
an assumption on an arbitrary positive mass. A
monomial valuation on those independent mass coordinates
can be extended to the field of leading coefficients
(extend through a transcendence basis, then algebraically)
before composing with the primary curve valuation.

## The elementary balance behind the path audit

At fixed masses use centre-of-mass z,w coordinates and
adjoin a formal origin label 0. Give ordinary edges
the weight u_ij=m_i*m_j/r_ij and the auxiliary edge to i
the weight u_i0=-m_i*z_i*w_i. The equations in either
coordinate column are exactly
sum_j u_ij/(Z_i-Z_j)=0, with Z=z or w; the origin row
follows by summing all other rows and antisymmetry.
At a primary pole of maximum weight order gamma,
consider one column depth a. Sum these exact rows
over a fine class v(Z_i-Z_j)>a within a coarse class
v(Z_i-Z_j)>=a. Internal contributions cancel exactly.
Every surviving boundary difference has depth at most a.
Its pole order is at most gamma+a, with equality only
for a strongest weight that crosses distinct fine
classes of that coarse class at depth a. Taking that
coefficient gives the fine-class force balance. Choose
a reference site in the coarse class, multiply each
fine balance by its leading coordinate relative to that
reference, and sum. Each edge contributes its leading
weight because the difference of the two multipliers
is its leading denominator. Thus the sums of strongest
weights at each column depth vanish. This also proves
the support bounds for a shared-column auxiliary
source: its subclass vector has zero total and zero
coordinate-weighted total (the latter is the group's
residue sum). A nonzero source therefore meets at
least three distinct fine subclasses.

An ordinary strongest edge has depth sum 2 gamma by
the squared metric; an auxiliary strongest edge has
depth sum -gamma by its product. These ingredients
give the alternating path graph and local counts in
interior-depth-path-audit.md and
interior-short-path-audit.md. Essential signs in the
class balance are opposite on its two endpoint
subclasses because the denominator, not the
undirected residue, reverses. This derivation does
not use the withdrawn earlier triangle endpoint
sign argument. Later composite-valuation weak-pole
calculations need their finer missing-row checks too;
the primitive depth lemma alone does not certify
them.

## Conditional inference and status

If the strongest-shape classification in the two
path audits and their companion detector arguments
is complete and correct, every allowable generic
positive divisor D from the physical arc construction
has one of the now-addressed detector profiles.
The classification includes mixed cases where an
ordinary wing equation forces two independent
constraints, as well as profiles with proper
five-dimensional unnormalized mass-image closures.
Each other generic case has a fixed-curve
contradiction. Then the assumed four-dimensional
B_0 cannot exist. By semialgebraic dimension equalling
dimension of Zariski closure, the latter would have
codimension at least two in the normalized mass
space (equivalently among positive masses up to
common scaling).

At present this is the implication of the compiled
author proof candidates. Before presenting it
as a theorem, independently check the inherited
geometry and conormal arguments and the exact
certificates, in particular that every quoted
generic exclusion applies to *its own* mass image
or to the prescribed rival on that image. Also
review the secondary valuation arguments on the
various actual physical-curve branches. A successful
codimension-two proof here would not eliminate the
intersections or prove all-mass finiteness.
