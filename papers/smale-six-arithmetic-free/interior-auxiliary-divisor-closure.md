# Auxiliary-divisor route: physical endpoint and zero-normal audit

This is an author proof candidate. It addresses a generic
positive vertical mass divisor whose physical curve has a
purely auxiliary strongest pole. It is not a proof about
divisors with no such pole or about smaller exceptional
mass sets. The support classification is in
interior-vertical-component-audit.md; this note replaces its
previous description of the largest complete-graph cases
as unresolved. It also checks the possibility that the
maximum log-normal coefficient is identically zero.
The exact companion replay is verify-interior-zero-normal.py.

## Physical endpoint at a five- or six-clique

Fix positive masses and one irreducible signed complex
curve containing an actual physical arc, with multiplier
normalized to one. On it the polynomial moment I equals
the meromorphic U and is a positive constant C. This
follows from Euler homogeneity and stationarity of the
scale-invariant critical value on the arc, then analytic
continuation to the same irreducible curve. Positivity
is used only through that continuation from the actual
physical arc, not on arbitrary signed fibres.

An ordinary K6 strongest pole has every r_ij tending to
zero. The centre-of-mass identity
I=M^(-1)*sum_(i<j) m_i*m_j*r_ij^2 therefore contradicts
C>0. For an ordinary K5, let M_C denote the mass of
the five-label cluster, m_n the exterior mass,
and M=M_C+m_n. Relative to the five-label centre of
mass, let Z,W denote the exterior differences. Exact
inertia decomposition gives
C=I_cluster+mu*Z*W, mu=m_n*M_C/M. The internal r_ij
go to zero, so ZW tends to C/mu. If the ordinary
cluster differences have depths a,b with a+b=2 gamma>0,
at least one exterior coordinate dominates its
cluster differences. Say v(W)<b. Then every exterior
w difference is asymptotic to W. No exterior distance
can vanish: if v(Z)<a, all z differences are
asymptotic to Z, and otherwise at most one exterior
z difference is deeper than v(Z) (two such matches
would give a cluster z depth greater than a).
That one zero distance would produce a unique pole
in the exterior w force divided by W, impossible.

Multiplying the exterior z-force equation by W, and
using W/(w_n-w_i) tending to one and all exterior
inverse distances bounded, now gives

    sum_i m_i/r_in -> (M_C/M)*C/mu = C/m_n.

Also z_n*w_n -> (M_C/M)^2*C/mu. Thus
A_n=sum_i m_i/r_in+z_n*w_n/2 approaches
(1+M_C/(2M))*C/m_n. At a physical point A_n is
strictly below this: the part of C=U contributed
by exterior pairs is strictly less than C because
the five-body internal potential is positive, and
inertia decomposition gives
m_n*z_n*w_n <= (M_C/M)*C there. If a pole with K5
has nonzero leading normal supported on the clique,
then n's normal component is zero and A_n is
constant along the curve. This contradiction
excludes such a pole.

For the sourced K5 with four aux, the four distances
from the exterior label to the far ordinary labels
necessarily have poles (order gamma/2), since their
z difference has depth a and w depth b-3 gamma.
The fifth exterior distance, to the origin label j,
cannot vanish by the force argument and cannot also
have a pole (the exterior w force divided by W would
give M_C/M=0). Therefore the only nonvanishing term in
both force-limit sums is that distance. It gives

    r_jn^2 -> C/mu,       r_jn^3 -> M*m_j/M_C,
    C = m_n*(M_C/M)^(1/3)*m_j^(2/3).

The sign-free positive mass inequality at a physical
point contradicts this value. Indeed applying Jensen's
inequality for s -> s^(-1/2) to the pair weights
gives U >= S^(3/2)/(M I)^(1/2),
where S=sum_(i<j) m_i*m_j. Hence C>=S/M^(1/3).
But S>=m_n*M_C>m_n*M_C^(1/3)*m_j^(2/3).
This excludes the sourced K5 even if its strongest
log-normal coefficient vanishes.

For completeness there is no missed pole with a K5
ordinary group and a disconnected auxiliary group.
The leading products under v(W)<b have no pole when
v(Z)<=a. Otherwise the far cluster z coordinates have
depth a, and pole order v(Z)-a in their products with
w. If that is the maximum gamma, every strongest
auxiliary edge here has the shared z depth a; the
auxiliary group is adjacent, not disconnected. The
other products (exterior and any origin row) cannot
have greater order, by the inertia relation above.
This handles the high-support connectedness distinction
without an assumption on the leading normal.

The use of a constant physical inertia and separated
cluster distances follows the same framework as
Albouy--Kaloshin, Annals 176 (2012), section 6.1
and Theorem 5:
https://annals.math.princeton.edu/2012/176-1/p10 .
The constant exterior mass-gradient inequality is
the additional condition used here.

## Zero-normal pure ordinary K4 and K5

Here every strongest term is an ordinary edge of one
literal source-free clique. Write D_i=sum_j u_ij.
It is the maximum log-normal coefficient at i.
Suppose all D_i=0. With leading differences define
L on vectors by
(Lv)_i=sum_(j!=i) m_j*(v_i-v_j)/r_ij^3,
where the r values in this display are the nonzero
leading signed distances. The source-free force
rows annihilate both coordinate vectors; L also
annihilates 1, and the product rule gives
L(zw)=z*(Lw)+w*(Lz)-D_i/m_i=0 componentwise.
If 1,z,w,zw are independent on K4, L is zero,
contrary to nonzero edges. On K5, independence
would give rank one. Multiply rows by masses to
get a symmetric rank-one matrix; its nonzero
off-diagonal entries factor by vertices. Thus
the signed r_ij^3 factor by vertices. Scaling
the squared-distance matrix by a nonsingular
diagonal on both sides leaves a zero diagonal
matrix with every off-diagonal entry a third
root of unity. Its determinant is nonzero: in
the Eisenstein ring reduce modulo (1-omega),
where omega is a primitive third root; all
off-diagonal entries become 1, and the determinant
becomes det(J-I)=4, nonzero in F_3. This contradicts
rank at most four for a planar complex squared-
distance matrix (its columns lie in the span of
1,z,w,zw).

In the dependent case w is a nonsingular Möbius
function of z: the linear dependence has the
form A+B*z+C*w+D*z*w=0, and distinct leading
values in each column exclude a constant or a
common numerator/denominator root. Use projective
two-vectors p_i for their common projective
positions. Actual affine z=A/B and w=C/E are
given by pairs of linear forms on p_i, with
B_i,E_i nonzero. Then signed inverse distances
have the form eps_ij*sqrt(B_i*E_i*B_j*E_j)/(k*[ij])
for nonzero common k, where [ij] is the
projective bracket and eps_ij=-eps_ji is a sign.
Let s_i=m_i*sqrt(B_i*E_i); all nonzero.
The degree equations D_i=0 give
sum_j eps_ij*s_j/[ij]=0. The z-force equations
are K(s*B)=0 for the skew matrix
K_ij=eps_ij/[ij]^2. The degree equations and
A_i*B_j-A_j*B_i proportional to [ij] also yield
K(s*A)=0. Two independent vectors are thus in
its kernel, so its rank is two for both K4/K5
(skew parity and nonzero edges).

For K5, put one projective point at infinity and
the other four at 0,1,t,s. Vertex sign switches
make all entries from finite points to infinity
equal +1. Rank two then gives K_ij=h_i-h_j on
the four finite points. We can arrange K_01=+1
by simultaneous sign reversal and re-switching
the infinity entries. Put h_0=0,h_1=-1. Then
h_t=-eps_0t/t^2 and h_s=-eps_0s/s^2, while the
edges from 1 require the four possible quartics

    (-t^2+a)*(1-t)^2 - b*t^2=0,   a,b in {+1,-1},

and the same for s with c,d. The last edge
requires
(c*t^2-a*s^2)*(t-s)^2-e*t^2*s^2=0, e in {+1,-1}.
The exact replay checks all 32 rational
multiplication matrices in the 16-dimensional
quotients by the two quartics; every determinant
is nonzero. This excludes even a complex solution,
without reliance on signs of leading coordinates.
Consequently a pure ordinary K5 always has a
nonzero log-normal coefficient, and the physical
exterior argument above excludes it.

For K4, rank two makes its only Pfaffian vanish.
After projective normalization the cross ratio
is drawn from a finite set: each sign choice
gives a nonzero rational function of that ratio
with distinct double poles before clearing.
For fixed projective points and sign choice
the effective vector s is fixed up to scalar.
Indeed diag(s) times the two-plane of evaluations
of linear forms on p_i is ker K; any two choices
of diag(s) preserving this plane differ only
by a scalar, as its Plücker coordinates [ij]
are all nonzero. Thus the entries s_i^2/m_i^2
must, up to a common scalar, be evaluations of
one homogeneous quadratic B*E on four fixed
distinct projective points. This imposes
a nonzero relation sum_i c_i/m_i^2=0 with all
c_i nonzero (any three evaluations are independent).
It cannot be an identity on an auxiliary rank-one
quadric: if an external label is in one cell,
its nonzero quadric derivative lets all four
displayed masses vary independently; otherwise
the quadric has those four singleton labels and
its exponent relation has support four, unlike
the difference of any two exponents -2*e_i.
The finitely many possible normalized projective
and sign patterns therefore cannot cover an
open set of such a divisor. This closes the
zero-leading-normal part of the earlier pure K4
exclusion.

## Zero-normal mixed exceptions previously requiring audit

For the mixed-nine sourced K4 with three aux,
if the leading log-normal vanishes set W=1 and
normalize one far value z_A=1, possible by the
leading coordinate/residue scalings. The other far
values are t and -(a+b*t)/c (far masses a,b,c).
Degree sums are -m_i*z_i/2 and D_0=0, the z
force target is (-a-b-c,a,b,c), and its moment
requires sum m_i*z_i^2=0. Repeat the ordinary K4
rational equations with those replacements. The
replay checks full rank in the quadratic
quotient for each of four finite-field
specializations: unrestricted active masses,
and each of the three binomials on the four
active singleton masses. For any auxiliary mass
divisor involving an outside label, the active
four masses vary independently, so the unrestricted
nonidentity witness suffices. If all four cells
are contained in the active set, they are the
four singleton cases. As with the earlier K4
proofs, the moment polynomial has its full
degree two and the force cubics full p degree
at the chosen specialization, so the quotient
rank lifts generically. The zero-normal branch
therefore cannot invalidate mixed nine.

For the mixed-twelve O6+A6 split into literal
ordinary triangles with aux w groups 3+3,
consider log-normal identically zero. Then
D_i=-W*m_i*z_i/2 in the first and similarly
with V in the second. Zero or one shared z
row was excluded by force moments without
using the normal. With two shared rows
normalized to 1,t, write ordinary masses a,b,c
and unique z row -(a+b*t)/c. The force at
that unique row gives, after clearing:

    3*b*(b+c)*t^2 + (6*a*b+2*c*(a+b+c))*t
                   + 3*a*(a+c)=0.

The other triangle gives the same equation with
its three masses. The replay checks degree two
and coprimeness at finite-field specializations
for every one of the 420 pure auxiliary
cell/sign assignments on the six labels.
For three shared rows z is proportional to
the cross product of the two positive mass
triples, generically linearly independent.
The ordinary cyclic cubic identity now compares
m_i^3*z_i^3*(z_j-z_k)/(m_j*m_k)^2 in each triangle.
The replay supplies at least one nonidentity
witness in 414 assignments. The last six have
two corresponding whole cells of opposite
signs on the two triangles: the equal ratio
of their masses forces coincident rows if
one cell is aggregate, or zero z on the
unsupported rows if both cells are singleton.
As earlier, this follows by subtracting the
two z barycentres; proportional triples have
codimension at least two. This excludes
the split zero-normal branch.

The other mixed uses of a nonzero log-normal
in the preceding computations arise from a
triangle origin whose component is minus the
opposite ordinary residue, or from an
auxiliary-only label (its component is minus
half its nonzero auxiliary residue). In the
shared-label O3--A6--O3 certificate the label
E is such an auxiliary-only label. Thus the
extra zero-normal audits needed by those
tests are the two above. The geometric
and triangle-magnitude exclusions never
assume a nonzero normal except where explicitly
stated. A detached O6 with O3+A5 at size
fourteen is also impossible: in its shallower
z case a touching clique gives a stronger aux
edge, and in its deeper z case each touching
clique would consist wholly of auxiliary
labels with the same leading z,w, as in
mixed thirteen. A split exhausts six sites
with both triangles touching, too many aux;
literal K4 requires four equal-w aux labels.
The latter forces a single leading w group
in the exclusive auxiliary column (five labels,
no singleton far class), and the O3 inherits
that w coefficient too. Their six ordinary
labels would all have the same nonzero w
coefficient, against centre of mass.

## Scope of the closure

A purely auxiliary strongest pole on a generic
vertical mass divisor forces the rank-one
2x2 mass-sum quadric and its cell partition
recoverable from the monomial supports, as in
the preceding audit. At such a pole a distance
between occupied opposite cells has a pole.
This nonconstant meromorphic distance on the
same normalized projective curve must vanish
somewhere. A purely auxiliary strongest pole
over general masses of that same divisor
cannot host this zero: it is forced to have
the same leading cell partition and that
distance again has a pole. Thus another
partner pole is necessary. Combining the
size classification, explicit modular
exclusions and the physical endpoint and
zero-normal arguments here, there is no
such partner at a generic positive point
of a vertical divisor possessing this
purely auxiliary pole. This closes only
that class of divisors; absence or existence
of vertical divisors whose every pole has
an ordinary term, and arbitrary lower
codimension exceptions, remain open.
