# Noncollinear pure K4 strongest poles: a real phase restriction

Author argument only. The setting is a real positive vertical
physical mass divisor, with the same meromorphic mass-gradient
line and strongest-pole framework as the triangle and auxiliary
audits. This note concerns a pure ordinary literal K4 strongest
pole for which the two coordinate site columns together with 1
are linearly independent, and the leading mass gradient is
nonzero. The collinear K4 and mixed strongest poles are separate.

Write r_ij for the six nonzero leading signed distances on the
clique and B_ij=m_i*m_j/r_ij^3 for the force weights. Their
weighted Laplacian L kills 1,z,w by the two unsourced leading
force equations. In order four it is a nonzero symmetric rank
one matrix, so for some scalar k and vector ell with all four
entries nonzero its off-diagonal weights have the form
B_ij=k*ell_i*ell_j (absorbing the Laplacian sign in k).
Then ell is the affine dependence vector, and the weighted
ordinary potential row sums D_i satisfy

    D_i=sum_(j!=i) B_ij (z_i-z_j)(w_i-w_j)
       = k*ell_i*sum_j ell_j*z_j*w_j .

As the leading normal D is nonzero and a complex multiple of
the real physical log-mass conormal, ell can be chosen real
at positive real generic masses. Put
a_i=(abs(ell_i)/m_i)^(2/3)>0 and V_i=ell_i/a_i (real,
nonzero). By cubing the relation for r_ij, the squared-distance
matrix has off-diagonal entries beta*E_ij/(a_i*a_j), for
a common nonzero beta and third roots of unity E_ij. The diagonal
of E is zero and it is symmetric. Also the squared-distance
matrix sends ell to (sum ell_j z_j w_j)*1. Consequently

    E V = c a,     c!=0,     m_i^2=V_i^2/a_i.

Write theta=arg(c). Then V is in the real kernel of the
symmetric matrix Im(exp(-i*theta)*E). If theta is not one
of the three root phase axes modulo pi, all its off-diagonal
entries are nonzero. Every 3 by 3 principal minor is twice
the product of its three entries, hence rank is at least 3.
For each theta the projective kernel has dimension at most
zero. V and theta determine the mass ratios, so this case's
real mass-ratio image has dimension at most one (finite root
patterns; the phase parameter can be represented by its sine
and cosine on the unit circle). If theta equals one of the
three axes and E has mixed phases, the imaginary matrix has
at least one nonzero off-diagonal entry, hence rank at least
two. For each of the finitely many such phases the real
projective kernel has dimension at most one, with the same
mass-ratio dimension bound. These are semialgebraic dimension
bounds: after scaling V, use Re(exp(-i*theta)*E V) to obtain
the positive a, up to a common scalar.

A generic mass divisor cannot be covered by those cases.
The unnormalized positive mass hypersurface has real dimension
five; projection to the four active masses has dimension at
least three because the two exterior masses account for at
most two dimensions. Its active mass-ratio image has dimension
at least two. If the K4 signature occurs on a generically
covered locus, mixed phase patterns therefore cannot supply it.
This conclusion is only at a generic point of such a divisor.

For the remaining single phase, absorb it and the common
distance scale so that E=J-I. Its inverse is -I+J/3.
The identity sum ell_i=0, equivalently sum a_i V_i=0,
then yields

    (sum a_i)^2=3*sum a_i^2.

Normalize sum a_i=3, so sum a_i^2=3. The explicit remaining
positive mass-ratio surface and conormal are

    m_i proportional to |1-a_i|/sqrt(a_i),
    ell_i proportional to a_i*(1-a_i),
    a_i>0, a_i!=1, sum a_i=3, sum a_i^2=3.

The last equations follow from V=c E^(-1) a;
the scalar phase and sign can be dropped from the ratio formula.
For a direct conormal check on a fixed sign sector,
ell_i*d(log m_i)=-(a_i+1)*d(a_i)/2, whose sum vanishes
on this surface. This also gives a convenient real
two-parameter description (sphere section with inequalities)
for testing partner pole constraints. It neither rules out a
pure K4 pole nor addresses the collinear option, where L may
have rank two. A concrete next step is to audit collinear
real-image components by the skew projective force matrix,
then compare their algebraic mass loci with mixed partner
necessities before attempting a global exterior-zero argument.

## Collinear pure K4: only real cross ratios are generic

If the leading site columns are affinely dependent, normalize
w to be affine-linear in z. The signed inverse-cube metric
then makes both force equations proportional to one skew
projective force equation. On projective sites (in order)
infinity, 0, 1, t, normalize the skew upper entries in the
first row to (1,1,1) by vertex sign switches (they switch
the corresponding effective mass signs too). The remaining
entries are a, b/t^2, c/(1-t)^2, with a,b,c in {+1,-1}.
Vanishing Pfaffian is

    a - b/t^2 + c/(1-t)^2=0.                     (P)

Every skew upper entry is nonzero, so the kernel has
dimension exactly two. The fractional linear change
from projective sites to affine positions with common
denominator L_i gives effective signed masses
s_i=m_i*L_i^2 (after absorbing the fixed signs in m_i).
Indeed its site differences are a common determinant
times the projective brackets divided by L_i*L_j.
Write L_0=u, L_1=v, L_2=u+v, L_3=t*u+v.
Two independent kernel rows give the two binary quadratics

    Q1=m_1*v^2+m_2*(u+v)^2+m_3*(t*u+v)^2,
    Q2=-m_0*u^2+a*m_2*(u+v)^2+(b/t^2)*m_3*(t*u+v)^2.

Their resultant R_t is a homogeneous quartic in the four
signed masses. Its reduced zero locus is irreducible:
away from the four forbidden projective denominator
zeros, the incidence is a family over the Möbius
parameter of projective lines obtained from the fixed
two-dimensional projective-force kernel. The points at
a forbidden denominator zero are contained in the image
of a projective line: the two equations remain independent
there, since the kernel contains no nonzero vector
supported on two sites (the skew entry between those
two sites is nonzero). These exceptional finite-fibre
images cannot supply a hypersurface component.
Also the resultant is not identically zero: the coefficient
of m_0^2*m_1^2 is one. Consequently it is a scalar
times a power of the polynomial of the reduced image,
and any two such resultants with the same reduced
hypersurface and that normalization are equal.

For quadratics with coefficients (A,B,C),(D,E,F) the
resultant formula is
(A*F-C*D)^2-(A*E-B*D)*(B*F-C*E).
Here its coefficient of m_0*m_1*m_2*m_3 is

    2*a*(t^2+2*t-2)+2*b*(t^(-2)+2/t-2).         (Lambda)

The three Pfaffian matching terms can be permuted
arbitrarily by relabeling the four sites, with a common
parity sign. Vertex switches multiply all matching signs
by one common sign. We need therefore only distinguish
three equal matching signs from a single opposite sign.
Changing the sign of all three of a,b,c merely effects a
real mass sign change in Q2, which does not change the
reality or nonreality of the hypersurface. The two
representatives are (a,b,c)=(1,-1,1) and (-1,-1,1).
The change of the projective chart under relabeling
does not change the original mass locus apart from
the real permutations and sign switches.

In the first representative, (P) reduces to
(t^2-t+1)^2=0. Its two nonreal roots give
Lambda=12*t-6, nonreal. In the second representative,
with y=t*(t-1), (P) gives y^2-2*y-1=0.
A nonreal root has y=1-sqrt(2) and t=1/2+i*eta
with eta nonzero and |t|^2=sqrt(2)-1. The imaginary
part of
(t^2+2*t-2)+(t^(-2)+2/t-2)
is eta*(3-|t|^(-4)-2*|t|^(-2)), nonzero.
Thus Lambda is nonreal again. In either case the
normalized irreducible reduced mass hypersurface is
different from its complex conjugate. Its real locus,
which lies in the intersection with the conjugate,
has dimension at most one in projective mass ratios.
That cannot support the generic active-mass image of
a real vertical divisor.

The only collinear candidate at a generic real mass
divisor is therefore the mixed sign pattern with real
cross ratios (the real roots of t*(t-1)=1+sqrt(2), in the
displayed chart). Its mass locus has the explicit
quartic resultant above, with all vertex sign choices
retained when considering positive physical masses.
The Möbius parameter is itself real at a generic real
mass point: the two real quadratics would otherwise
have two shared complex-conjugate roots and be
proportional. Proportionality is not generic on their
irreducible resultant: for example set
m_3=0,m_2=1,m_1=-4,m_0=4*a, u=v=1. The two
quadratics vanish there and are not proportional.
Thus the leading collinear shape is projectively real
at a generic point. This is only a candidate
mass-surface classification, not an exclusion of such
a pure K4 pole or of a physical vertical component.

## Comparing candidate K4 loci and pure partner poles

The spherical-section parametrization really has a
two-dimensional mass-ratio image. For example at
a=(1/2,1/2,1/2,3/2), the masses up to scale are
(1,1,1,1/sqrt(3)). A tangent variation that kept all
four masses fixed after allowing their common scale
would have da_i proportional to a_i(1-a_i)/(1+a_i).
The sum of those numbers at the displayed point is
1/5, so the prescribed sum constraint forces the
variation to vanish. Hence the map has full generic
rank on the complexified sphere section too, and
its conormal has all four entries nonzero. In
particular the projection to any three active
unnormalized masses has full dimension. The
complexified section is irreducible (a nondegenerate
quadric in an affine 3-plane). Rational identities
in the a_i can therefore be checked at permutations
of this test point, including across sign sectors
when the proposed identities use only squared
masses.

For the collinear quartic, the resultant has
multiplicity one. At the test m_3=0,m_2=1,m_1=-4,
m_0=4*a, Q1 has roots u/v=1,-3; Q2 has only the
first in common, it is simple, and its value at
the other root is nonzero. Varying m_0 is transverse
since it changes Q2 at the common root linearly
and Q1 is unchanged. Therefore the reduced
irreducible equation is the normalized resultant
itself and has degree four. It depends on every
active mass, as seen from the pair-square
coefficients (or directly by projection of the
incidence). It cannot therefore be contained in
a condition on at most three of these masses:
an irreducible defining polynomial depending
on the remaining variable cannot divide such a
condition. With the two exterior masses free,
the same statements about any triple of variables
hold on both candidate types. Thus the source-free
three-mass triangle relation, or a sourced
three-label relation required by another pole,
cannot be a generic mixed-partner identity there.

The two K4 candidate types are distinct. To see this,
first set one mass in the collinear resultant to zero.
The kernel on those three sites is spanned by the
usual three-entry skew cofactor vector, whose entries
are signed inverses of squared projective brackets.
The three denominator values L_i obey the linear
projective bracket relation. Substituting
m_i L_i^2 proportional to those signed cofactors
cancels the bracket magnitudes in that relation
after square roots. Therefore the three-mass support
condition is that a signed sum of three square
roots of signed inverses of masses vanishes.
Squaring and eliminating the sign choices gives
the homogeneous quartic with pair-square
coefficients one and signed triple coefficients
of absolute value two (normalize by a pair
coefficient). Equivalently each proper-support
restriction of R_t has rational coefficients;
the degree really is four since those pair terms
are nonzero. The only potentially nonrational
coefficient in R_t is Lambda, the four-variable
monomial coefficient.

For a real t in the mixed representative put
y=t(t-1)=1+sqrt(2).
Then Q(t)=Q(sqrt(2),sqrt(5+4*sqrt(2))) is a
real quartic field. The norm of 5+4*sqrt(2)
in the quadratic subfield is -7, so it is not a
square there; under conjugation of sqrt(2) its
value is negative, proving the quartic field is
not normal over Q. It has exactly one quadratic
subfield (two distinct ones would make it
biquadratic), hence does not contain sqrt(3).
The involution t->1-t reverses the sign of
Lambda: expanding the relevant sum reduces to
2*y-5+1/y^2=0. Lambda is nonzero, e.g. the
positive t root is greater than 2 and all terms
cannot cancel in its expression. Thus Lambda
is nonrational for either real root. Vertex
sign switches and relabelings preserve these
properties. Test now the spherical-section point
with masses (1,1,1,1/sqrt(3)), allowing all signs
in the collinear quartic. In the last mass the
quartic has degree at most two. Indeed subtract
a multiple of one binary equation from the
other to remove the chosen mass in one of
them, and use the quadratic homogeneity of
the resultant in the remaining equation.
The coefficient of that mass to the first
power is a rational number plus or minus
Lambda, hence nonzero. An equality at
m_3=+/-1/sqrt(3) would then put sqrt(3) in
Q(t), impossible. Therefore the two candidate
types do not define the same generic mass locus.

Some immediate restrictions on partner poles follow.
An auxiliary four-cell product equality cannot hold
identically: for the spherical-section set use its
point with three equal masses and one different
(the purely internal four-singleton equality fails
for every pairing); any external mass in a cell is
free and enters nontrivially. For the collinear
quartic, an internal quadratic equality cannot
contain its irreducible degree-four surface.
The zero-normal pure ordinary K4 necessary relation
sum_i c_i/m_i^2=0 (all coefficients nonzero, from
the projective rank argument in the auxiliary audit)
is likewise impossible. On the spherical section,
permuting the point (1,1,1,1/sqrt(3)) would
require sum_i c_i+2*c_j=0 for every j, forcing
all c_i=0. The rational identity would have to
extend across the irreducible quadric. For the
collinear quartic, if it divided
sum_i c_i prod_(j!=i) m_j^2, restricting m_0=0
would force its nonmonomial three-variable quartic
restriction to divide the monomial
c_0*m_1^2*m_2^2*m_3^2, impossible. Relations on
a different four-label set have at least one free
external mass, so cannot hold either.

Thus among pure strongest poles on either of these
generic K4 mass loci, the only candidate is a
nonzero-normal pure K4 on the same four labels and
of the same geometric type. Indeed pure triangles
or split triangles have nonzero normals of support
three or six; a pure K4 plus triangle requires a
three-mass resonance; and the previous physical
K5/K6 exclusion applies independently of auxiliaries.
The purely auxiliary strongest-pole case is also
excluded by its four-cell equality. This does not
exclude mixed strongest-pole partners: in particular
sourced four-vertex models may introduce a condition
on exactly the four internal masses, so dimension
alone cannot decide them. Their exact comparison
with the sphere-section and collinear quartic remains
a prerequisite to a K4 exterior-zero argument.
