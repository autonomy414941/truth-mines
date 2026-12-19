# The two-shared-row same-depth split O6+A6 detector

Author argument, conditional on the inherited strongest-depth
classification. The three-shared-row alternative has already
been shown to have codimension at least two; fewer than two
shared rows are impossible by the earlier force moments. We
consider the two disjoint ordinary triangles with their
auxiliary w classes equal to the ordinary classes.

## Geometric integrality over the common row mean

Use an affine normalization of each triangle to rows
(0,1,alpha), with masses (x,y,h). Let the ordinary cyclic
edge residue ratios be (-1-theta,theta,1). The exclusive
balance and cubic metric relations give

    A=x^2*(1+theta)^3, B=y^2*theta^3,
    h^2=A*B/(B-A), alpha=-h^2/B,
    rho=(y+h*alpha)/(x+y+h).

Thus after quotienting common mass scale on a triangle
(x=1) its shape parameter field is C(y,theta,h) with the
displayed square relation. It is irreducible, since at
theta=0 the radicand h^2 has odd valuation for generic y.
The two triangles in a split share the first two rows in
that same order. Their separate centroids force common
rho, since in the absolute normalization of shared rows
to 1,t, rho=-1/(t-1). Conversely all actual shape-and-mass
data lie in the fibre product of the two triangle
parameter spaces over rho, with separate free mass scales.
Here rho cannot be zero, and alpha of each triangle
differs from the other (exactly two common rows).

We show the normalized triangle parameter field is
regular over C(rho) (the latter is relatively algebraically
closed and characteristic is zero). Let u be transcendental,
put x=1,h=u,y=u*lambda^3 and seek alpha=1+y^2*B_0 with
B_0 near 1. For the three directed cubic quantities divided
by u^2, one can choose cube roots

    -B_0^(-1/3), (1+y^2*B_0)^(-1/3), -lambda^2.

At lambda=0 their sum is zero for B_0=1, and the derivative
of the sum with respect to B_0 there is 1/3. Formal implicit
solution gives B_0 in C(u)[[lambda]]. The edge ratios,
in particular theta from the ratio of the second and
third roots, give an embedding of the normalized
triangle parameter field into C(u)((lambda)).
Indeed h=u and y=u*lambda^3 are algebraically independent
over C, the cubic ratios satisfy the defining square
relation, and the parameter field is irreducible of
dimension two. The residue of rho is u/(1+u), so this
Laurent valuation is trivial on C(rho), and its residue
identifies C(rho) with the whole residue field C(u).
Any subextension algebraic over C(rho) must also have
trivial valuation (a nonzero root of its minimal polynomial
cannot have positive or negative valuation with constant
coefficient weights). It embeds into that residue field
over C(rho), and hence is just C(rho). This proves
geometric integrality of the generic triangle curve over
rho. Consequently the generic two-triangle fibre product
is irreducible. Its mass image has dimension at most
five after restoring their independent scales. Components
over an exceptional constant rho have dimension at most
four: each normalized triangle is an irreducible surface
with a nonconstant rho, hence a nonempty fixed-rho fibre
has dimension at most one, and restoring scales adds two.
Thus any detecting mass divisor is the image closure of
the single irreducible generic product.

## Exact rivalry checks

Write the masses of the two triangles as (a_i),(b_i), and
their shape parameters as alpha,beta at the same rho. Set
t=1-1/rho, s=1+alpha*(t-1), l=1+beta*(t-1). The actual
leading z rows are (1,t,s) and (1,t,l). The w sites may
be normalized to W=1,V=-sum(a)/sum(b). With cyclic
ratios fixed by theta in one triangle and psi in the
other, scale each triangle's weights by requiring its
unmatched-row force to be a_3 or V*b_3 respectively.
The two shared-row force sums then follow: the
difference from the auxiliary residual is supported
at just those two rows and has zero ordinary force sum
and moment (use both centroids and w centre), so must
vanish. The log-normal at a label is
m_i*z_i*w_i/2 minus its opposite cyclic edge weight.

The eight finite-field samples of the companion
verifier have nonsingular lifts through the two square
equations and the common-rho constraint. The two square
equations have nonzero derivatives 2*h,2*j, and after
using them at least one of the displayed rho derivatives
in y is nonzero on every sample. Thus the samples
belong to limits of the genuine irreducible generic
product over characteristic zero; in particular they
are valid nonidentity witnesses. One can make this last
point directly at a smooth lift: the common-rho
hypersurface on the product is transverse in y, and
is not a fixed-rho fibre, since the unaffected right
triangle varies independently. The lift lies on its
unique generic component. The rational normal formula
there specializes to the computed residues. If a
mass divisor is detected, its actual leading data are
dense in this irreducible five-dimensional parameter
space, so a necessary rivalry identity must hold there.

The only nonempty proper identically zero normal sums
are the two given triangles, by the 60 subset witnesses
and the two actual zero sums. Thus the normal is
nonzero on all six labels, no opposite-equal pair
occurs, and the five-label projections are dominant.
K4+A5/A6 has an opposite pair and smaller cliques lack
full support. Isolated pure auxiliary quadrics require
more zero-sum subsets. A pure split O6 must use these same
triangles, but its purely ordinary reciprocal cube
identity at fixed conormal fails (exact witness).
The shared-label O3--A6--O3 detector has no proper
zero-sum subset at its generic point and so cannot have
this divisor. The single O3+A6 3+3 profile has already
been excluded as a detector by its generic rivalry
audit, which included the split competitors; the 4+2
profile needs an opposite pair. The five-label
detectors and other smaller relations cannot supply
the full conormal. The mixed-ten and mixed-eleven
six-mass equations each fail for all 720 role
assignments in the companion script. The usual
disjoint and source-free reductions are those of the
inherited shape list. Consequently the remaining
positive strongest poles at generic mass points of this
divisor are split O6+A6 with the same partition into
the two triangles. No matching of individual rows is
needed in that conclusion.

## Cross-triangle distance obstruction

At a remaining pole the two distinct w sites are at
depth -2*gamma and each triangle's three distinct
z rows at gamma. A cross-triangle squared distance
in distinct rows therefore has depth -gamma: it
has a pole. A cross-triangle distance could vanish
only if its two labels share a leading row and their
z difference has depth greater than 2*gamma. This
would give w-force order greater than 2*gamma.
But at either endpoint all own-triangle edges are
of depths (gamma,gamma), and at most one opposite
label is in a matching row because that entire
triangle has distinct rows. All other cross edges
have z depth gamma and w depth -2*gamma. Thus
there is no other term to balance the w force.
Consequently no cross-triangle distance vanishes at
any matching strongest pole. On the complete
fixed-mass physical curve a zero of such a distance
would force a positive strongest order and hence
one of these same poles. Select any distinct-row
cross distance at a selected pole: it has a pole
but no zeros, a contradiction.

This closes the generic two-shared-row split detector
under the inherited classification. Intersections
of detector loci and any other unresolved standalone
mixed path remain separate.

## Two earlier standalone mixed paths: extra wing constraints

The irreducible six-mass cubic in the mixed-ten shared-label
case is T*(h*x-y*v)+h*o*d=0, with masses listed
(x,y,v,h,o,d). Irreducibility is established in the
mixed-ten audit by the primitive quadratic and its
nonsquare discriminant. The z-wing uses the ordinary
triangle with masses (o,x,y) at rows (0,1,r), where
r=-(x+v+d)/(y+h) by the centroid. Its unsourced
exclusive column requires the usual cyclic cube relation,
in addition to the cubic in masses. On the cubic take
the strictly positive point (1,2,2,1,4,30) (T=40).
It has r=-11; the three directed quantities opposite
(o,x,y) are respectively 1/3, -64/11, -16. Their sum is
negative while their product is positive, violating
(sum q)^3=27*prod q. No row differences vanish there.
Thus the wing shape fails as an identity on this
irreducible cubic, which cannot be a detecting divisor.

The mixed-eleven path has the full ordinary wing
(x,y,h) at z rows (1,r,s), w site 1; the other wing is
(x,v,d) at w rows (1,k,0), z site 1. The additional
auxiliary E has w site k and must take z row r or s
to avoid an unsupported shared-column defect. Exchange
the two arms y,h to take its z row as r. Use
T=x+y+h, S=v+e. The prior analysis gives k=-T/S,
e*(r*k-r-k)=x+y+h+v+d, and the positive formula
d^2=x^2*v^2*S*T/((S+T)*((v^2*S)^(1/3)+(x^2*T)^(1/3))^3).
At fixed positive x,T,v,e this uniquely fixes d and r,
independently of the positive split y+h=T-x. The first
wing centroid gives

    s=r-C/h, C=x+v+d+(T-x+e)*r.

If C=0 or r=1 the wing is inadmissibly collapsed. Otherwise,
as h tends to 0 with T fixed, the three directed cube
quantities opposite (x,y,h) are

    y^2*h^3/C,
    x^2*h^3/((r-1)*h-C),
    x^2*y^2/(1-r).

The first two tend to zero and the third to a nonzero
constant. Consequently the ordinary-wing cube sum
condition cannot hold identically under the split.
A detecting divisor for this shape would have dense
projection to the five independent masses x,y,h,v,e:
d is determined by its positive graph and the detector
has dimension five. It cannot satisfy this extra
nonidentity. Therefore the mixed-eleven six-mass shape
also cannot detect a divisor. These are dimension
exclusions, not claims of absence at special points
where several independent mass conditions hold.
