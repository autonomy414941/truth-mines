# A mixed Tate correspondence for two explicit K3 surfaces in characteristic 3

**Draft for external-novelty and proof audit.** The arithmetic inputs are checked by
`python3 papers/tate-char3-bielliptic/check_example.py`. The geometric argument
is not Lean-formalized or independently reviewed.

## Statement

Over F3 let Y1 and Y2 be the minimal resolutions of the double planes
`w^2=x^6+y^6+z^3 Q_i`, for
```
Q1 = x^2*y + x*y^2 + x*z^2
Q2 = 2*x^2*y + x*y^2 + 2*x^2*z + 2*y^2*z + x*z^2 + x*y*z + 2*z^3.
```
The Tate cycle-class map with Q_l coefficients is surjective in every
codimension on Y1^a x Y2^b, for nonnegative a,b, over F3 and every finite
extension (l != 3). In particular there is a mixed algebraic correspondence
inducing a nonzero isomorphism on the transcendental realizations after a
finite extension. This is a claim about these equations, not arbitrary
same-spectrum K3 surfaces, the different-height case, or the general Tate
conjecture.

## 1. Geometry and arithmetic inputs

The branch curves have no affine singularities. For Q1, the y derivative is
x(x-y); the only affine critical points have x=0 and y^2=-1, with critical
value -1 rather than 0 or 1. For Q2 the x derivative is
(y+1)x+y^2+y+1; y=-1 is impossible. Substitute
x=-(y^2+y+1)/(y+1) into the y derivative: after clearing denominators the
resultant is -y^2+y+1. The remainders of the resultants of F and F-1 modulo
this polynomial are respectively y+1,y-1, relatively prime to it. Here F
denotes the affine branch polynomial.

At infinity the two singular points have x=1,y=i with i^2=-1. Put H=1+y^2.
Writing Q=Q0+Q_H H+Q_z z+..., replace H by H+a z with a^3=Q0.
The first terms in the resulting equation are H^3+beta z^4, with
beta=Q_z-a Q_H. For Q1, Q0=i-1, Q_H=(1+2i)/(2i), Q_z=0.
For Q2, Q0=2i-1, Q_H=(2+2i)/(2i), Q_z=i (the xyz term).
The cube roots are a=-1-i and a=-1+i respectively, and beta=-i
in both cases with the chosen root i. Thus beta is nonzero,
and is unaffected by adding -c^2 z^6 to the plane curve. Each plane
singularity is a unibranch (3,4) cusp, resolved by the single blow-up
H=z t on the strict transform; its delta invariant is 3. For the double
plane this is an E6 rational double point: in the first surface blow-up the
z-chart has equation b^2=z t^3+beta z^2+..., split quadratic in b,z after
adjoining sqrt(beta), and completing its quadratic terms gives an A5,
with residual unit times t^6. The first exceptional curve attaches centrally
to its resolution chain. In both examples beta is a square in F9
(one checks its norm to F3 is 1), so the E6 components are defined over F9.
The double-cover canonical formula, H^1(O)=0, and the crepant resolutions
give K3 surfaces.

The raw quadratic-character sums in degrees 1,...,5 are
(0,12,27,-36,675) on both double planes. Subtracting the hyperplane and
the two conjugate six-dimensional E6 summands gives the degree-nine
factor (t-3) P(t), where
`P=t^8+3t^7+3t^6+27t^4+243t^2+2187t+6561`.
The first five coefficients of the degree-nine factor determine the
reciprocal completion and its sign; the verifier checks them directly.
The divisor Tate theorem identifies the lone rational factor with an
algebraic class. P is
irreducible and stable under taking positive powers of its roots. The divisor
Tate theorem and the absence of root-of-unity normalized roots show that
the geometric Picard rank is 14 and P is the transcendental polynomial.

## 2. A geometric transfer lemma

Resolve the rational pencil with parameter c=w/z^3. Its smooth generic
curve has the plane model F(x,y)=c^2. The same two cusps are simultaneously
resolved as above, so the generic curve C has genus 4. Projection from a
multiplicity-three cusp gives a degree-three map to P1. A hyperelliptic
map of degree two together with this map would be independent, since the
degrees are relatively prime, and Castelnuovo--Severi would give genus at
most two. Thus C is not hyperelliptic.

Intersect either double plane with lines y=u x+v. In the affine chart
write the resulting equation as
`w^2=alpha*x^6+beta_raw*x^3+A*x^2+B*x+gamma_raw`.
Set u=r^3 and translate by h=B/A. The locus on which the centered cubic
coefficient vanishes is
`(c0*r+c1*r^2-r^3*v) A=(1+r^6) B`, where c0,c1 are the coefficients
of x^2*y and x*y^2 in Q_i. This is a quadratic equation in v.
Its discriminant has square-free part
`(r^3+2*r+1)(r^5+2*r^4+2*r^2+r+2)` for Y1, and
`r*(r^9+r^8+r^6+2*r^5+2)` for Y2.
Thus the normalized base B0 is geometrically integral. The map to the
dual plane is birational onto its image: r^3=u and r+r^2 times the
appropriate coefficients is rational in u,v by the displayed equation,
which determines r rationally on the generic point: the quadratic relation
in r is separable generically, whereas r^3=u is purely inseparable. In particular the
positive-genus B0 does not map onto a pencil of lines.

The line-incidence surface R dominates Y and is generically separable over
it. To see this, write N(u,v)=(c0*u+c1*u^2-u^3*v^3) A^3-(1+u^2)^3 B^3.
For a general surface point (x,y), substitute v=y-u*x. Differentiating in u
in characteristic three gives (c0+2*c1*u) A^3, nonzero on the generic
branch. The birational recovery of r above identifies this function-field
extension with that of R. Thus R is finite etale over a dense open of Y;
its geometric generic fiber over the w-pencil has reduced generic points.

Its involution iota sends the
centered x coordinate X to -X and preserves w. The quotient over B0
has equation `w^2=alpha*t^3+A*t+gamma`, t=X^2, and is an elliptic
fibration of j=0 on the generic point. Its smooth projective model Z
is dominated by E x D for a smooth projective curve D and a supersingular
elliptic curve E: the j=0 generic elliptic curve becomes constant over
a finite extension of the base function field. All constructions can
be resolved as correspondences on smooth projective surfaces.

Suppose End^0(J_C) over the algebraic closure of its function field is Q.
On the geometric generic c-fiber of R write f for incidence and
g=f after iota. On each component both maps to C are nonconstant:
lines of B0 through a fixed point are a finite set, so a component
constant on C would be constant on the incidence curve. Use the smooth projective normalizations of the reduced components
of the geometric generic fiber, each with multiplicity one. Write d
for the equal total degree contributed by the two maps. Then
f_*g^*=m id on J_C. For the product polarization on the source
Jacobians, the adjoint-product of f^*+g^* is 2(d+m) id, since f_*f^*
and g_*g^* both equal d id and f_*g^*,g_*f^* are adjoints and both
scalar. If m=-d this product is zero,
so Rosati positivity gives f^*+g^*=0. Dualizing on each component
shows that divisors f(P)+g(P) have a constant class on C.
Because f is surjective, this gives a moving degree-two linear system,
contradicting nonhyperellipticity. Thus d+m is nonzero.

The relative correspondence f_*(1+iota)f^* is the scalar d+m on
R^1 of the pencil. To pass to transcendental H^2, shrink its base to
an affine smooth open U on which the target pencil S_U is smooth and
proper. The proper pushforward of the reduced incidence graph is a
relative divisor cycle on S_U x_U S_U, after discarding any cycles
supported over closed base points. Its restriction to the geometric
generic fiber is the sum of pushforwards from the above normalized
components, with their map degrees: this is compatible with the flat
base change of the horizontal cycle and generic reducedness. The
relative cycle class and smooth proper pushforward give its action on
R^1; thus the generic scalar is a scalar on that local system. No
smooth proper family structure is needed on R itself. Localization shows that the kernel of restriction
from the proper surface is generated by boundary divisor classes.
The transcendental part is perpendicular to the fiber class, so it has
zero image in H^0(U,R^2); H^2(U,R^0)=0. It injects into H^1(U,R^1),
where the scalar is d+m. The algebraic projector perpendicular to
the Neron--Severi basis may be inserted on both sides. For the quotient
map h:R -> Z the equality h^*h_*=1+iota away from boundary shows
that the correspondence factors through H^2(Z). Rational pullback
from Z to E x D and trace divided by the covering degree then give
a split algebraic embedding on the transcendental realization.
Its image lies in H^1(E) tensor H^1(D) by the algebraic Kunneth
projectors: the other summands are algebraic.

## 3. Generic Jacobian endomorphisms

The simultaneous blow-up at the two cusps yields smooth proper models
at c=0 and 1. In the order c=0,1, the numbers of points over extensions
of degrees 1 to 4 are:
* Y1 pencil: (3,7,18,103) and (3,13,45,97);
* Y2 pencil: (1,11,28,95) and (4,8,28,56).

On Y1 the first polynomial is stable irreducible degree eight and
irreducible modulo 19. The second polynomial is
`(x^2-2*x+3)(x^6+x^5+x^4+3*x^3+3*x^2+9*x+27)`,
with stable distinct factors. Geometric generic endomorphisms specialize
injectively into both geometric endomorphism algebras of these good
abelian-scheme fibers. The first is its degree-eight Frobenius field;
projection of the second to its elliptic factor embeds any common
subfield into Q(sqrt(-2)). This quadratic field splits at 19,
where the first field is inert, so the common endomorphism field is Q.

On Y2 the first polynomial is
`x^8-3*x^7+5*x^6-6*x^5+9*x^4-18*x^3+45*x^2-81*x+81`,
stable irreducible, also modulo 419. Its real quartic has a 4-cycle
and a 3-cycle modulo 5 and 17, and the octic has a single transposition
modulo 1433. Hence its Galois group is the full signed W4. Indeed
the real group is S4, and conjugating the single sign change generates
the full sign subgroup. The stabilizer of one root has orbits of sizes
1,1,6; the only nontrivial proper block containing that root has size
2 and is the reciprocal pair. The only proper nontrivial subfield of
the octic is therefore its real quartic. The second polynomial is
Q(x^2), where `Q=x^4-x^3-6*x^2-9*x+81` is stable irreducible and
splits completely modulo 419. For each further power of the squared
Frobenius its 419-adic centralizer on H^1 is a product of four
M_2(Q_419) factors. Neither the first field nor its real subfield
can embed in such a product: they are respectively the degree-eight
and degree-four unramified fields at 419. Specialization therefore
again gives generic End^0=Q.

Stability certificates use the fact that the quotient of two distinct
roots of a degree-n rational polynomial has degree at most n(n-1).
A cyclotomic order k has phi(k) >= sqrt(k/2). The verifier searches
the resulting finite list and checks each powered polynomial by
squarefreeness modulo a good prime.

## 4. Mixed classes and descent

Apply Section 2 to both surfaces. Enlarge the finite field so that
the two supersingular elliptic coefficients are isomorphic to a common
E and its Frobenius is scalar on H^1. Then every Frobenius-linear map
between the two ambient H^1(E) tensor H^1(D_i) spaces is algebraic:
write it as a matrix of Frobenius-linear maps between the H^1(D_i),
and use Tate's homomorphism theorem for their Jacobians and for E.
Algebraic pullback, pushforward, and the transcendental splittings
transfer such maps to the two K3 surfaces. In particular the common
semisimple polynomial P gives an isomorphism of their transcendental
realizations represented by a cycle with Q_l coefficients. A nonzero
rational-coefficient correspondence follows by choosing a nonzero
term in such a cycle expression.

For all mixed products the same normalized P packet is repeated.
The real quartic and P give 3- and 4-cycles modulo 7 and 13,
and a single sign change modulo 1487, so the normalized roots carry
the full signed W4. The rational signed permutation representation
on the four reciprocal pairs is irreducible; the kernel of the
multiplicative root map modulo torsion is invariant and is not the
whole representation (the normalized roots are not all roots of
unity). Thus it is zero. An invariant tensor splits into reciprocal
pairs. After a coefficient field extension, algebraic Frobenius
polynomials project to individual lines, and the preceding
correspondences and Poincare pairing give each reciprocal pair.
Products and permutations give the invariant tensors; faithful
scalar extension descends their cycle span. For a fixed class over
any smaller finite field, pushforward of cycles from the finite
extension realizes the field trace, and division by its degree
gives the original class.

## Prior work and scope

For the divisor Tate theorem used in Section 1, see [Madapusi Pera](https://arxiv.org/abs/1301.6326). Compare Tate, *Endomorphisms of abelian varieties over finite fields*
(Invent. Math. 2, 1966), for the homomorphism theorem; Ito--Ito--Koshikawa,
[CM liftings of K3 surfaces over finite fields and their applications
to the Tate conjecture](https://arxiv.org/abs/1809.09604), for the
square of one K3; and Yu, [K3 surfaces of finite height over finite
fields](https://arxiv.org/abs/0709.1979), for CM lifts in p>3 and
certain products. The proposed construction uses neither equality of
zeta functions as a substitute for a cycle nor an assumption of
Kuga--Satake algebraicity. Each neat single surface's self-powers are already covered by [Ito--Ito--Koshikawa,
Proposition 5.3](https://arxiv.org/html/2206.10086#S5.SS1). The specific
mixed correspondence and its nonvanishing proof are the point of this draft.
A known geometric isomorphism would imply the mixed-product claim by that
self-power theorem; none is relied on or ruled out here. The derived-isogeny
results of [Bragg--Yang](https://arxiv.org/abs/2102.01193) have additional
conditions on the prescribed cohomological lattice data and do not supply
an isogeny between these two equations from their equal zeta functions.
