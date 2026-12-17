# A mixed Tate determinant for an explicit ordinary and height-two K3 pair

**Draft for independent proof and novelty review.** This note concerns two
specific K3 equations over F_277, not arbitrary K3 products or the general
Tate conjecture. It does not settle the separate rank-eight different-height
example. Run `node papers/tate-p277-mixed-determinant/check_spectra.js` for the
arithmetic certificates. The script does not machine-check the geometric proof.

## Statement

Put p=277, m=49, b=3m-2=145; then 3m^2=1 and m^3=201 in F_p.
For d=1 and 206, let Y_d be the minimal resolution of the double plane
with affine equation
```
w^2=(x^2+y^2)(2x+y^2)^2 + b(x^2+y^2)^2 + d.
```
The proposed result is Tate cycle-class surjectivity over every finite
extension of F_p, in every codimension, for all Y_1^a x Y_206^b'.
The two surfaces have heights 1 and 2, respectively. Each has
transcendental rank ten, and the proof constructs a mixed class that
requires five transcendental factors from each surface; it is not
obtained by a mixed isogeny of their H^2.

## 1. The surfaces and a split algebraic transfer

Homogenize the displayed branch equation with z. At z=0 the branch
polynomial is (x^2+y^2)y^4. Its two points with x^2+y^2=0 are smooth.
At (x,y,z)=(1,0,0), completing the square with respect to z leaves
first term b/(4+b) times y^4, which is nonzero. This is an A3 double
point of the surface. In the affine chart write A=x^2+y^2 and B=2x+y^2.
For y=0 a branch critical point would force x=0 and d=0. For y nonzero
take y^2 as coordinate and subtract 2x times the y^2 derivative
from the x derivative: the difference is 4AB(1-x). The AB=0 case
would force A=B=0 and d=0. At x=1 the remaining cubic in y^2 has
coefficients 1,5+b,8+2b,4+b+d; it is relatively prime to its derivative
for d=1,206 in F_277. This proves geometric regularity away from A3.
The canonical double-plane formula and the crepant resolution give
a K3 surface in both cases.

Set x=1-r*t and y=r+t. Then
```
s=1+r^2, u=1+t^2,
x^2+y^2=s*u,        2*x+y^2=s+u,
w^2=s*u^3+u*s^3+3*m*s^2*u^2+d.
```
Let R be a smooth projective model of the resulting incidence surface.
The original surface is the quotient by S swapping r and t.
Let A_r and B_t change the signs of r and t, respectively. They
commute and S conjugates B_t to A_r. The product A_r B_t descends
to y -> -y on the K3, fixing w. It is anti-symplectic and has a
fixed curve. Its tame quotient is rational: no isolated fixed
point is possible (its tangent determinant would be +1); the
nonempty branch divisor gives negative Kodaira dimension by
the canonical double-cover formula, and irregularity is zero.
It follows that only the -1 part of this involution contributes to
T(Y_d), the perpendicular complement of geometric divisor classes
in H^2.

On the A_r B_t=-1 summand of the transcendental H^2 of R, S
interchanges the two B_t eigenspaces. Thus the S-invariants are
isomorphic to the B_t-invariants: a B_t-invariant vector v maps
to v+Sv, and projection back to B_t=+1 is an inverse. These are
algebraic projectors; rational maps may be resolved, as surface
blow-ups only add divisor classes. Finite quotient pull-push
identifies transcendental realizations with invariants, by
transfer; the birational comparison may also be made by
normalizing the graphs and resolving the two-dimensional models.

The B_t quotient is the elliptic surface over the r-line obtained
by treating the equation above as a cubic in u. Completing its
cube gives the monic form
`Y^2=X^3+s^2(d-m^3*s^4)`, with s=1+r^2. The odd sector for
r -> -r is the quadratic twist over the s-line by s-1. Indeed,
write L=s^2(d-m^3*s^4). Over the r-line, X'=r^2 X and Y'=r^3 Y
identify Y^2=X^3+L with Y'^2=X'^3+(s-1)^3 L. The deck involution
on the target changes Y' to -Y'. Equivalently the twist is the
quotient by the product of the deck involution and elliptic
inversion. Inversion acts as -1 on relative H^1; on the
transcendental surface part the other Leray pieces consist of
divisor classes. Thus the twist pull-push realizes precisely the
odd-in-r transcendental summand, with degree-two transfer.
Let C_d be the smooth normalized cyclic cover
```
eta^6 = s^2 (s-1)^3 (d-m^3*s^4).
```
Up to finite extension the twisted elliptic surface is a quotient
of E x C_d, for E: y^2=x^3+1. The map is X'=eta^2*x and
Y'=eta^3*y. Its diagonal group sends eta to zeta*eta, and
(x,y) to (zeta^(-2)*x,zeta^(-3)*y). Only inverse characters of
these two actions survive; averaging their graphs gives the
algebraic idempotent. After resolving the rational maps,
finite pull-push gives inverse maps on that invariant
transcendental summand. Only primitive order-six characters of
H^1(C_d) pair with H^1(E). At 0, the four simple quartic roots,
1, and infinity the branch exponents are [2,1,1,1,1,3,3].
Because each gives nontrivial tame inertia for a faithful
character, the rank-one lisse sheaves have no invariant boundary
contribution; their H^1 dimensions are 7-2=5 each. On any of the
proper elliptic models the other Leray pieces in H^2 are algebraic
(fiber, section or multisection, and vertical components).
Consequently the ten-dimensional invariant tensor above identifies
with T(Y_d) up to removal of algebraic classes. Section 2 shows
there are none in this packet, so we obtain inverse algebraic
maps on the full ten-dimensional realizations.

## 2. Exact Frobenius and the relation lattice

Let K=Q(omega), omega^2+omega+1=0, zeta=1+omega, and pi=19+12*omega.
E has trace 26, with roots pi and conjugate pi. For the sextic
twists of E the six traces are pi^n*zeta^j plus their conjugates,
where the orientation of j can be determined from the twist
of the first primitive-field generator. In the trace formula
sum over s in F_(p^n) with weight minus the quadratic character
of s-1, excluding s=0 and the zeros of d-m^3*s^4. The minus sign
is the H^1 trace sign. Multiplying the six sums by the
corresponding pi^n*zeta^j gives the trace on one K sector; the
other is conjugate. For n=1,2,3 this yields total traces
(329,-201445,-50924896) and (277,111631,-47111606) for d=1,206.
The script checks the generator of each finite field by cycling
through all nonzero elements. It computes the two sector Newton
identities with integer pairs in Z[omega].

For the monic quintic in one sector write coefficients a_j
with a_0=1. Weight two gives a_(5-j)=a_5*conj(a_j)/p^(2j);
the checked a_2 is nonzero, so the first three traces suffice.
The script prints both full rational degree-ten polynomials
(the sector quintic times its conjugate).
The slopes of the two rational polynomials are respectively
0,1 (eight),2 and 1/2 (two),1 (six),3/2 (two).

Over K each sector splitting group is S5: at split primes 67
and 37 the first quintic gives a 5-cycle and a transposition;
the second gives a 5-cycle at 7 and (2,3) at 223, whose cube
is a transposition. In either case a transitive subgroup on
five letters containing a transposition is S5 (prime-degree
primitivity and the connected graph of conjugate transpositions).
The fields are distinct: the orders of Frobenius at the same
split prime over 7 are 6 and 5. The rational degree-ten
polynomials are irreducible: the quintics are irreducible over
K and distinct from their conjugate, as their traces show.
Since neither polygon is entirely slope one, the irreducible
packets contain no roots of the form p times a root of unity.
This identifies them with T(Y_d) and proves the stated heights
from the K3 slopes.

For each surface, choose the five normalized roots in the pi
sector. Their opposite sector consists of the reciprocal roots.
Under the Galois group over K the five-dimensional rational
permutation module splits as constants plus the standard
four-dimensional module. The latter maps injectively to the
multiplicative root span modulo torsion: the map is Galois
equivariant, irreducibility leaves only injectivity or zero, and
the p-adic valuations within the sector cannot all be equal
by the slope multiplicities above. The two standard modules
remain irreducible on the common compositum and have
different action kernels, given by their distinct splitting
fields. Their images are therefore independent. They cannot
intersect the invariant span. The sector constant coefficients
are zeta^5*pi^6*conj(pi)^4 and zeta*pi^6*conj(pi)^4, respectively;
up to torsion the products of the normalized five roots are
both pi/conj(pi), nontrivial. It follows that the only
relation beyond reciprocal pairings is equality of the two
fivefold products modulo torsion. This also implies stable
distinctness of the individual roots. The corresponding mixed
determinant line is Tate over F_(p^3) (and must be treated in
addition to the reciprocal pairings).

## 3. Algebraize the determinant of the two coefficient factors

We use a paired-branch calculation and a one-node specialization.
First let C be a smooth cyclic degree-six cover of P^1 with
twelve branch points, whose exponents are four 1's, four 5's,
one 2, one 4, and two 3's. Let chi be a faithful character.
In C^10 take the quotient by the subgroup of
(mu_6)^10 semidirect S_10 where the product of the ten scalar
factors is one. Call this quotient Z. Transfer and the odd
Kunneth degree H^1(C) identify the chi component of H^10(Z)
with the alternating line det H^1(C)_chi. Indeed, all
characters in the tensor must be the same, and permutations
act with cohomological signs.

Over Sym^10(P^1)=P^10 the residual cyclic equation for Z
is the product of the twelve evaluation hyperplanes raised
to their branch exponents. This follows by multiplying the
ten cyclic equations and taking symmetric functions. The
twelve evaluations have a unique linear relation with all
coefficients nonzero (any eleven are independent on
degree-ten polynomials). Rescale them into a hyperplane
sum y_i=0, and let y_i=x_i^6. The resulting cover is the
Fermat tenfold F: sum x_i^6=0. It dominates Z, which is its
quotient by the kernel of the character on the diagonal
group given by the twelve exponents. Work over algebraic
closures or finite extensions so that the nonzero scalar in
the cyclic equation has a sixth root. Normalization and
transfer for finite quotients justify these statements even
where Z is singular.

The Fermat character and its inverse pair the exponents across
six disjoint pairs. On the Fermat tenfold take the maximal
linear 5-plane L defined by x_(2i)=nu_i*x_(2i-1), nu_i^6=-1,
in paired coordinates. The character projection of [L] is
nonzero. For completeness, when a diagonal translate gL
matches in r of the six pairs, the intersection dimension is
r-1 and its intersection number with L is
(1-(1-6)^r)/6. For r>0 this is the top excess Chern
coefficient of (1+H)^r/(1+6H); for r=0 both sides are zero.
In the sum defining the character projection, the constant
term cancels, and each relative-ratio sum equals -6 because
its character is nontrivial. The sixfold product is nonzero.
Thus the corresponding Fermat character line is algebraic.
Write f:F -> Z and g:C^10 -> Z for the quotient maps.
The cycle Gamma of the fiber product is the sum of the
closures of its generically reduced components over the
free locus on Z; each has multiplicity one there. If p_F
and p_C are its projections, p_C*[Gamma]=deg(f)[C^10], with
deg(f)=6^10 (the order of the diagonal character kernel).
For any class eta on Z, p_F^*f^*eta=p_C^*g^*eta. The
projection formula using the fundamental cycle gives
Gamma_*(f^*eta)=deg(f)g^*eta. In particular the projected
Fermat class, which is proportional to f^*eta for a nonzero
chi class eta by quotient transfer, maps onto the alternating
line. This uses no cycle class operation on singular Z.

Let J_chi be the ten-dimensional rational primitive factor
of J(C), whose H^1 has the two ten-dimensional complex
character spaces. Choose an algebraic map a:C^10 -> J_chi
by summing Abel--Jacobi maps and projecting up to isogeny.
On the chi determinant its pullback is a nonzero multiple
of the alternating line, since repeated factors vanish
(chi^2 is nontrivial). The same holds for the inverse
character; their images cup to a nonzero multiple of the
top class, because the character spaces of H^1(C) pair
perfectly. Thus a is dominant and generically finite, and
a_* a^* multiplies by its nonzero degree. Pushing forward
the alternating algebraic class realizes the determinant
on J_chi without any inverse Lefschetz correspondence.

Now form the admissible one-node degeneration whose two
base components carry C_1 and C_206, with inverse deck
action on the latter. On each component put its exponent-3
infinity point at the node. The six remaining exponents per
component are [2,1,1,1,1,3] and [4,5,5,5,5,3]. Their union
is exactly the paired datum just treated. One explicit
smoothing takes the first six branch coordinates multiplied
by epsilon and the second six fixed in inverse coordinates,
chosen away from zero and infinity after affine shifts.
In the blow-up chart x=epsilon*s, the first product has an
epsilon^9 factor. After epsilon=v^2 divide the covering
coordinate by v^3 on that chart. On the second component the
first product reduces to x^9. Normalizing yields the two
desired covers, up to constant twists, and over the node
the inertia has order two (9 mod 6 is 3). More explicitly,
the base local equation is AB=v^2. In the strict henselian
local equation remove a unit sixth power and divide the
covering coordinate by A to reduce z^6=A^9 to z'^6=A^3.
There are three pieces z'^2=xi A; after scalar changes
their normalized charts have A=a^2, B=b^2, ab=v.
The inertia fixes a node and acts via (a,b) -> (-a,-b).
The three nodes give three edges of the dual graph. No primitive sixth character occurs in the graph
module: the edges are a permutation orbit of mu_6/mu_2.
This can also be seen from the normalization exact sequence
and then remains true after subdivision.

Raynaud's semistable Jacobian description has torus given by
the graph and abelian quotient given by the normalization.
Both graph subquotients in the semistable H^1 monodromy
filtration (weights zero and two) vanish after the primitive
idempotent, since the primitive sixth character is nontrivial
on mu_2. The remaining subquotient is the H^1 of the two
normalization factors. Thus the Tate module of the primitive
abelian factor is unramified and the Neron--Ogg--Shafarevich
criterion gives good reduction. The inclusion and retraction
up to isogeny extend as maps of Neron identity components.
On the abelian quotient of the special fiber they identify
its abelian scheme with the product of the two primitive
factors up to isogeny; the torus is annihilated by the
idempotent. Apply cycle specialization to that abelian
scheme. Smooth proper base change identifies the generic
determinant with the special one and preserves its nonzero
character class. The resulting algebraic
determinant is the product of the respective fivefold
determinants with opposite characters. Pull it to the
curve products by Abel--Jacobi and the H^1 projectors.
The five elliptic pi lines and five conjugate pi lines are
paired by algebraic elliptic diagonal classes. Multiplying
these and using the explicit split transfer of Section 1
gives the mixed determinant class on the two K3s. For example,
after choosing ordered Frobenius eigenbases on the two
five-dimensional sectors, the special exterior product pulls
back to an alternating sum whose ordered term has coefficient
one in each sector, up to the nonzero choice of generator.
Each elliptic pairing has nonzero projection onto its chosen
reciprocal pair. Thus the composed cycle on the K3 product
has a nonzero projection on this ordered ten-factor tensor.

## 4. All mixed powers and limits of the result

After finite field and coefficient extensions, use algebraic
Frobenius polynomials to project to each simple line. All
Tate tensors are generated by inverse-root pairings and
powers of the mixed determinant or its conjugate, by
Section 2. Inverse-root pairings within one surface are
supplied by its algebraic diagonal and the projectors.
Divisor and degree-zero/four Kunneth projectors handle the
algebraic summands of each surface. Thus the cycle span
contains the fixed tensors. Faithful coefficient extension
descends the span. A cycle obtained over a finite field
extension gives a cycle for a fixed class over the smaller
field by pushforward (the Galois trace), divided by degree.

Prior art: Ito--Ito--Koshikawa's [Proposition 5.3](https://arxiv.org/html/2206.10086#S5.SS1)
covers self-powers of neat K3s. [Yu, Corollary 3.4](https://doi.org/10.1215/kjm/1250271381),
following Zarhin, treats the product of one copy of each of two
finite-height K3s of different heights, where no mixed transcendental
pair occurs. Neither result covers the mixed degree-ten determinant
or its algebraization. The genus-zero cyclic quotient/Fermat proof is
a special-case construction of the kind used by
[Schoen](https://www.numdam.org/item/CM_1988__65_1_3_0/) and by
[Hippelainen, v2, Theorem 4.1](https://hexagonmath.org/2610.00371v2).
The general claims in that latter preprint are not needed
here. The proposed contribution is the explicit different-height
pair, its split geometric reduction, and the exponent-three
specialization that turns the mixed Tate determinant into a
paired-branch algebraic cycle. No blanket theorem on tenfolds
of Weil type is claimed.
