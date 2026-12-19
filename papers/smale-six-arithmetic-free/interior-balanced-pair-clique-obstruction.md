# Three independent pair scales cannot support a sourced four-clique divisor

Author proof candidate. This treats the balanced opposition-block case
for a divisor first detected by connected K4+A5/A6, with a nonzero
opposite exterior normal. It does not assess generic K4+A4 partners
or lower-dimensional intersections.

## Projection and continuation of the leading equations

Fix the exterior pair P of a clique detector. If the complete
opposite-normal graph has balanced components covering all six labels,
that edge P extends to a disjoint matching on six labels by pairing
the remaining vertices within their opposite sides. Each pair gives
a genuine multiplicative scale invariance, not just a statement
about tangent vectors at one sample (see the graph audit).
Consequently the remaining four ordinary labels have two disjoint
scale pairs. At a generic point of the mass divisor one may scale
one such pair by lambda while keeping all other masses, including
the exterior ratio r, fixed.

The signed leading equations are algebraic. By generic occurrence
of this detector, along a generic such orbit there is a branch of
solutions over the algebraic closure of the scale function field.
It gives a Puiseux solution near a specified finite value of lambda.
An open subset of the orbit suffices to obtain this algebraic branch;
a physical real family at all lambda is neither needed nor asserted.
The cylinder result for K4+A5/A6 shows the four ordinary masses vary
dominantly: the detector has dimension five in a mass divisor, the
free scale of its exterior pair removes one dimension, and for fixed
ordinary masses only finitely many r are possible. Hence any proper
closed condition on the four ordinary masses can be avoided in
choosing a generic positive base point.

Write m=(a,b,c,d) for the ordinary masses, T their total. To fix the
four-clique coordinates use z_A=1,z_B=-r at the two exterior rows,
with the W-class leading w value normalized to 1. At the ordinary
origin in K4+A5 the z coordinate is 0. In both cases the ordinary
z forces are a-T*r/(1+r), b-T/(1+r), c, d. For A5 the last force
at the origin follows from the sum of the other forces, and its
auxiliary degree term m_i z_i/2 is zero. Normalize the real normal
by the exterior entry -T*r/(2*(1+r)). Since the log normal ratios
are constant at smooth points on a scale orbit, each normalized
entry has the form T times a fixed constant. This holds algebraically
on the leading branch and in particular across the complex scale
variation.

At the negative nonzero lambda_0 at which T=0, the scaled pair of
ordinary masses becomes negative and the remaining pair remains
positive, all nonzero. The signed mass sum is zero. The polynomial
conditions (z centroid and shared-column moment) at that point
give

    sum m_i = sum m_i*z_i = sum m_i*z_i^2 = 0.

The second moment follows by comparing sum(D_i*z_i) with sum(f_i*z_i^2),
where D_i=N_i-m_i*z_i/2, since N_i=0 and f_i=m_i at T=0.
In the full equations at lambda near lambda_0 the moment is a
quadratic in z_C after using the centroid to replace z_D. Its
leading coefficient is -3/2*c*(c+d)/d, since the N contribution
is linear and the far force coefficients at C,D are c,d (an
origin term is immaterial when its coordinate is zero). This
coefficient stays nonzero at lambda_0 generically: if c+d=0
then a+b=0 as well, so each positive mass is matched to its
negative opposite. That locus of equal internal pair ratios
has codimension one in the four ordinary masses and can be
avoided by dominance. Thus the two variable z rows stay bounded.

The limiting rows are distinct. A collision would leave at most
three occupied rows; the moment matrix of powers 0,1,2 forces
the aggregate mass at each to be zero. Since no mass is zero,
the only possible collision partition is then two opposite
pairs, again requiring the same ratio condition. The rows are
also real at this specialization: put z_i=1-(1+r)*xi_i, so
xi_A=0, xi_B=1. The centroid fixes xi_D=-(b+c*xi_C)/d, and the
quadratic for xi_C has discriminant 4*a*b*c*d/d^2>0 because
the signed masses split 2+2. Its leading coefficient
c*(c+d)/d is nonzero.

## An unbounded edge-weight branch cannot escape

Assume some ordinary edge weights have poles at lambda_0. Divide
the weights by their common maximal pole scale and take the
nonzero limiting vector u. All degree sums and z forces of u
vanish because the unscaled right sides are bounded. At distinct
rows this joint homogeneous kernel is one-dimensional: the
zero degree sums give a two-dimensional kernel on the six edges
of a clique, parameterized by AB, AC; the z force at A is a
nontrivial linear condition there because
1/(z_A-z_B)-1/(z_A-z_D) is nonzero. The nonzero vector
u_ij=m_i*m_j*(z_i-z_j)^2 satisfies all zero degree and z force
sums by the moments of degrees 0,1,2, so it spans the kernel.

The exclusive w-force polynomial is homogeneous cubic in the
weights. Dividing by the cube of the same maximal pole scale
would therefore give

    sum_j m_j*(z_i-z_j)^7=0

for each i, after cancelling the nonzero common factor and m_i.
The masses are proportional to the barycentric weights
1/prod_(k!=j)(z_j-z_k), since these are the unique kernel of the
moment matrix on four distinct rows. At i of maximal real z,
the displayed sum is a nonzero multiple of the third divided
difference of the polynomial (z_i-s)^7 on the four rows.
By the mean-value theorem for divided differences its third
derivative is evaluated at an interior point of their interval,
where that derivative is strictly negative. This contradiction
rules out every pole in the ordinary edge weights. No boundedness
of the unencoded w positions is needed.

## Rational check of the bounded limiting equations

With finite weights take their limits in the degree, z-force,
and w-cubic equations. Zero limiting weights are allowed in
this necessary system (no saturation is used). Set
rho=1/(1+r), and scale the weights by dividing by 1+r while
changing the row coordinates to xi. The limiting degrees and
z forces in these coordinates are

    D_i=m_i*(xi_i-rho)/2, f_i=-m_i.

The cubics in xi have the same form as before, up to a nonzero
common scaling. For each affine shape of xi, use the degree
sums and the force at A to express the six scaled weights in
terms of one variable p and rho. The denominators are nonzero
by distinctness. The exclusive cubic equations in p have
coefficients whose total (p,rho) degree is at most three.
For each resultant of two such formal cubics the rho degree
is at most 9 (six coefficient factors of degree at most
3-i for p^i and index sum 9).

The companion rational replay uses the signed sample
(-3,8,-6,1), proportional to barycentric weights of rows
(0,1,2,4). It covers all assignments of these masses to
roles, and both rational shapes up to affine normalization
in each assignment. Each of the 48 charts has three
resultants of full degree 9 with joint gcd one over Q.
Consequently the system is excluded on a Zariski-open set
of signed masses on sum=0, for both shapes. To see that both
shapes are covered after varying masses, over the open set
of nonzero quadratic leading coefficient and discriminant
the affine-shape cover has degree two and is finite. The
failure of degree preservation or gcd one on either sheet
projects to a closed algebraic set, and both sheets at the
positive/negative signed witness are excluded. Permutations
cover each choice of which pair is negative. In particular
this exclusion holds for a generic mass tuple reached by
the negative continuation from positive ordinary masses:
the map scaling one chosen pair to sum zero has image the
entire signed chart with the appropriate 2+2 signs.

Thus neither poles nor finite edge weights can occur on
the proposed balanced scale cylinder. This eliminates the
balanced opposite-pair obstruction for K4+A5/A6. The distinct
five-label K4+A4 strongest type, and intersections where the
generic divisor assumptions fail, remain outside this argument.

## Zero ordinary normal entries force a single-scale contradiction

If any ordinary normal entry vanished identically on a
divisor detected by K4+A5/A6, tangency of that coordinate
Euler vector field would make the divisor invariant under
scaling just that ordinary mass. The same algebraic
continuation to T=0 now produces a signed 3+1 tuple:
one ordinary mass becomes minus the sum of the other three.
The four-mass projection is still dominant. At sum zero,
no two masses are zero-sum partners in such a 3+1 tuple,
so c+d is nonzero, all four z rows are distinct by the
moment argument, and the limiting quadratic has two
distinct (complex) affine shapes. Reality of the row
coordinates is not needed if one checks the homogeneous
kernel directly.

The replay for the signed sample (2,-8,3,3), whose four
affine rows can be chosen as 0,1,(4+2i)/3,(4-2i)/3,
uses exact Gaussian rationals. It checks all 24 row
assignments and both affine shapes. On every sheet at
least one sum_j m_j*(xi_i-xi_j)^7 is nonzero, so the
homogeneous divergent kernel is excluded on an open
set of signed masses, just as the divided-difference
argument excludes it in the real 2+2 case. The same
48 tests have full degree nine and gcd one for the
bounded force resultants. By the same finite-cover and
projection argument, the supposed generic zero normal
entry cannot occur. Thus a generic divisor first
detected by K4+A5/A6 has full six-label normal support.

## Consequence for generic K4+A5/A6 divisors

Conditional on the inherited list and geometric reductions
of strongest shapes, and the prior generic exclusions of
the pure, ordinary-triangle, and mixed paths, the above
full support rules out K4+A4 (and smaller sourced clique
partners). The mixed ten/eleven paths, shared-label
O3--A6--O3, and same-depth split O6+A6 are excluded on
this pair cylinder by their separate scale audits. The
remaining clique partners must be K4+A5/A6. Use the full
opposite-normal graph. It cannot be balanced with all six
vertices, by the three-pair test. With full nonzero support
the unbalanced graph has a two-label cross cover; except
for the five-label star with one isolated normal, a cover
may be chosen to give a pair of distinct rows at a selected
clique pole (vary two isolated labels at its centre
when needed, as detailed in the graph audit). In the star
case the matched-row necessary equations have already
been excluded for every binomial constant. Therefore
some fixed cross-cover distance has a pole at a selected
strongest pole and has no zero at *any* allowable strongest
pole. (For A5, an exterior distance to the W origin
cannot vanish either, since that origin is in the row
distinct from both exterior rows.) A complete fixed-mass
physical curve would make this rational distance constant,
contradicting its pole. This gives a generic divisorial
exclusion when the detecting profile is connected
K4+A5/A6; it does not yet give the corresponding result
when the initial detector is K4+A4.
