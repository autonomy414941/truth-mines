# The shared-label O3--A6--O3 as the detecting profile

Author argument with exact finite-field witnesses; dependent on the
inherited strongest-depth classification. This concerns generic
positive mass divisors, not their intersections.

## Irreducible parameter space and its normal

Use the established auxiliary grid with three positions (1,1),
(r,1),(s,1) on the first ordinary triangle and (1,1),(1,k),(1,l)
on the second. E=(r,k) has no ordinary edges. Write masses
x,y,h,v,j,e in the roles X,Y,H,V,J,E; use V_0 below for the
second row total to avoid overloading the label V. Define alpha
and beta by s=1+alpha*(r-1), l=1+beta*(k-1). The two-centroid
and auxiliary product identity give

    Y_0=y+h*alpha, V_0=v+j*beta, S=x+y+h+v+j,
    e=Y_0*V_0/(S-Y_0-V_0), r=-V_0/e, k=-Y_0/e.

The formulas hold on the actual open leading system: e,
Y_0,V_0 and the denominator are nonzero since r,k are far
nonzero and e is finite and nonzero.

In the first ordinary triangle divide the cyclic weights by
the weight opposite H, so their ratios are (-1-theta,theta,1)
with theta nonzero and not -1. In the second use (-1-psi,psi,1).
All ordinary weights are nonzero and each exclusive circulation
makes its weight sum zero. The two metric cube ratios for
the first triangle give

    A=x^2*(1+theta)^3, B=y^2*theta^3,
    h^2=A*B/(B-A), alpha=-h^2/B,

with the analogous formulas for j,beta replacing y,theta by
v,psi. In particular B-A cannot be zero at an admissible
pole. The parameter space over C with free x,y,v,theta,psi,
then adjoining these two square roots, is irreducible:
the first square class has odd valuation at theta=0,
the second has even valuation there; conversely at psi=0.
Thus the two classes are independent and the extension
has degree four. This covers *all* admissible leading data
via the displayed ratios, not just one selection of real
square-root signs. Its image closure in mass space has
dimension at most five; any detecting mass divisor must be
this irreducible image closure, and the actual leading data over
a dense subset of such a divisor are dense in the parameter
space (a proper subset has dimension at most four). Thus a
rational nonidentity on the parameter space rules out an
identity on the detecting divisor with its actual conormal.

The two common edge scales mu and nu follow from the shared
forces at the unshared rows H and J: those forces are h
and j, respectively. E has no source at their unmatched
rows. The other armless force equations follow from their
zero force sum and zero force moment, or directly from
e*k=-Y_0 and e*r=-V_0. The leading log-normal is the
auxiliary product vector plus the ordinary incident degree
sums, in the convention already used: at a vertex i the
auxiliary term is m_i*z_i*w_i/2, and each triangle to
which i belongs contributes minus its opposite edge
weight, since that triangle's edge sums vanish. This
defines a rational expression for the conormal up to
scale. The witness first checks the cubic and local force
formulas on the exact samples. Their lifts use the two
square equations with nonzero derivatives 2*h,2*j.
All finite-field identities used as nonidentities below
are along this parameterization, not assertions of
finite-field positivity.

## Rival strongest poles

The exact script checks all 62 nonempty proper subsets
of the normal and shows that none has identically zero
sum. In particular all six labels occur in the normal,
there is no opposite-equal pair, and each five-label
mass projection is dominant. This rules out the
pure auxiliary normal, the two same-depth split ordinary
triangle cases (each triangle's normal sum must vanish),
and the connected K4+A5/A6 (whose exterior pair must
sum to zero). K4+A4 and smaller single-group supports
do not have six normal entries. The single O3+A6 split
3+3 needs a zero-sum triple and the split 4+2 needs an
opposite pair. Smaller ordinary triangle and the
five-label mixed-ten formulas require a relation on at
most five masses. The earlier source-free and disjoint
profile exclusions apply as before. The mixed-ten
six-mass cubic and the mixed-eleven six-mass cube
condition from the two-triangle scale audit are
nonidentities for all 720 assignments of their masses
in each case (exact checks in the same script). This
leaves only the shared-label path, conditional on the
existing depth-shape reductions.

It is not necessary to distinguish every wing assignment
of another path. For such a path, the two unmatched
row forces and the cubic identities imply the existing
univariate degree-three test after normal scale is
fixed by its auxiliary-only label. Test this system in
all 672 label assignments for which the unordered pair
of the shared label and E changes. The first cleared
force equation has full degree three and its finite
quotient has joint gcd one with the other five
polynomials, with no deletion of boundary factors.
Thus the ordered roles may exchange or the wings may
change, but the unordered pair cannot change on this
generic divisor. Each lift uses a nonzero leading
coefficient in the tested monic quotient and the
nonsingular two-square parameter point.

## The fixed metric edge

At any strongest pole that remains, the pair X,E is
the same. The two coordinate differences of that pair
are nonzero already at the absolute auxiliary depths
(the missing cell has r,k both different from 1).
Their sum of depths is -gamma by the auxiliary strongest
order. Therefore the squared distance of this pair
has a pole at every allowed positive strongest pole
and in particular never vanishes there. A zero of
this squared distance on a complete normalized
positive-dimensional physical fibre would itself
produce a positive strongest order and hence one of
these poles. Thus it would have no zeros while having
a pole, impossible for a rational function on a
complete curve. This excludes the generic divisor of
the shared-label path. The same-depth split O6+A6 as
the first detector and lower-dimensional intersections
are different remaining cases.
