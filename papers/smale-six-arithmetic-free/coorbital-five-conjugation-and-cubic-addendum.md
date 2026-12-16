# Conjugate-symmetric triplet poles and the cubic critical value

**Draft author candidate.** No physical coorbital 2+3 pole can have a
triplet shape invariant under conjugation up to a weight-preserving
relabelling. In particular the whole common-phase branch is excluded
when the small triplet has two equal weights, even for arbitrary
positive weights of the opposite pair. This removes the common-phase
part of the finite candidate list in the family (1,1,1,r,u). The
mixed-phase candidates without the indicated conjugation symmetry
remain open, as does the general one-primary boundary. The last section
gives a cubic critical-value test for those remaining curves, not a
claim that it excludes them.

## Conjugation-equivariant shapes

A projectively real reciprocal triplet w cannot be constrained
stationary. In its weighted plane, positive B and nonzero real w
require both signs, so exactly two reciprocals have the same sign.
Normalize that pair to (1,v), v>0, v not 1. At a real shape their
signed direct term is proportional to i sqrt(v)/(1-v), whose real-v
derivative is nonzero. The other two chords have positive distance
squares, so their derivatives along this real parameter are real.
The three derivatives cannot cancel. Overall projective scales do
not affect the signed direct triplet potential.

For the remaining conjugation-equivariant possibility choose a
nonreal conjugate pair of reciprocal labels at equal weights and
normalize the fixed singleton reciprocal to 1. Then
`B=(1,1,u)`, `w=(W,conj(W),1)), `Re W=-u/2`, and
`t=(T,±conj(T),1)` after absorbing the cross radical signs. The
choice t_3=1 does not restrict the other two signs. The pair mass ratio
is x^2, and x=1 was excluded in the earlier equal-pair note. Write
the two possible cross phases as `eta=i+e x^3` and
`eta'=i-e x^3=-conj(eta)`.

If the conjugate pair has the same phase but the singleton has the
other phase, the first critical-value coefficient can vanish only if
eta'/eta is real or purely imaginary, since the sum of the first
two t values is real or purely imaginary. For x>0 the real option is
impossible, and the imaginary option requires x=1. If instead the
conjugate pair has opposite phases, relabel it so that the singleton
phase matches the first. The first two weighted phase terms are then
either purely imaginary or real, because their t values are conjugate
or negative conjugate and the phases are negative conjugates.
The singleton term u eta has nonzero real and imaginary parts, so
the first coefficient cannot vanish. This excludes both mixed patterns.

In the common-phase branch the condition is
`T ± conj(T)+u=0`. It requires the plus sign and Re T=-u/2.
If |W|=1 then |T|=1 and Re W=Re(T^-2)=2(Re T)^2-1; since
Re W=Re T=-u/2<0 this forces u=1. Equal triplets were excluded
previously. Thus |W| is not 1. The signed 12 distance is real:
its square is positive since W/conj(W) is on the unit circle
and the sites are distinct. The 13 and 23 distance squares are
conjugate, nonreal (since Im W is nonzero and |W| is not 1).
The signed triplet direct energy V_B at the limiting shape is real:
the physical critical value is real and the only other constant terms
are the direct pair (with limiting position ratio -1/x^2) and real
mass constants. Hence the 13 and 23 signed inverse distances must be
conjugates. A sign mismatch would give a nonzero imaginary sum.

Use the shape and normal coordinates
`w=((m-u)/2+i z,(m-u)/2-i z,1)`, with m the reciprocal weighted
moment. Both V_B and the coherently signed common-phase sum S
are real for real z,m near the limiting point. Thus V_B'', S',
the transverse derivative lambda, and the limiting B_+ are real
in these coordinates. The earlier S' argument gives S' nonzero, and
a degenerate stationary order is excluded by the fractional
critical-value test. The second coefficient from the
[codimension-two note](coorbital-five-exceptional-codimension-addendum.md)
now has imaginary part, up to an overall sign,
`p^2 x^3 S'^2/V_B''`, which is nonzero. This excludes the common
phase for every such conjugation-equivariant shape.

For the entire two-equal triplet B=(1,1,u) in the common phase, the
[earlier two-valued elimination](coorbital-five-two-valued-addendum.md)
has a necessary quadratic q test independent of the pair weight ratio,
because common-phase cancellation is just S=0. Its stationary remainder
is a real linear polynomial in q with coefficient gcd (u-1)(u+2).
For u>1 the q roots are nonreal and so fail this remainder; u=1 is
already known. For 0<u<1, both q roots are
`(1±sqrt(1-u^3))^2` in (0,4), so
`q=(1+v)^2/v` forces |v|=1. Since the third reciprocal is
`-(1+v)/u`, normalizing it to 1 makes the equal-weight pair conjugate.
The conjugate-symmetry exclusion therefore applies. No new root-count
or comparison with the opposite pair mass is needed.

## Third coefficient for the other shapes

Keep the coordinates of the codimension-two note, with large first
position s^-2, large ratio a, small positions b_j, and the small
reciprocal weighted moment m. Let `a_1=1,a_2=a). At fixed a,z,m
the signed direct cross energy is exactly the sum
```
sum_ij A_i B_j s sqrt(-b_j/a_i)/(1-s^2 b_j/a_i)
  = s D(a,z,m) + s^3 K(a,z,m) + O(s^5),
K(a,z,m)=sum_ij A_i B_j sqrt(-b_j/a_i) b_j/a_i.
```
All radicals are the fixed local signs. Write a_0=-1/x^2 and evaluate
the following coefficient functions at a=a_0,m=0 as functions of z.
Let H_2=2L lambda-L B_+-lambda A_- be the previous reduced quadratic
coefficient before imposing the shape stationarity. The reduced cubic
coefficient is
```
H_3 = K + (2 lambda-B_+) D_a/(p x^2) + (2L-A_-) D_m.
```
Indeed the transverse coordinates divided by s^2 have leading values
2 lambda and 2L. The quadratic coefficient is already stationary with
respect to those coordinates at these values, so their O(s) corrections
do not contribute to s^3. Direct within-group terms and the moment-product
term at frozen scaled transverse coordinates have only even powers of s;
the two terms displayed come from the first transverse changes in s D.

Every surviving positive-ratio pole has nondegenerate V_B, by the
[exceptional-curves note](coorbital-five-exceptional-curves-addendum.md).
At its limiting shape z_0 set `delta=-D'/V_B''`.
The necessary coefficient of s^3 after shape stationarity is
```
H_3 + H_2' delta + D'' delta^2/2 + V_B''' delta^3/6 = 0.
```
Terms involving the second-order displacement cancel since
`D'+V_B'' delta=0`. This is a new algebraic condition on the
remaining curve candidates; whether it cuts each component is not
established here. The proof is an author check, not independent review
or Lean formalization.
