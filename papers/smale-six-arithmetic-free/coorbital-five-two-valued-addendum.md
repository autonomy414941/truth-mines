# Coorbital isolation with three equal and two equal weights

**Draft author candidate.** At every positive coorbital weight vector
proportional to `(1,1,1,r,r)`, every physical five-site angular solution is
complex-isolated. Hence the one-primary six-body boundary has a uniform
small-total-satellite finite neighbourhood at each such normalized vector.
This does not settle the other exceptional coorbital weights or the interior
of the six-body mass simplex.

Use the existing [pole reduction](coorbital-five-site-intermediate-pole-obstruction.md),
[equal-pair exclusion](coorbital-five-four-equal-one-outlier-addendum.md)
and [equal-triplet exclusion](coorbital-five-equal-triplet-all-pairs-addendum.md).
The only split still possible has pair weights `(1,r)`, small-triplet
weights `(1,1,r)`, and three distinct reciprocal leading positions
`(1,v,-(1+v)/r)`. All entries are nonzero. The constrained stationary
triplet must satisfy the sign-free equation in the
[generic exceptional-set argument](coorbital-five-generic-exceptional-set-addendum.md).
Writing `X_ij` as there, multiply by the square of their common denominator
to get `F(v,r)` of degree 22 in v.

Put `x=sqrt(r)>0`. After absorbing the freely chosen signs of the local
square roots `t_j=sqrt(b_j)`, the cross-energy cancellation is
`a t_1 + b t_2 + r c t_3=0`, where each of a,b,c is `i+x^3` or
`i-x^3`. Simultaneous sign interchange follows by conjugation and an
overall minus sign; swapping the first two labels swaps their phases.
Thus there are three cases: all common, first two common and third
different, or first two different with the third matching the first.
After scaling `t_1=1`, solve for `t_3` and use
`1+v+r/t_3^2=0`, with `t_2^2=1/v`. Elimination gives the necessary quartic
```
Q(v) = ((v+1)(a^2 v+b^2)+r^3 c^2 v)^2
       -4 a^2 b^2 v(v+1)^2.
```

## Mixed phases

Set `x=i y`, so `r=-y^2` and remove the common factor i from a,b,c.
Now their entries are `1±y^3`. A physical ratio requires nonzero purely
imaginary y. At this y the leading coefficient `a^4` of Q cannot vanish.
Compute the pseudo-remainder U of F modulo Q and remove any common
content dividing a power of that leading coefficient. If Q and F share
a root, multiplication by U on the four-dimensional quotient by Q is
singular. A determinant P over the integer polynomial ring tests this:
its kth column is the pseudo-remainder of `v^k U`, divided by no
denominators. Each column differs from the quotient multiplication
column only by a nonzero power of the leading coefficient at the points
being tested. Since P has real coefficients, a purely imaginary common
root requires `P(y)=P(-y)=0`. In the two phase patterns, exact polynomial
gcd gives, up to nonzero constant factors,
```
y^72,
y^72 (y^2-1)^8 (y^4+y^2+1)^4.
```
Neither has a nonzero purely imaginary root.

## Common phase

Write `q=(v+1)^2/v`. The quartic becomes
`q^2+(2r^3-4)q+r^6=0`. Divide the reciprocal stationary polynomial F
by `v^11` and express the result in q using the recurrence for
`v^k+v^-k`. Its remainder modulo the quadratic is linear in q; the gcd
of its two coefficients is `(r-1)(r+2)`. Thus for `r>1`, when both
quadratic roots are nonreal, the real linear remainder cannot vanish.
The equal case `r=1` is already excluded. For `0<r<1` the exact
resultant root count leaves a single candidate r in
`(0.9627678,0.9627679)`. The remainder test gives `q<1`, hence
`q=(1-sqrt(1-r^3))^2` and `0.43<q<0.49`. Here `|v|=1`,
`|d_12|=sqrt(4-q)>9/5`, and both other chord magnitudes exceed 3/2:
`|d_13|^2=|d_23|^2=(1+q/r+q/r^2)r/sqrt(q)`.
These bounds hold for either sign of each distance.

At the pole the limiting angular energy is pair direct plus pair
indirect, plus triplet direct and the triplet self term
`(2+r^2)/2` (the vanishing leading reciprocal moment kills the
triplet product of moments). The cross direct terms tend to zero and
the effective indirect cross product tends to zero after writing
the two total moments as in the preceding pole reduction; equivalently,
use its constant term `V_{A,0}+V_B`.
The pair ratio is `-1/r`, so the pair direct magnitude is at most
`r/2` and its indirect term is `(1+r^2)/2`.
In particular the real part of the limiting energy is less than
`3/2+0.97^2+0.97/2+5/9+4(0.97)/3<4.78`.
At a physical stationary point the energy is at least
`(3+2r)^2/4-(3+2r^2)/4>4.84`, since each pair term
`1/d-1+d^2/2` is at least 1/2 for positive d. Energy is constant on a
signed stationary curve through a physical point. The inequality
therefore excludes the last common-phase pole of a physical curve;
it does not exclude all purely complex stationary curves.

Any positive-dimensional fibre through a physical point would yield
a signed stationary curve and a pole of some normalized position
ratio on its projective normalization. Thus the physical points
are complex-isolated. The previously established radial singleton
transfer for distinct limiting sites and the up-to-four-site
treatment for coalescing sites give the claimed six-body neighbourhood.
The exact [verifier](verify-coorbital-five-two-valued.py) uses SymPy.
For prior-art scope, the symmetric relative equilibria studied by
[Deng–Hampton–Wang](https://arxiv.org/abs/2203.00163) are not the
claim here, which imposes no symmetry on the configurations.
The analytic reduction and exact verification are author checks,
not independent review or Lean formalization.
