# Classification of one-zero-weight contacts

This is a necessary condition for boundary contacts of the distinct
three-site mixed-phase shape in the intermediate quotient sweep.
Assume the limiting square-root coordinates are finite and nonzero,
with distinct squares, and that exactly one of the three normalized
positive satellite weights tends to zero. Then the projected
coordinate d must satisfy
`(d^2-2d-1)(13d^4-88d^3+242d^2-320d+169)=0`.
This does not classify collisions or axis escapes, and does not
exclude the six points themselves.

In the limit label the zero weight i=1. The positive remaining
weights satisfy `B_2/t_2^2+B_3/t_3^2=0`, hence
`t_3/t_2=+/- i a` and `B_3/B_2=a^2) for a>0.
The zero-weight label cannot be the phase minority, because the
remaining two terms have a nonreal relative phase and cannot sum to
zero for either relative sign. For either other minority label,
the phase-amplitude condition now reads
`B_2 |t_2|=B_3 |t_3|`; hence `a^3=1` and a=1.
After a relabeling and common scale we may take `t=(u,1,i)`.

Use the all-plus stationary equation of the
[cubic quotient](coorbital-five-mixed-cubic-quotient-addendum.md).
It holds at the limiting shape by continuity under the stated
noncollision hypothesis. The edge between 1 and i contributes zero,
and the two remaining edge terms are
`(u^2+1)u^3/(u^2-1)^2` and
`-i(u^2-1)u^3/(u^2+1)^2`.
Their sum vanishes only if
`(u^2+1)^3-i(u^2-1)^3=0`.
The elementary sums of the three roots are
`p=u+1+i`, `q=(1+i)u+i`, `r=i u`.
Eliminating u from the preceding sextic and
`d p r-q^2=0` gives the stated polynomial up to a nonzero
factor 2i. The sextic has no common root with `p q r), so
this calculation does not silently introduce an excluded axis.
The polynomial has two real roots `1+/-sqrt(2)) and four
nonreal roots. Only the real root `1-sqrt(2)) currently has
the [enlarged local exclusion](coorbital-five-mixed-corner-cauchy-addendum.md)
recorded here; continuation through the other values off the
previously excluded real axis remains open.

Replay `python3 verify-coorbital-one-zero-weight-projection.py`
with SymPy. This is an author calculation, not independent
review or a general positive-mass finiteness result.
