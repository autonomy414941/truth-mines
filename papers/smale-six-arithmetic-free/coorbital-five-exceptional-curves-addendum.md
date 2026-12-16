# Physical five-site coorbital exceptions have codimension at least three

**Draft author candidate.** In the four-dimensional simplex of positive
normalized weights of five coorbital satellites, nonisolation of a physical
five-site angular solution can occur only in a real algebraic subset of
dimension at most one. This reduces the outstanding one-primary six-body
boundary obstruction to curves and points. It does not prove that these
exceptional candidates are absent, or treat the interior of the six-body
mass simplex.

Use the notation and pole reduction from the
[codimension-two note](coorbital-five-exceptional-codimension-addendum.md).
In particular the large pair weighs `(p,p x^2)` with `p,x>0`, the fixed
normalized small triplet weighs B, and its constrained signed direct
potential is V_B. The candidate leading triplet shape is a stationary
point z_0 of V_B; there are finitely many signed shapes for each B.
Absorb signs of one cross radical list into its square roots t_j, and put
`eta_j=i±x^3`. The first critical-value coefficient is
`D=p sum B_j eta_j t_j`. A pole requires D(z_0)=0.

## A mixed phase cannot have D'=0

If D and its shape derivative vanish, homogeneity of D of degree -1/2
in the reciprocal positions w_j implies that its derivative on the full
weighted plane `sum B_j w_j=0` vanishes. Thus the three
`eta_j t_j^3` coincide, by the normal gradient of that plane. Equivalently
`w_j^3` is proportional to `eta_j^2`. The two matching phase coefficients
therefore have leading reciprocal ratio a primitive cube root of unity
(the sites are distinct). Also all three reciprocal positions have the same
modulus, because all three eta_j have the same modulus for real x. Swap
the two equal-phase labels if necessary and normalize the reciprocal
positions to `(1,omega,Z)` with `omega=(-1+i sqrt(3))/2` and `|Z|=1`.

The sign-free stationarity test from the
[generic note](coorbital-five-generic-exceptional-set-addendum.md)
has three inputs `X_ij=(w_i+w_j)^2/[w_i w_j(w_i-w_j)^4]`.
After clearing denominators, at `w=(1,omega,Z)` this gives a nonzero
degree-20 polynomial F in Z over Q(omega). If F has a unit root,
that root also zeros its coefficient-conjugated reverse polynomial.
Their exact monic gcd is `Z-omega^2`, as checked by
[the short verifier](verify-coorbital-five-unit-stationary-triplet.py).
This would give all three w_j the same cube, hence all eta_j the same
square. But `(i+x^3)^2-(i-x^3)^2=4 i x^3` is nonzero. Thus a genuinely
mixed phase at a stationary triplet must have D' nonzero.

The previous mixed-phase resultant confines B to a subset of dimension
at most one, and D=0 fixes at most one positive x for each B and shape.
D' nonzero excludes degenerate stationary shapes by the previous
fractional critical-value argument. At a nondegenerate shape the
coefficient of s^2 is linear in p plus a nonzero multiple of p^2:
`L=p l(x)`, `A_-=p(1-x^4)`, and D' is proportional to p.
Hence its vanishing fixes at most one positive p. This proves the
desired dimension bound for mixed phases.

## Common phase: reality of the pair scale fixes the ratio up to a finite set

Here `D=p(i+e x^3) S` for `e=±1` and `S=sum B_j t_j`.
The earlier common-phase resultant confines B to a subset of dimension
at most one. The prior equal-triplet and degeneracy arguments allow
only nondegenerate stationary shapes with S' nonzero. Put
```
C = S'^2/(2 V_B''(z_0)),
U = 2 lambda - B_+,
l(x) = ± x^3(1-x^2)/(2(1+x^2)^2).
```
All local derivatives are evaluated at the fixed limiting triplet, and
the choice in l is the signed direct pair branch. On dividing the
previous s^2 coefficient by p, its vanishing is
```
p = (l(x) U - lambda (1-x^4)) / (C (i+e x^3)^2).
```
C is nonzero. Write A=-lambda/C and H=U/C. For x>0 the denominator
in the resulting ratio cannot vanish. If the ratio were real
identically for real x, multiplying by the conjugate denominator and
separating the even and odd imaginary parts gives the two identities
```
(1-x^4)(x^6-1) Im A - 2 e x^3 l(x) Re H = 0,
l(x)(x^6-1) Im H - 2 e x^3 (1-x^4) Re A = 0.
```
The first forces Im A=Re H=0 by the distinct orders at infinity.
For the second, the two rational functions are not proportional:
after cancellation their ratio is, up to a nonzero constant,
`(x^6-1)/(1+x^2)^3`. Hence Im H=Re A=0. In that event the
putative scale p is identically zero, not a positive solution.
In every other event the rational equation expressing reality has
only finitely many positive roots x, and at each such x the formula
gives at most one p. This proves the same dimension bound for common
phases.

Both phase incidences are semialgebraic in real and imaginary parts
of their signed algebraic coordinates. Each has finite fibres over
the dimension-at-most-one normalized triplet locus. Projecting to
normalized five weights and taking the real algebraic closure
preserves the upper bound on dimension. Take a finite union over
splits and sign choices. Off that union the earlier pole argument
isolates every physical five-site point, and the earlier radial and
collision transfer gives a finite small-satellite neighbourhood at
the specified normalized weight. We do not assert isolation of
components disjoint from physical points; the earlier equal-group
exclusions use the physical critical value. The calculation and
proof are author checks, not independent review or Lean verification.
