# Excluding all common-phase physical coorbital poles

**Draft author candidate.** A common-phase 2+3 pole of a physical
five-site coorbital curve is impossible for any positive weights.
The one-primary boundary candidates left by the previous finiteness
result are therefore all mixed-phase. Their finite set is not enumerated
or excluded here. This is not a result on the interior with six
strictly positive masses.

## Real simplex coordinates for a common phase

Use the [pole and sign reduction](coorbital-five-common-phase-finite-addendum.md).
Let the three signed square roots be t_i, their positive weights B_i,
and Q_i=|t_i|^2. Common first-coefficient cancellation and reciprocal
moment cancellation give
```
sum B_i t_i=0,   sum B_i/t_i^2=0.
```
The two real rows formed by the real and imaginary parts of
`sqrt(B_i)t_i/Q_i` are orthogonal and of equal squared norm L>0
(by the conjugate of the second equation). Their unit normal is
proportional to `sqrt(B_i) Q_i`, by the first equation. Put
`h_i=B_i Q_i^2/(sum B_j Q_j^2)`. The scaled Gram matrix of the two
rows is the orthogonal projector with diagonal `1-h_i` and off-diagonal
`-sqrt(h_i h_j)`. Its diagonal gives
`Q_i^3 proportional to h_i/(1-h_i)` and
`B_i proportional to Q_i(1-h_i)`. Thus by common scaling we may
put `z_i=(h_i/(1-h_i))^(1/3)` and take
```
B_i=z_i(1-h_i),   |t_i|^2=z_i,
t_1=sqrt(z_1),
t_i= -sqrt(z_i h_1 h_i/((1-h_1)(1-h_i)))
     ± i sqrt(z_i h_j/((1-h_1)(1-h_i))),  {i,j}={2,3}.
```
The two imaginary signs are opposite by the first cancellation equation;
take plus for label 2 by conjugation. Relabel so
`0<h_1<=h_2<=h_3` and `sum h_i=1`. The possibilities of stationarity
and a real physical critical value are invariant under these operations
and a corresponding relabelling of the four sign choices.

## Analytic exclusion of the thin boundary

Write Y_ij for the rational square roots of the stationary inputs,
`Y_ij=(t_i^2+t_j^2)t_i^3t_j^3/(t_i^2-t_j^2)^2`.
A signed sum of the three must vanish. Let delta_ij be the phase
difference between t_i and t_j. The projector gives
`cos(delta_ij)=-sqrt(h_i h_j/((1-h_i)(1-h_j)))`.

If `h_2<=0.011`, then `z_2<0.224`, `z_3>3.54`, and
`z_2/z_3<0.064`. For i=1,2, the quotient
`Y_i3/(t_i^3 t_3)` is `(1+w)/(1-w)^2` with `|w|<=z_2/z_3`,
so it differs from 1 by less than 0.225. The bound
`|cos(delta_12)|<0.012` gives `|cos(3 delta_12)|<0.036`.
Each sum or difference of `t_1^3,t_2^3` therefore has magnitude
greater than `0.98 |t_2|^3`. Meanwhile
`|Y_12|/(|t_2|^3 |t_3|)<0.255`, using
`|t_1^2-t_2^2|^2=(z_1+z_2)^2-4 z_1 z_2 cos^2(delta_12)`.
Even after both approximation errors `0.45`, the 13 and 23 terms
cannot be cancelled by Y_12.

If `h_2>=0.01` and `h_1<=0.00002`, then `z_2>0.2`,
`z_3<4.7`, `z_1<0.028`, and `cos^2(delta_23)>0.994`.
Hence `|Y_23|>(z_2z_3)^(3/2)/(2(z_2+z_3))>0.087`.
But each `|Y_1j|<0.017`, from the estimate
`z_1^(3/2) z_j^(1/2) (1+r)/(1-r)^2` with `r=z_1/z_j<0.14`.
Again no signed sum can vanish. These bounds cover the complement
of the finite rectangular search near the boundary.

## Global interval computation and local certificates

At a physical pole, the signed triplet direct value must be real.
After removing its imaginary-unit factor, the required real part is
the signed sum of the real parts of
`B_i B_j t_i t_j/(t_j^2-t_i^2)`. If the stationary signs are
`(1,a,j)), those real-part signs are `(1,-a,j)) by the
weighted Wronskian signs. The verifier tests the two real stationary
components and this real-part condition in each branch.

Run [the verifier](verify-coorbital-common-phase-global.py) to generate
the shifted polynomial over Q(sqrt(-3)) and run
[the outward interval search](verify-coorbital-common-phase-global.js).
The interval implementation uses adjacent binary64 endpoints for each
arithmetic result and verifies the square- and cube-root endpoints
by outward square and cube comparisons. Exact rational constants
in the polynomial are dyadic, and sqrt(3) is enclosed by the same
root check. The search starts with an outward rectangular cover of
the remaining ordered simplex. A subdivision is rejected only if some
necessary component excludes zero for each sign pattern. Near the
regular shape a centred interval calculation avoids cancelling its
linear term numerically: evaluate that term using
`T+U+1=((B_1-B_2)T+(B_1-B_3)U)/B_1`
for `T=t_2/t_1,U=t_3/t_1`, and factor the differences of the
cubes of the B_i. Bound the shifted polynomial's omitted terms
of degrees at least five by their coefficient magnitudes.

The replay processes 150,681 boxes, with no unresolved box outside
two local boxes. The local checks also use outward intervals:
* Around `h_1=h_2=1/3`, only the all-plus stationary sign survives.
  Write `x=h_1-1/3,y=h_2-1/3`. The cleared polynomial P_++ has
  zero constant and linear part. Its quadratic part from the shape
  formulas is
  `-243(x^2-2xy-2y^2)+243 sqrt(3)i x(x+2y)`.
  Its modulus is `486(x^2+xy+y^2)>=243(x^2+y^2)`.
  The interval Hessian test bounds the error from this constant
  Hessian, entrywise in complex absolute value, by 100 throughout
  the local box. The quadratic remainder is therefore at most
  `100(x^2+y^2)` by integration along the line from the centre.
  Thus only the regular point is possible and gives equal B.
* Around `h_1=h_2=0.251494679`, only stationary signs `(1,-1,-1)`
  survive. A fixed numerical preconditioner, verified as an interval
  inequality, bounds the infinity norm of identity minus the
  preconditioned Jacobian by less than 1 throughout the local square.
  The mean-value integral then gives injectivity of the two real
  stationary equations on this square. Swapping h_1,h_2 preserves
  the stationary zero under the sign pattern (with a conjugation
  and common phase change if needed). Any root in the square must
  equal its swap, so B_1=B_2. This argument needs no existence claim.

Both residual cases are excluded by the
[equal-weight triplet pole theorem](coorbital-five-two-equal-triplet-addendum.md)
and its all-equal predecessor. This proves the common-phase exclusion.
The proof and interval replay are author checks, not independent review
or Lean formalization.
