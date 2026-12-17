# Factored small-root chart in the reciprocal quotient

The wider intermediate sweep in e=1/d has a poorly conditioned
small-root sheet. A direct interval test stopped near
`e=.01254843827+.00931006763 i`: the normalized smallest
triplet weight can be very small and the phase test subtracts two
nearly equal order-one numbers. This is not evidence of a candidate.
The following exact factorization removes those subtractions,
and a replay excludes every projection and reconstruction sheet on
the rectangle `[.01244,.01265]+i[.00920,.00942]`. A full outer sweep
is not claimed by this regression.

## Scaled projection and reconstruction

Let `l=e k`, `a=k/e`. For `e!=0` the projection branches
satisfy the scaled cubics `e^5 F(1/e,l/e)=0` and
`e^3 F(1/e,e a)=0`. Obtain one a-root tube and two l-root tubes.
The image `l=e^2 a` is disjoint from the other tubes; three
distinct l roots exhaust the projection cubic. The reconstruction
for a is `t^3-t^2+a t-e a^2=0`; for l it is
`tau^3-e tau^2+l tau-l^2=0`, with `tau=e t`. The verifier
uses affine Rouche tubes, so neither a numerical proposal nor
its Newton residual is a root existence or enumeration claim.

## Cancellation-free necessary tests

On the small-root sheet normalize the triplet to `(u,1,v)`,
choosing the order of the two other roots so v is near i.
Let `h(x)=(1+x)/(1-x)^2`. From all-plus stationarity one
gets the **exact** factor
`delta=v-i=-u^3 [h(u^2)+v h(u^2/v^2)] (1-v^2)^2/[(v+i)v^3]`.
Consequently `W=v^(-2)+1=delta(v+i)/v^2` can be evaluated
without subtracting the leading-order cancellation. The following
weights carry the common positive factor |u|^4 compared with the
usual cyclic reciprocal normal:
`A=-|u|^4 Im(W)`, `b=Im(conj(u)^2)`,
`Delta=Im(W u^2)`; the three weights are `(A,b+Delta,b)`.
All formulas assume nonzero coordinates and distinct squares, as
required for the stationary shape under test.

Use `m=2 Im(delta)+|delta|^2`, so `m=|v|^2-1).
The difference of the two large phase squares becomes
`L=m b^2-2 b Delta-Delta^2`. For minority 2 and 3 the four
phase residuals are then respectively
`L+A^2|u|^2 +/-2 A b Re(u conj(v))` and
`-L+A^2|u|^2 +/-2 A(b+Delta) Re(u)`.
The remaining minority tests are direct, with no near-equal
large squares to subtract.

Finally, for `f(v)=v/(v^2-1)`, its pair-energy real part can
use `f(v)+i/2=i delta^2/(2(v^2-1))`. The cross difference
`1/(1-u^2)-v/(v^2-u^2)` has numerator
`(v-1)(v+u^2)` over its common denominator. Substitute these in
the same sign-alternating real energy as before; this removes the
order-zero imaginary value before taking a real interval.
The two other sheets still use the ordinary correlated tests.

Replay `node verify-coorbital-mixed-factored-outer-regression.js`.
The verification is an author check, not independent review.
The contribution here is a stable filter and a full-box
regression, not a new universal cutoff or six-body finiteness.
