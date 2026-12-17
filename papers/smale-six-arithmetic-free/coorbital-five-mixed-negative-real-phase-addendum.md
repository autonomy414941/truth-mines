# Negative real projection: exclusion before the energy test

At a negative real projected coordinate d, any **real** projection
root k on a distinct nonzero reconstruction sheet is incompatible
with positive reciprocal weights and the first mixed phase amplitude.
This statement does not assume energy reality or apply to nonreal k.

The reconstruction cubic is real. Three real roots cannot have a
positive zero reciprocal moment. Otherwise scale its real root to one
and write the other pair as `x +/- i z`, with `z>0` and
`m=x^2+z^2`. The invariant is
`d=(m+2x)^2/((1+2x)m)`, so `x<-1/2`.
The imaginary moment equation gives equal conjugate-pair weights;
normalize them to one. The real-root weight is
`B=2(m-2x^2)/m^2>0`. Testing every minority and sign, the first
phase amplitude implies either `B=2|x|` or `B=2z`.
Indeed the sum or difference of the conjugate pair has modulus
`2|x|` or `2z`, and for a conjugate minority the equality
between its modulus and the other pair's signed sum gives
`B^2 +/- 2Bx=0`.

If `B=2z`, put `t=z^2/x^2>1`. Then
`|x|^3=(t-1)/(sqrt(t)(1+t)^2)<1/8`, since
`(1+t)^2-8(t-1)=(t-3)^2`. This contradicts `x<-1/2`.
If `B=2|x|=-2x`, its polynomial relation is
`m-2x^2+x m^2=0`. In the all-plus cleared stationary
polynomial put `T=x+i z,U=x-i z,z^2=m-x^2` and divide by two.
The exact resultant in m is
`32 x^7 (x-1)^3 (2x+1)^2 H(x)`,
with the degree-14 H recorded in the verifier. Every coefficient
of `H(-x)` is nonnegative and its constant is one, hence no
factor vanishes for `x<-1/2`.

In particular the discriminant polynomial of the quotient has
no zero and is negative on the real interval [-.432,-.420].
The projection cubic discriminant is therefore positive there,
away from the known degree drop. This validates the all-real-k
trace condition on the reciprocal sector. Together with the
previous compactness margin for normalized weights, and the
separate degree-drop exclusion, it implies there is a uniform
open candidate-free neighbourhood of that compact real interval.
The collar width is not supplied by this argument. Candidate
sequences approaching the trace would otherwise have a convergent,
noncolliding limiting shape of positive normalized weights, at a
real k, contradicting the first-phase exclusion just proved.

Replay `python3 verify-coorbital-mixed-negative-real-phase.py`.
This is an author calculation, not independent review or a
certificate that the unspecified collar reaches height .0001.
