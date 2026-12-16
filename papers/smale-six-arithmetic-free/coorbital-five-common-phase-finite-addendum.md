# Only finitely many common-phase exceptional weights

**Draft author candidate.** Among positive normalized weights of five
coorbital satellites, the common-phase 2+3 pole of a physical curve is
possible only at finitely many weight vectors. This removes the common
phase from the one-dimensional part of the remaining one-primary
boundary obstruction. It does not exclude the finite common-phase set
or the mixed-phase exceptional curves.

Use the [pole reduction](coorbital-five-site-intermediate-pole-obstruction.md)
and [second-coefficient result](coorbital-five-exceptional-curves-addendum.md).
Normalize the small triplet weights to (1,b,c), with b,c>0. In a common
phase choose the signed square roots t of the inverse reciprocal leading
positions to absorb the cross radical signs; scale them to `(1,T,U)`.
The first cross coefficient and the reciprocal leading moment give
```
1+b T+c U=0,
1+b/T^2+c/U^2=0.
```
If `T^3=U^3`, consistency requires their common cube to be 1.
Distinct positions then force all three cube-root phases and positive
weights b=c=1. Those equal triplets are excluded already. Otherwise
```
b=T^2 (U^3-1)/(T^3-U^3),
c=U^2 (1-T^3)/(T^3-U^3).
```

## Four plane curves and a uniqueness test

At `w_j=t_j^-2`, the sign-free stationary inputs X of the previous
notes have rational square roots
```
Y_ij = (t_i^2+t_j^2) t_i^3 t_j^3/(t_i^2-t_j^2)^2.
```
Stationarity requires one signed sum of the three Y terms to vanish.
Clear their common denominator and fix the first sign to be positive,
obtaining four degree-16 polynomials P_i(T,U), one for each sign
pair. All four are primitive and irreducible over Q by exact
factorization in the [verifier](verify-coorbital-common-phase-finite.py).

For fixed b,c the first equation eliminates U, and the second equation
is the quartic in a trial coordinate x:
```
f(x)=(x^2+b)(1+b x)^2+c^3 x^2=0.
```
A competing common-phase shape must also zero
`h(x)=product_i P_i(x,-(1+b x)/c)`.
After substituting the rational b,c above, f(x) has the factor x-T
identically. On each curve P_i(T,U)=0 test for another solution by
`G(T,U)=Res_x(f(x)/(x-T),h(x))`, with the indicated rational
coefficients cleared. The generic x-degrees of the two inputs are
3 and 64: the degree-16 term of each stationary numerator after the
linear substitution comes only from the 23 term. At each of four
explicit finite-field witnesses modulo 101 the denominators of b,c
and of the substitution are units, those x-degrees are preserved,
the corresponding P_i vanishes, and the two inputs have gcd 1.
Therefore G cannot vanish identically on any P_i. In detail, if
P_i divided its cleared numerator over Q, primitivity and Gauss's
lemma would give integer-polynomial divisibility after clearing the
specified rational-map denominators only. Specialization at the
witness would then force the resultant to be zero, a contradiction.
The exact verifier also confirms the finite-field degree and gcd checks.

Now let b,c be real positive. A nonreal T in a candidate shape gives
another root `conj(T)` of both f and h, because both have real
coefficients at fixed b,c. Hence G must vanish. If T is real then U
is real by the first equation, and the projectively real reciprocal
triplet is excluded by the [conjugation note](coorbital-five-conjugation-and-cubic-addendum.md).
Consequently the admissible shapes are contained in finite
intersections `P_i=G=0`. Irreducibility over Q plus the verified
nondivisibility suffices: any shared complex curve component of two
rational polynomials would yield its rational conjugate factors
as a common divisor. Rational-map denominator zeros were already
excluded by the moment equations and positivity.

Thus there are only finitely many normalized small triplets B in
the common phase. At each signed stationary shape, the real
second critical-value condition from the exceptional-curves note
leaves only finitely many positive pair ratios, and fixes at most
one positive pair scale for each. Taking the finite union of label
splits leaves only finitely many normalized five-weight candidates.
We do not claim the candidate points are physical exceptions.
The calculation and proof are author checks, not independent review
or Lean formalization.
