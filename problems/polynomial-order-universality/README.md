# Countable universality of polynomial pointwise order

Status: solved

## Target
[Luchnikov, Wittebol and Zuiddam, Section 10, polynomial problem (1)](https://arxiv.org/abs/2512.05357)
ask whether the pointwise order on polynomials with coefficients in
{0,1} ∪ Q≥2 over a spectral interval [s,t], 1<s<t, is universal for
countable preorders. The analogous result with unrestricted signed
rational coefficients on (0,1) was stated by
[Hubička and Nešetřil, Theorem 2.4](https://arxiv.org/abs/1002.1633).
The proposed polynomial route would avoid the graph maximum operation.

## Central gap
Closed in Lean. The answer is negative even with arbitrary
nonnegative real coefficients on all intervals 0≤s<t. An explicit
countable partial order fails to embed. Its elements are the finite
and cofinite subsets of two rows of atoms, together with the rows.

Singleton/co-singleton comparisons force a strict gap at a witness
for each atom. The two rows force infinitely many witnesses into
[0,u] for some u<t by a finite root argument. Finite subsets and
complements can force arbitrarily many sign alternations there and
a uniform gap at a fixed extra witness. Reflecting the roots in the
circle and applying the maximum modulus principle forces unbounded
modulus on the circle. Nonnegative coefficients bound that modulus
by the value of the top polynomial at t.

## Ruled out
- **Lean.** Countable universality of this polynomial order fails
  even without the coefficient gap or any degree bound. This rules
  out the proposed alternative polynomial route to graph universality.
  The graph theorem using maxima and the Kneser question are separate.

## Next
Review the submitted proof. Signed coefficients are outside the
obstruction, consistent with the earlier universality statement.

## Branch / PR
[polynomial-order-universality, Ready PR #588](https://github.com/tomato414941/truth-mines/pull/588).
All four modules passed compiled verification and the submission checks.
