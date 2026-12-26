# Digit complexity in two independent bases

The Results entry points in `TruthMines.Results.IndependentBases` are [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean).

For a real number $x$ and an integer $a>1$, let $P_a(n)$ count distinct
length-$n$ blocks anywhere in the fractional digits of $x$ in base $a$.
Overlaps are allowed. The digit in position $i+1$ is
$\lfloor a^{i+1}x\rfloor-a\lfloor a^i x\rfloor$ for $i\ge 0$.
Let $a,b>1$ be integers with no common positive power. They can share
prime factors.

* For **every irrational** $x$, [unbounded](Main.lean) proves
  $\limsup_{n\to\infty}(P_a(n)+P_b(n))/n=+\infty$.
  For every natural $C$ there are arbitrarily large $n$ at which
  $P_a(n)+P_b(n)>Cn$. In particular the two complexities cannot both
  be $O(n)$.
* For **irrational non-Liouville** $x$, [finite_exponent](FiniteExponent.lean)
  proves $(P_a(n)+P_b(n))/n\to+\infty$.
  Here the inequality holds at every sufficiently large length.

These address the linear-complexity case of
[Bugeaud and Kim, Problem 1.2](https://irma.math.unistra.fr/~bugeaud/travaux/BugeaudKimFourier.pdf#page=3).
Their Theorem 1.3 gives $P_a(n)+P_b(n)-2n\to+\infty$ for all irrationals.
[Adamczewski and Faverjon, Theorem 2.2](https://adamczewski.perso.math.cnrs.fr/MahlerFiniteAutomata_Final.pdf#page=8)
exclude simultaneous automaticity. The
results here impose no automaton, substitution or recurrence hypothesis.
They leave open simultaneous zero entropy and the full limit in the
Liouville case.

## Why the two digit expansions give a common approximant

[Ordinary](Ordinary.lean) starts with just one common subsequence of
lengths at which both complexities are linearly bounded. The proof
samples scales $n$ along a free ultrafilter. Each expansion gives a finite
list of rational blocks of logarithmic height $O(n)$. To any requested
precision $e^{-Wn}$ one can approximate $x$ by sums of those blocks times
negative powers of the base. The list is fixed independently of $W$.

At a place $v$ write $r_v(u)$ for the limit of $\log|u_n|_v/n$, using
only sequences of logarithmic height $O(n)$ with nonzero germ.
For powers of $a$ and $b$ the pairs of rates at infinity and at one
prime dividing $a$ lie on [distinct lines](Slopes.lean).
The [Subspace Theorem estimate](Spectrum.lean) for independent S-unit
germs detects the leading rates of a finite sum. It implies that
exponentially close sums with a visible leading term must have a
[rate pair in common](Leading.lean).

The two lists of rational blocks can themselves have relations.
[Reduction](Reduction.lean) clears the relations with a fixed multiplier.
The resulting free list allows comparison of coefficients to arbitrary
precision. The shifts in each list now satisfy a half-plane inequality
whose constant is independent of the requested precision. The intersection
of the two half-planes has the rate at infinity bounded below. Discarding
the terms below that bound leaves coefficients that eventually agree
exactly. [Intersection](Intersection.lean) and
[Approximation](Approximation.lean) give **one** rational sequence $y_n$
of logarithmic height $O(n)$ such that $|x-y_n|\le e^{-Wn}$ eventually
for every $W$. If $x$ is irrational this forces it to be Liouville.

## Excluding two global linear bounds

1. [Rescale](Rescale.lean) now samples at $n=\lfloor\log Q\rfloor$,
   where $Q$ is the reduced denominator of the approximant $y$. This
   change of scale uses the global bounds. Repeated blocks of length
   proportional to $n$ occur within $O(n)$ positions. The rational
   values $a^i y-\lfloor a^i x\rfloor$ at the two starts differ by
   less than $1/Q$, so they coincide. Taking the first such return for
   this lag $t$ gives $Q\mid a^i(a^t-1)$. There is a second return
   $Q\mid b^j(b^u-1)$.
2. [Periods](Periods.lean) shows that the finite-place rates of $Q$
   are exactly those of $a^i$. For a fixed prime the contribution from
   $a^t-1$ is sublinear. For the other direction, an excess of order
   $n$ in the valuation of $a^i$ at $p\mid a$ would give equal
   $p$-adic sums for the two [reversed limit words](Reversed.lean)
   before the return. These words inherit the global block bounds.
   [PrimeTransfer](PrimeTransfer.lean) transfers equality between any
   two primes dividing $a$, using the **positive** ratio of their
   logarithms on $a$. Thus the preceding digits agree modulo $a$,
   contradicting the choice of the first return. The product formula
   gives equality of the rates of $a^i$ and $b^j$ also at infinity.
   Distinct directions force both preperiods to be $o(n)$.
3. Both $a^t$ and $b^u$ now have positive growth rates at infinity.
   [CommonDivisor](CommonDivisor.lean) proves the required form of the
   S-unit common-divisor estimate from the projective Subspace Theorem.
   Compare [Corvaja and Zannier, Corollary 1](https://arxiv.org/pdf/math/0311030#page=2).
   For a square of monomials of bidegrees at most $D$, subtract the
   upper corner from the others. Distinct rate pairs give independence.
   Each of the $(D+1)^2-1$ coordinates saves the common divisor outside
   the marked places. A change of basis at infinity costs at most the
   logarithm of the upper corner, of order $Dn$. Letting $D$ grow forces
   $\log Q=o(n)$, contradicting the choice of scale.

The rescaled triangle inequality in
[PowerLimit](../../Core/NumberTheory/Arith/Place/PowerLimit.lean) is extracted
from the Apache-2.0 Vojta arithmetic limit construction. See the
[Core notice](../../Core/NOTICE) for provenance.
