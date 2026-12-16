# Weak Hedetniemi conjecture for Shannon OR-capacity

Status: open

## Target

Resolve [Zeiss, Conjecture 2](https://arxiv.org/abs/2610.41977).
Must the Shannon OR-capacity of the categorical product of two finite
graphs tend to infinity whenever both factor capacities tend to infinity?
Theorem 3 there gives an upper bound exp((log m)^(1/2+o(1))) for the
infimum at factor threshold m. The goal is boundedness or a lower
bound tending to infinity. This is separate from the product question
for a single fractional Haemers bound.

## Strategy

**Argument to explore.** Try a Ramsey-type edge covering of a large
complete graph by graphs of bounded fitting rank over all but a small
fraction of a common family of fields. Then averaging the log ranks after
taking the categorical product with a complete graph caps the exceptional
contributions. Investigate combining the recursive triangle Ramsey
construction (see [Steiner](https://arxiv.org/abs/2608.02522),
Section 3) with field-dependent representations.

## Progress and change of direction

**Argument.** Taking one prime for each exceptional field in Zeiss's
distance construction encounters a larger-sieve barrier. If the
univariate tests assigning a set of r distinct distances in [1,L]
to a single color each use at most d roots mod each of k primes
at least P, there are at least (r²/d−r)/2 colliding pairs per
prime. The product of pair differences is at most L^(r(r−1)/2).
Thus for r≥2d one needs d log L ≥ k log(P)/2. This obstructs
getting bounded cost from simply subdividing distance residues.

**Argument.** Large odd girth with a bounded chromatic number
does not by itself give a uniform bound independent of the number
of colors, even as the girth tends to infinity. Steiner's lift in
Section 3 applied to a coloring of a complete graph on m^n words
by a differing position preserves m-colorability of the individual
color graphs. It raises the odd girth and preserves the per-position
rate up to arbitrarily small losses by taking n large. Repeat for
any prescribed odd girth.

## Exact threshold candidate at six (argument to check in Lean)

[Zeiss, Section 6](https://arxiv.org/pdf/2610.41977#page=15)
separately asks whether failure is possible at smaller factor
capacity exactly 3, 4, 5 or 6. The first existing complete-factor
example has threshold seven. Aim for a strict counterexample at six.

Take U on the 32 odd-weight binary words of length six with
orthogonality adjacency. Set D to the complement joined to one extra
vertex. Then U has a binary rank-six fit and D has a real handle
of cost five by Zeiss's Appendix E. Their OR product has 38 pairwise
distinguishable words, the 32 diagonal words and six unit vectors
paired with the extra vertex. The problem is the equality at six
for the rank bound.

Lift long sequences of these 38 words by Steiner's palette idea.
Restrict to a class with each two distinct position sets for the same
letter differing in many coordinates on each side, at polynomial
cost. At the highest letter with distinct position sets, binary
hat guessing between the two sides picks one position of difference
where the lower letter is predicted. Use only this position, in one
of the two component graphs. Keep D unchanged.

In each lifted U-coordinate the highest letter gives an independent
set of top vertices. Remaining vertices lie in separate blocks
according to position sets, with no edges between blocks. Any fixed
top vertex sees only a single U-label in each block. Hence over the
binary field one can double demand at that vertex in dimension six:
change the fit independently in each block, fixing the top label,
and send each selected neighbor label to the same basis vector.
Average these fits with an inductive fit giving zero demand at
the top and expected demand strictly above one elsewhere. This
gives a strict bound below six for the lifted rank component.

In the product with the complete graph on six vertices, combine
the variable demands with the trivial rank fit on the D side, and
the real handle with the trivial handle on the U side. Two weighted
code bounds and Cauchy–Schwarz should give a strict upper bound
below six, while 38>36 pays for the rate loss in the lower bound.
This is a finite threshold result. The divergence question remains
open.
