# Growth of uniform cancellative pairs

Two families F,G of subsets of an n-set are cancellative when a ∖ b
determines a for each fixed b, and b ∖ a determines b for each fixed a.
Write cₖ(n) for the largest product |F||G| when all sets in both
families have size k. The families may be different.

For n positive, 2k ≤ n and p = k/n, the theorem
[`TruthMines.Results.CancellativeDensity.finite_bounds`](Solution.lean) gives

    2n(h₂(p)−p) − 2 log₂(4(n+1)) ≤ log₂ cₖ(n) ≤ 2n(h₂(p)−p).

[`uniform_rate`](Solution.lean) proves convergence of ln cₖ(n)/n
to 2(h(p)−p ln 2) along every sequence with k/n tending to p
and eventually 2k ≤ n. Lean uses natural logarithms and entropy
in nats.

## Context

[Janzer (2018), “Uniform constructions” and Figure 1](https://arxiv.org/abs/1708.02833)
compares upper and lower bounds for this function. The lower rate comes from
[Tolhuizen (2000)](https://doi.org/10.1109/18.841182), who used the same
family on both sides. For F = G, the upper rate follows from Frankl–Füredi,
as explained by Janzer. In the range n ≤ 2k the exact maximum
2^(2(n−k)) was already known for arbitrary pairs (Janzer, Lemma 3 and
the discussion of Figure 1). The previously open range is n > 2k.

[Fang and Huang (2026)](https://arxiv.org/abs/2609.01483) proved the sharp
unrestricted product bound (9/4)ⁿ. See also
[Chang (2026)](https://arxiv.org/abs/2609.09105). This gives the desired
upper rate at p=1/3, the unique maximum of h₂(p)−p. The new result
establishes optimality of the symmetric construction for arbitrary
pairs throughout the density range. It also gives an elementary
weighted proof of the unrestricted bound. The complete tradeoff
between the two individual rates remains open.

## A partition inequality

Give coordinate i three nonnegative weights wᵢ,xᵢ,yᵢ with
wᵢ+xᵢ+yᵢ=2 and wᵢ≤1. A member a of F gets weight rₐ, a product
with factor wᵢ for i in a and xᵢ otherwise. A member b of G gets
weight sᵦ in the same way, using yᵢ for absence.
[`partition`](Weights.lean) proves

    (∑ₐ rₐ)(∑ᵦ sᵦ) ≤ 1.

Taking w=2z/(2+z), x=y=2/(2+z) for 0 ≤ z ≤ 2 gives the
generating polynomial inequality

    (∑ₐ z^|a|)(∑ᵦ z^|b|) ≤ (1+z/2)^(2n).

In particular z=1 recovers the unrestricted bound. For uniform
families use w=2p and x=y=1−p, including p=0.

### All membership weights equal one

Fix b. Give the projected words a ∖ b product probabilities mₐᵦ
on the complement of b, using absence probability xᵢ and presence
probability yᵢ. The words are distinct, so the column sum is at most
one. The reverse projection b ∖ a, using absence probability yᵢ
and presence probability xᵢ, gives nₐᵦ with row sums at most one.
On every coordinate, multiplication gives exactly mₐᵦ nₐᵦ = rₐ sᵦ.
This is checked in [Projection.lean](Projection.lean).

Writing P = ∑ rₐ, sum the arithmetic-geometric mean inequalities

    2P rₐ sᵦ ≤ P² mₐᵦ sᵦ + nₐᵦ rₐ.

The right side sums to at most P² ∑ sᵦ + P, proving the claim
even when some of the weights vanish ([Matrix.lean](Matrix.lean)).

### Moving one coordinate to the boundary

Induct on the coordinates still allowed to have wᵢ < 1.
With the other weights fixed the expression in one coordinate is

    (wA+xB)(wC+yD).

At w=0 we have BD ≤ 1 by deleting the coordinate and keeping the
two subfamilies that omit it. At w=1 induction gives
(A+tB)(C+(1−t)D) ≤ 1 for every t in [0,1].

[Trapezoid.lean](Trapezoid.lean) proves that the two boundary
estimates suffice. When AD ≥ BC+BD, compare to A(C+D) by a weighted
arithmetic-geometric mean. Interchange the sides for BC ≥ AD+BD.
Otherwise BD is positive, and for P=wA+xB and Q=wC+yD we have

    DP+BQ = 2BD+w(AD+BC−BD).

If AD+BC ≤ BD, this gives PQ ≤ BD. In the remaining case compare
to the upper edge at t = (BC+BD−AD)/(2BD), where DP=BQ and their
sum attains the upper bound AD+BC+BD. This argument accommodates
different weights in every coordinate.

## Matching lower bound

[Labels.lean](Labels.lean) and [Construction.lean](Construction.lean)
give a self-contained version of Tolhuizen's construction with an
extra parity bit. Label each coordinate by a vector of k+1 bits.
On a fixed k-set each nonempty subset has zero vector sum for at most
a fraction 2^(−k−1) of assignments, by varying one label. Some
assignment therefore has at least half the k-sets independent.
Choose a largest common vector-sum class among these sets.
It has at least binom(n,k)/(4·2^k) members. Two members agreeing
outside a third have symmetric difference inside it with vector
sum zero. Independence makes them identical.

The binomial expansion at p=k/n has a largest term at k, so this
construction loses at most a factor 4(n+1) per family compared
with the entropy bound. [Maximum.lean](Maximum.lean) takes the
maximum over the two independently chosen families and combines
the estimates. [Growth.lean](Growth.lean) passes to logarithms
and the limit.
