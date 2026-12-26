# A lower rate above one quarter for Boolean recovering sets

[Bidkhori and Huang, Definition 2.2 and Theorem 3.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v18i1p75/pdf/#page=3)
study families of subsets in which either the union **alone** or the
intersection **alone** determines an unordered pair of distinct members.
We use the exact [recovering-set predicate](../RecoveringSets/Statement.lean),
including the paper's four-distinct-member quantifier. In the sizes
considered here this implies unique recovery of pairs.

[Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) proves `TruthMines.Results.RecoveringLower.recovering_lower`.
For every n ≥ 20,200,000,000 there is a recovering family C on n
coordinates satisfying

    |C|^20000 ≥ 2^(5043 n).

Thus the binary rate is at least 0.25215. The
[upper rate of 0.4037](../RecoveringSets/README.md) leaves a gap.

## Comparison

A benchmark of 1/4 follows from the binary Sidon construction.
Over the field of size 2^d, write (x,x³) in binary coordinates and
append the complements of all 2d bits. Either output reveals every
coordinatewise integer sum. Reduction modulo two recovers x+y
and x³+y³. For distinct x,y these determine xy by division by x+y,
hence determine the pair as the roots of a quadratic. This gives
2^d members on 4d positions.

There is also a probabilistic reason for the same threshold.
Take independent balanced binary words of length n. In a collision
X ∪ Y = X ∪ Z the words Y and Z agree on every zero position of X.
The probability is 2^(−n/2) up to polynomial factors. Deleting a
member per triple out of M³ candidates costs order M already at
rate 1/4 on the exponential scale. The same issue arises for
intersections. Higher rates for [union-free codes](https://arxiv.org/abs/2108.13359)
concern a decoder given the union. The present family must also
support a decoder given just the intersection.

## Breaking the triple threshold

Use k prefix bits with their k complements, and t tail bits with
exactly t/2 ones. Set k = 31040m, t = 137920m. Select each candidate
independently with probability p = 2^(−118529m). Many selected words
can have the same prefix. First forbid pairs with the same prefix
and tails at distance at most δt, with δ = 0.2829. This has a
specific effect on the count of triples. If X ∪ Y = X ∪ Z,
the paired part forces Y and Z to share a prefix. A surviving
collision therefore needs more than δt differences in the t/2
tail positions covered by X. This exceeds the usual t/4.

[Patterns.lean](Patterns.lean) defines the forbidden sets.
[Columns.lean](Columns.lean) bounds their expected counts by
assigning weights to ordered witnesses. For each kind of witness,
multiply the weights independently over columns, sum over all
words, and divide by a lower bound for the weight on the event.
Write D for the distance of the two relevant tails, and use
z = 0.3945, w = 1.303, v = 1/(1+w), u = 0.71667.

| Witness | Valid prefix columns | Tail weight on event | Sum per tail column |
| --- | ---: | --- | --- |
| Close pair | 2 | z^D | 2(1+z) |
| Union triple | 4 | v^(t/2) w^D | 4 |
| Equal unions of disjoint pairs | 6 | u^(2t) | 1+(2u+u²)² |

For triples the common tail bit zero contributes 2 and the common
bit one contributes 2v(1+w). For disjoint pairs both paired prefix
bits together reveal the number of ones in each pair. The six
possibilities come from 1²+2²+1². On a tail column both pairs
are empty or both are nonempty. Complementing the tests gives
the two analogous rows for intersection. These calculations are
in [Weights.lean](Weights.lean) and [Costs.lean](Costs.lean).

Multiply the resulting count by p raised to the number of distinct
words. Each of the five charges is at most 2^(50430m), as checked
using [integer bounds for logarithms](Margins.lean) in
[Budget.lean](Budget.lean). The initial expected size is at least
2^(50431m)/(t+1) by the middle binomial coefficient bound.
[Alteration.lean](Alteration.lean) proves the sampling and deletion
inequality for arbitrary finite families of nonempty edges.
[Selection.lean](Selection.lean) leaves at least 2^(50430(m+1))
words for m ≥ 101000. Finally [Separation.lean](Separation.lean)
and [Encoding.lean](Encoding.lean) verify recovery from either
output, including pairs sharing a member. Taking m = ⌊n/200000⌋
and padding by zeros handles all lengths above the stated threshold.
