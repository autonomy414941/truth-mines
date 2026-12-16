# Triangular graph capacity and Kneser normalization

Status: open

## Target

Improve the asymptotic gap n/2 − Θ(T_n) for odd n, where T_n is the
line graph of K_n. This is the two-subset case of
[Luchnikov, Wittebol and Zuiddam, Section 10, Kneser problem (2)](https://arxiv.org/abs/2512.05357).
[Mathew, Östergård and Popa](https://doi.org/10.37236/3214) give finite
power constructions. Seek a uniform polynomial decay bound, or equality.

## Central gap

Equivalently, pack [n]^d by products of arbitrary two-element sets as
densely as possible. The volume bound gives Θ≤n/2. For odd n each
line loses a cell, so large d is necessary for small additive error.
The earlier exact third-power result is insufficient for this.

## Ruled out

- **Argument.** No fixed dimension can give vanishing additive error
  as n tends to infinity through odd values. A slice along a line
  leaves at least one of the n points uncovered.

## Next

Pair 2q ordinary letters as a coarse group of q labels with one bit
each, plus one exceptional letter. Reserve distinct group sums for
exceptional letters in different positions. Within each fixed bit
pattern, pair the leftover sums by translations of order two and
try to control products with several exceptional letters.

## Branch / PR

No submission for the capacity question.
