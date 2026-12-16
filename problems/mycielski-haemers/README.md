# The complementary fractional Haemers bound of a Mycielskian

Status: solved

## Target

Resolve [Csonka's conjecture, p. 6](https://arxiv.org/abs/2507.09811)
that for a graph G, field F and r≥2, the complementary fractional
Haemers bound t transforms under the generalized Mycielski
construction as t ↦ t + 1/(1+(t−1)+…+(t−1)^(r−1)).

## Central gap

Theorem 1 proves the upper bound. Theorem 2 and Corollary 3 give
equality when t equals the clique number. Even the standard r=2
lower bound needs a route around the lack of a clique.

## Ruled out

- **Argument.** Taking just the intersections of the first two
  layers charges every lost dimension to local neighborhood rank.
  A representation need not have full neighborhood rank at every
  vertex. An isolated vertex alongside a clique gives a simple
  example, so the clique proof does not transfer vertex by vertex.

## Construction

Both bounds pass Lean. Let the base graph representation have ratio q. Number layers from the top
and give layer i a block of size proportional to (q−1)^i. Fit another
copy of the base representation across each pair of consecutive
blocks with demand the first block's dimension. The bottom uses its own block
alone. Independently change basis on every pair. Tensor layer i with
the corresponding copy. Edge blocks vanish since nonconsecutive
supports are disjoint, consecutive layers are adjacent, and copies
handle equal layers. The apex in the top block is unused and can
be removed. The diagonal block at each vertex is generically
invertible, since for that vertex alone one can align every copy
to its own block. Take a common generic choice in an algebraic
closure, then restrict scalars from a finite extension. Let q tend
to the infimum. The matching construction uses direct sums of copies
which switch between idle, full, and the original representation at
a vertex. The demand balances across heights by the geometric ratio.

## Next

The formula is established for every nonempty finite graph, every
field, and every positive number of layers. The null graph can have
a vanishing denominator. The question in Csonka and Simonyi about
all spectral points is separate.

## Branch / PR

[Ready PR #634](https://github.com/tomato414941/truth-mines/pull/634),
branch `mycielski-haemers`. Lean theorem `MycielskiHaemers.csonka`.
All 16 modules passed the build, compiled verification and static checks.
