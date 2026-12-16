# The complementary fractional Haemers bound of a Mycielskian

Status: open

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

## Next

The full lower bound passes Lean. Let the
base graph representation have ratio q. Number layers from the top
and give layer i a block of size proportional to (q−1)^i. Fit another
copy of the base representation across each pair of consecutive
blocks with demand the smaller block. The bottom uses its own block
alone. Independently change basis on every pair. Tensor layer i with
the corresponding copy. Edge blocks vanish since nonconsecutive
supports are disjoint, consecutive layers are adjacent, and copies
handle equal layers. The apex in the top block is unused and can
be removed. The diagonal block at each vertex is generically
invertible, since for that vertex alone one can align every copy
to its own block. Take a common generic choice in an algebraic
closure, then restrict scalars from a finite extension. Let q tend
to the infimum. I am also formalizing the matching known upper bound to check the full equality directly.

## Branch / PR

Local proof in development.
