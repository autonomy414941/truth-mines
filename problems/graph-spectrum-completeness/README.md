# Completeness in asymptotic spectrum distance

Status: solved

## Target
Resolve [de Boer, Buys and Zuiddam, Problem 7.2](https://arxiv.org/abs/2404.16763).
Does every Cauchy sequence in the infinite graph class converge to a
graph with finite clique cover and at most continuum many vertices?

## Central gap
[Vrana, §5.4](https://arxiv.org/abs/2609.31021) constructs abstract
limits. The negative solution of Problem 7.3 in
[Oli Research](https://github.com/skishore23/Oli-Research/blob/HEAD/conjectures/graph-spectrum-accumulation/DENSITY.md)
separates some infinite graphs from finite ones, leaving completeness open.
The greatest-extension construction in
[PR 574](https://github.com/tomato414941/truth-mines/pull/574) and
the least extension by finite induced subgraphs force both envelopes to
agree on any limit of finite graphs.

The Lean counterexample uses infinite tails in the distinguishability
convention. Take a disjoint union of finite components K3 times a shift
graph on increasing d-tuples, with categorical product. Choose d growing
fast, and the alphabet large enough to force chromatic number going to
infinity for the shift factors. Every tail has global palette cost three
by the profile argument. A random ordering of each alphabet gives a
partial two-colouring by the parity of the minimum's position, dropping
at most the two endpoints. This gives local fractional cost tending to
two. Successive tails differ by one finite component, allowing a finite
cover by maps to the next tail of cost 1+O(1/d). Summability gives Cauchy.
At a limit the finite-subgraph cost would be at most two, implying
bipartiteness and contradicting the global cost.

## Ruled out
- **Argument.** Approximating a fixed finite graph by a one-letter
  domain mapping to arbitrarily high odd girth forces that domain
  to be bipartite. If the domains cover a fraction tending to one
  in every vertex, the fractional chromatic number tends to at most
  two. The infinite tails evade this obstruction because only finitely many
  pieces change between any two tails, and there is no fixed finite
  source graph.

## Verified bounds

The countable graphs X_n have clique cover number three. In Lean,
d(X_m,X_n) ≤ 3/(N+1) for m,n ≥ N, simultaneously over the whole
infinite graph spectrum. The global palette value is 3 on each X_n,
whereas the finite-subgraph supremum is between 2 and 2+3/(n+1).
Every candidate graph is eventually at positive distance from X_n,
including arbitrary graphs of at most continuum size with finite
clique cover. The theorem is spectrum_incomplete.

## Next

Problem 7.2 is answered negatively. The separate question of whether
every Cauchy sequence of finite graphs has a limit in the infinite class
survives. Problem 7.1 on left continuity for fraction graphs is separate too.

## Branch / PR

[Ready PR 580](https://github.com/tomato414941/truth-mines/pull/580),
branch graph-spectrum-completeness. Eight modules passed the build,
compiled axiom audit and static checks.
