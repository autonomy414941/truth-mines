# Completeness in asymptotic spectrum distance

Status: open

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

Candidate counterexample uses infinite tails in the distinguishability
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
  two. A Cauchy construction of this kind would need block maps.

## Next
Verify the infinite-tail construction and the distance comparison in Lean.

## Branch / PR
No submission.
