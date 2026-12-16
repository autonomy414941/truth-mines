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

A possible obstruction would be a Cauchy sequence of finite graphs
with Lovász theta tending to two and fractional clique-cover numbers
bounded away from two. In the distinguishability convention every
nonbipartite graph contains a finite odd cycle with complementary theta
strictly above two. A bipartite graph maps to two colours.

## Ruled out
- **Argument.** Approximating a fixed finite graph by a one-letter
  domain mapping to arbitrarily high odd girth forces that domain
  to be bipartite. If the domains cover a fraction tending to one
  in every vertex, the fractional chromatic number tends to at most
  two. A Cauchy construction of this kind would need block maps.

## Next
Study whether a uniform construction of Cauchy high-girth profiles is
possible, or whether the spectral points force a quantitative form of
the bipartiteness test on every Cauchy sequence.

## Branch / PR
No submission.
