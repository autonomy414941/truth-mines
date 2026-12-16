# Reconstruction of simplicial spheres from their facet-ridge graphs

Status: open

## Target

Resolve the Blind–Mani question and Kalai conjecture that a simplicial sphere is determined by its facet-ridge graph. See [Yang, Problem 1.1 and Theorem 1.2](https://arxiv.org/pdf/2401.04220#page=1) and [Ceballos–Doolittle, Section 7](https://arxiv.org/pdf/2206.15461#page=21) for related reconstruction questions.

## Central gap

The graph gives the facets and ridges. Each codimension-two face gives an induced cycle of facets. Recovery of those cycles suffices since a turn determines the vertex correspondence across the shared ridge. Shelling orientations give one sink on each such cycle and bound all competitors, but two arbitrary sphere triangulations need not come with shellings. [Vaseghi](https://doi.org/10.5281/zenodo.24621915) uses cycle packing for shellable codimension-two costars. [Ceballos–Doolittle, Lemma 4](https://arxiv.org/pdf/2206.15461#page=7) detect a wrong cycle through homology of the complementary facet union. The difficult case is a non-shellable competitor even when one reconstruction is polytopal.

## Ruled out

* Argument. The shellable case alone cannot suffice by reduction to shellability of all spheres. [Nonpartitionable spheres](https://github.com/tomato414941/truth-mines/pull/559) in particular cannot be shellable.
* Argument. Recognizing vertex stars in dimension three via planarity, connectivity, regularity and nonseparation alone fails by [Doolittle's counterexample](https://arxiv.org/abs/1809.00662).
* Argument. When the competing reconstruction is balanced and flag, a genuine cycle of length four or six cannot change. An outside facet touches at most one member of a genuine cycle, since it must miss exactly one fixed vertex and its two remaining vertices uniquely specify the member. Write a balanced facet as a tuple ordered by color. A graph step changes one coordinate, consecutive steps have different colors, and any used color occurs at least twice on a cycle. Two colors force a genuine cycle by connectivity of the link. Three colors on a hexagon must occur in the order abcabc since aba would create a chord. This is a hexagon on a binary cube. Its projections onto every pair are full, so flagness fills the two remaining tuples. These outside neighbors each touch three members, impossible. Long cycles remain possible.

## Next

For a constructible sphere, try the binary tree of gluings as a substitute for one shelling order. Every genuine cycle meets the leaves of a descendant cluster in a circular interval by connectedness of links in that cluster. Thus it crosses every tree cut zero or two times. The total crossing count of all cycles at each cut is fixed by the graph. The unsolved step is to force an equally good competitor to respect these intervals, or to deduce a bound on cycle count from the cuts.

## Branch / PR

No submission. Pausing to work on tensor geometry.
