# TuranSlice

[Proof and gate counts](../../../papers/turan-slice/README.md) | [Statements](Statement.lean) | [Exported theorems](Solution.lean) | [Checks](../../../papers/turan-slice/check.py)

The application is a linear-size Boolean upper bound on the canonical clique layer up to $4a+a^{4/5}$ edges below the Turán number, where $a$ is the integral part of the ratio of vertices to parts. A monotone simulation excludes the single-layer lower-bound route at those weights. The formal package proves the finite graph results supporting the application.

## What is checked

* **stability** constructs a partition of every negative graph on the specified layer. The proof includes the maximum-degree argument, minimization by single-vertex moves, a two-coordinate counting injection and a transversal theorem. It simultaneously controls the internal and missing cross edges, every part size and the internal degree of each vertex.
* **criterion** characterizes clique-freeness exactly by a test using only the graph, a list of integer thresholds, and any family of frequency estimates with the stated accuracy. It proves existence of a usable scale, recovery of the ordinary partition at every usable scale on negatives, the remaining deficit inequality, extension from small selections, and rejection of every purported negative certificate on a positive input. Taking exact frequencies always satisfies the accuracy hypothesis. No hidden partition is an input to the test.
* **selection** reduces a choice of $p+1$ compatible vertices to tests for $p$ vertices. It charges the number of heavy branches to missing edges. The distinguished group must be independent and nonempty.

## Conventions and boundary

The graph has fixed vertex labels. Missing pairs include the diagonal and ordered pairs count both orientations. In particular, the layer identity with $a=\lfloor m/r\rfloor$ is precisely $e(G)=T_r(m)-t$. The number of groups is $r$. The controlling constants in the proof guide are the parameters of the scales predicate, with the lower scale denoted by $B_0$ in the guide. The maximum number of poor vertices to test is $c$.

These are closed combinatorial theorems. The article separately justifies circuit cost, the choice of constants, bounded part sizes, asymptotic bounds and the embedded counterexamples. Those steps are outside this kernel check.
