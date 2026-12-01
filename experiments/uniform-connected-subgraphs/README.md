# A 3,701-vertex counterexample for uniform connected spanning subgraphs

Choose a connected spanning subgraph uniformly from all connected spanning subgraphs of a finite simple graph. In the graph below, two vertex-disjoint edges have strictly positive covariance.

[Heng Guo, Corollary 1.3(b)](https://hexagonmath.org/2611.01368v1) gives a 50,993-vertex example. The same eight-vertex core with different path lengths gives the graph below. The vertex count is an upper bound on the minimum possible order.

## Graph

Take vertices \(u_1,u_2,u_3,w_1,w_2,w_3,x,y\). Keep the two marked edges \(e=u_1u_2\) and \(f=xy\). Use the following paths for the remaining edges of Guo's core. Each path has new internal vertices disjoint from all other paths.

| Core edges | Number of paths | Edges per path |
| --- | ---: | ---: |
| \(u_iw_j\), all \(i,j\in\{1,2,3\}\) | 9 | 18 |
| \(xu_3\) | 1 | 73 |
| \(xu_1,xu_2\) | 2 | 1,159 |
| \(yw_1,yw_2,yw_3\) | 3 | 385 |

This gives 3,701 vertices and 3,710 edges. The numbers of connected spanning subgraphs in the four marked-edge sectors are

| Marked edges present | Count |
| --- | ---: |
| Neither | 6,356,143,433,252,732,035 |
| Only \(e\) | 79,579,629,743,671,193,251 |
| Only \(f\) | 1,260,518,047,740,465,275,685 |
| Both | 15,781,827,553,883,805,791,685 |

Write these counts as \(N_{00},N_{10},N_{01},N_{11}\) and their sum as \(N\). The covariance of the two edge indicators is
\[
\frac{N_{00}N_{11}-N_{10}N_{01}}{N^2}
=
\frac{733501619025160755535745464485}{4584031607099398662749149634296016373342724}
>0.
\]

## Exact count

The path replacement count is [Guo's Lemma 4.1(a)](https://hexagonmath.org/2611.01368v1). Along any unmarked path of length \(\ell\), a connected spanning subgraph can omit at most one edge. Two or more omissions would isolate internal vertices. A full path connects its two ends and has one choice. A broken path leaves both pieces attached to the core and has \(\ell\) choices. Thus a connected core edge subset contributes the product of the lengths of its absent paths. The first method enumerates the \(2^{15}\) background subsets for each mark sector and sums these products.

The second method counts by vertex subsets. For a set \(S\) of core vertices, let \(T(S)\) count configurations on paths with both ends in \(S\), with at most one omission per path. Each such path gives a factor \(1+\ell\). The marks are fixed by the chosen sector. Let \(C(S)\) count connected configurations. To compute \(C(S)\), subtract from \(T(S)\) the configurations for each proper component \(U\subset S\) containing the least vertex of \(S\). That component contributes \(C(U)\) and its complement contributes \(T(S\setminus U)\). Every unmarked path across the cut must be broken, giving another factor equal to its length. A present marked edge across the cut makes the contribution zero. Each disconnected configuration is subtracted exactly once.

Verify that both methods give the displayed counts and positive covariance with Python 3.10 or later.

```sh
python3 experiments/uniform-connected-subgraphs/verify.py
```

## Uniform forest measure on the same graph

For a uniform forest on this graph, the marked pair has strictly negative covariance. Under projection to the core, a full path of length \(\ell\) has one realization and a path that is not full has \(2^\ell-1\). The full paths and marked edges must form a forest on the core. The projection thus gives the [weighted forest law with activity \(1/(2^\ell-1)\)](../uniform-forest-correlation/SMALL-WEIGHTS.md) on each unmarked core edge, with unit activity on each mark. The sum of the 15 unmarked activities is at most \(15/(2^{18}-1)<1/40\). The simple cycle \(u_1,u_2,x,y,w_1,u_1\) contains both marks, so the [total-activity theorem](../uniform-forest-correlation/TOTAL-ACTIVITY.md) gives strict negativity. [Guo's forest calculation in Section 5](https://hexagonmath.org/2611.01368v1) also gives strict negativity for every positive choice of the four activities.

The [prior-work record](prior-work.md) gives the queries and date. The Hexagon preprint was checked directly.

The [cycle-square certificate](FOREST-SQUARES.md) proves strict negativity for this pair with independent positive weights on all core edges, so the background path lengths can be arbitrary. It also records an obstruction to the prescribed cycle-square formula for a different pair on a cube subgraph.
