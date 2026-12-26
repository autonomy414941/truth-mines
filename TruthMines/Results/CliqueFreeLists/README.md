# List coloring small clique-free degenerate graphs

This answers [Problem 6.3 of Bradač, Fox, Steiner, Sudakov and Zhang](https://arxiv.org/pdf/2601.15245#page=22) affirmatively. For each fixed $r\ge 3$ there is $c_r>0$ such that every finite $d$-degenerate $K_r$-free graph of chromatic number $d+1$ has more than $\exp(c_r d)$ vertices for all sufficiently large $d$.

The stronger theorem `list_coloring` in [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) (proved in [Main.lean](Main.lean)) says that for each fixed $r\ge3$ and $\varepsilon>0$ we can choose $c>0$ and $d_0$ so that whenever $d\ge d_0$, every such graph on at most $\exp(cd)$ vertices admits a proper coloring from arbitrary finite vertex lists of size at least $\varepsilon d$. The constant and threshold depend on both parameters. Taking $\varepsilon=1$ and identical lists of $d$ colors gives `exponential_order`. The formal hypothesis for this last result is $\chi(G)>d$.

## The gap between fractional and ordinary coloring

The [source paper, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2601.15245#page=2), proves estimates for triangle-free graphs and graphs with sparse earlier neighborhoods. For fixed $r\ge4$, forbidding $K_r$ allows a positive edge density in the earlier neighborhood of the last vertex in every ordering, as in a balanced complete tripartite graph.

[Sublinear fractional coloring](https://github.com/tomato414941/truth-mines/pull/546) supplies independent sets with good inclusion probabilities, but generic set cover rounding can lose a factor of order $\log |V|$. Even good marginals can leave an entire neighborhood uncovered with substantial probability if the vertices are highly correlated. We first obtain control of **every pair**, including nonadjacent pairs, then round only until the remaining graph can be handled greedily.

## A distribution at a fixed smaller degree

Put $b=1+32/\varepsilon^2$. Fix $m\ge1$ large enough that on every $2m$-degenerate $K_r$-free graph we have a distribution on independent sets with vertex inclusion probabilities at least $8b/m$. Take $d\ge\max(m,b)$ and order the vertices with at most $d$ earlier neighbors each.

Thin the vertex set with probability $m/d$ and delete each retained vertex with more than $2m$ retained earlier neighbors. Conditional on retaining a vertex, the expected earlier count is at most $m$, so the deletion costs at most half the marginal. Sample an independent set $I$ in the remaining graph using the guarantee at $2m$. Then
\[
  4b/d\le\Pr(x\in I)\le m/d,\qquad
  \Pr(x,y\in I)\le (m/d)^2\quad(x\ne y).
\]
For weights $0\le w_x\le1$ on a set $A$ of at most $d$ vertices put $X=\sum_{x\in A\cap I}w_x$ and $W=\sum_{x\in A}w_x$. The bounds give
\[
  \mathbb{E}X\ge(4b/d)W,\qquad
  \mathbb{E}X^2\le((m+m^2)/d)W.
\]
At $s=1/(1+m+m^2)$ we obtain
\[
  \frac{1+\mathbb{E}e^{-sX}}2\le e^{-s(b/d)W}
\]
by $e^{-z}\le 1-z+z^2$ for $z\ge0$. This includes the option to set the color aside with probability $1/2$.

## Rounding and the greedy finish

Write $H_x$ for the list at $x$, $B_y$ for the earlier neighbors of $y$, $R$ for unprocessed colors, $D$ for reserved colors and $U$ for uncolored vertices. At threshold $t=\varepsilon d/8$, track the sum over all $y$ of
\[
 \exp\left(s\left(\sum_{x\in B_y\cap U}(1-b/d)^{|H_x\cap R|}-t\right)\right)
 + e^t (3/4)^{|H_y\cap R|}(1/2)^{|H_y\cap D|}.
\]
Remove one color $i$ from $R$. Either reserve it or give it to the uncolored vertices in $I$ with $i$ in their list. For the first term use the exponential estimate above on the eligible predecessors with their weights **after** removing $i$ from $R$. The expected value does not increase. The second term stays constant in expectation. Hence some choice preserves a sum strictly below one whenever we start below one.

Initially $(1-b/d)^{|H_x|}\le1/(1+\varepsilon b)\le\varepsilon/16$, so both terms are at most $\exp(-s\varepsilon d/16)$. Take $c=s\varepsilon/64$ and $cd\ge1$. With at most $\exp(cd)$ vertices the sum starts below one. When $R$ is empty, the first term gives $|B_y\cap U|<t$ and the second gives $|H_y\cap D|>t$ at every vertex. Greedy coloring on $U$ with reserve colors completes the proof.

## Lean proof map

* `Spread` and `Distribution` build the independent set distribution.
* `Moments` and `Exponential` give the two moment bounds and the single-color estimate.
* `Exposure` and `Reserve` control the two terms and extract their final consequences.
* `Start` proves the initial bound. `Color` constructs the coloring by induction on the palette and the greedy remainder.
* `Main` uses the standard finite-subgraph degeneracy condition and Mathlib's `SimpleGraph.Coloring` and `chromaticNumber`.
