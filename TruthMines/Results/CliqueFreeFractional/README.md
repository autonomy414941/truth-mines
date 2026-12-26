# Sublinear fractional coloring of clique-free degenerate graphs

This answers [Problem 6.4 of Bradač, Fox, Steiner, Sudakov and Zhang](https://arxiv.org/pdf/2601.15245#page=22) affirmatively. For every fixed $r\ge 3$ and every $\varepsilon>0$, all sufficiently large $d$ satisfy
\[
  \chi_f(G)\le \varepsilon d
\]
for every finite $K_r$-free $d$-degenerate graph $G$, without any bound on its order or maximum degree. See `fractional_coloring` in [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) (proved in [Main.lean](Main.lean)). The conclusion supplies nonnegative real weights on independent sets, total at most $\varepsilon d$, covering every vertex to weight at least one.

The triangle-free case is due to [Martinsson and Steiner](https://arxiv.org/abs/2501.18238). The [lower construction in Theorem 1.6](https://arxiv.org/pdf/2601.15245#page=3) gives $\Omega_r(d/\log^{(r-2)}d)$ with iterated logarithms. In particular a bound of order $d/\log d$ cannot extend to $r=4$. The proof here gives sublinearity and leaves the optimal rate open.

## A target at one degree scale

Fix $a>0$ and order the vertices. Write $B_y$ for the earlier neighbors of $y$, $b_y=|B_y|$ and
\[
 t_y=\sum_{x\in B_y}|B_x\cap B_y|.
\]
Thus $t_y$ counts the triangles ending at $y$. At scale $d$ with coefficient $c\ge0$, ask for an independent set distribution with inclusion probabilities at least
\[
  \frac ad\left(2-\frac{b_y}d-\frac{c\,t_y}{d^2}\right).
\]
This assertion covers *all* graphs in the class at once, even those with many vertices having $b_y>d$. A vertex with $b_y>2d$ has nonpositive target. We can discard every such vertex, since the targets only increase on the remaining graph. A zero coefficient gives the desired bound $a/d$ throughout any $d$-degeneracy order.

For an initial scale $m$, take $m$ large enough that on every triangle-free $2m$-degenerate graph we can achieve $2a/m$. This follows in Lean from the [fractional DP theorem](../FractionalDP/README.md) at $t=1$ by taking a disjoint union of identical copies and drawing a uniform layer. Keep only the vertices with $b_y\le 2m$ and $t_y=0$. They induce a triangle-free graph, and $c=2m^2$ makes every omitted target nonpositive.

## Gaining a fixed amount per step

Assume sublinearity for $K_r$-free graphs and a target at scale $m$ for $K_{r+1}$-free graphs. We will transfer the latter target to a sufficiently large scale $d$ while reducing its triangle coefficient by $1/6$.

After discarding vertices with $b_y>2d$, give $y$ one tag per earlier neighbor, and one private tag. Choose a uniformly random ordering of all tags and group each vertex by its earliest tag. Equivalently, choose a uniform tag among all those still in play, form its group, and recurse on the remaining vertices. Each group is a singleton or lies in one neighborhood. Thus it is $K_r$-free and has degeneracy at most $2d$.

In each group sample an independent subset with inclusion probabilities exactly $p=m/d$, independently between groups. This uses the induction hypothesis for $K_r$-free graphs at parameter $2m$ and degree $2d$, followed by trimming any excess inclusion probabilities. Write $T$ for the union. For $x\in B_y$, at most $6d$ tags belong to one or both endpoints. The pair is impossible in $T$ whenever the earliest of these tags lies in the intersection. Therefore
\[
 \Pr(x,y\in T)\le p^2\left(1-\frac{|B_x\cap B_y|}{6d}\right).
\]
Every triangle survives with probability at most $p^3$, since all three groups must be different.

Now sample an independent set in the graph on $T$ using the guarantee at scale $m$. In expectation the constant term at $y$ is multiplied by $p$, the degree count with $y$ retained is at most $p^2(b_y-t_y/(6d))$, and the corresponding triangle count is at most $p^3t_y$. Substituting $p=m/d$ gives exactly the target at $d$ with coefficient $c-1/6$ whenever $c\ge1/6$.

After $12m^2$ steps, where $m$ denotes the initial scale, the coefficient is zero. Singleton groups transfer the result to every larger scale without loss. All scales are chosen before the input graph. This proves the induction on $r$.

## Lean proof map

* `Law`, `Sampling`, `Union` give the expectation calculus, trimming, and clique estimates for independent trials on disjoint groups.
* `Pivot`, `Groups`, `Order`, `Moments`, `SmallerClique` prove the shared-tag saving and its effect on the two local counts.
* `Potential`, `Transfer`, `Induction` prove the target estimates and finite induction.
* `Diagonal`, `TriangleFree` supply the starting case. `Weights` and `Main` extract the ordinary fractional coloring and apply a degeneracy order.
