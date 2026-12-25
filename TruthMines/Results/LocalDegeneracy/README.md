# List coloring with degeneracy and maximum degree bounds

[Bradač, Fox, Steiner, Sudakov and Zhang, Problem 6.2](https://arxiv.org/pdf/2601.15245#page=22)
asks whether triangle-free $d$-degenerate graphs with maximum degree
$\Delta\le \exp(d^{1-\varepsilon})$ have chromatic number
$O_\varepsilon(d/\log d)$ for every fixed $\varepsilon>0$.
This gives an affirmative answer, even with separate color lists.

## Statements

Let $G$ be a finite triangle-free simple graph in which every nonempty
induced subgraph has a vertex of degree at most $d$. There is **no**
bound on the number of vertices. Write $n\ge1$ for an integer satisfying
$\Delta(G)\le 2^n$.

* [Solution.lean](Solution.lean) (via [Lists](Lists.lean)), `list_coloring`. For any positive integer $r$ with
  $n2^{11r}\le d$, every assignment of finite lists of size at least
  $\lfloor 64d/r\rfloor$ admits a proper coloring from the lists.
* [Solution.lean](Solution.lean) (via [Bounds](Bounds.lean)), `colorable`. If $n^{k+1}\le d^k$ and
  $d\ge 2^{11(k+1)}$ for an integer $k\ge0$, then
  $\chi(G)\le\lfloor1408(k+1)d/\lfloor\log_2 d\rfloor\rfloor$.
  The proof takes $r=\lfloor\lfloor\log_2 d\rfloor/(11(k+1))\rfloor$.

To read off Problem 6.2, take a fixed $k$ with
$k/(k+1)>\max(0,1-\varepsilon)$ and
$n=\lceil d^{1-\varepsilon}/\log 2\rceil$ with natural log in the denominator.
Then $1\le n\le d^{k/(k+1)}$ for all sufficiently large $d$.
The integer inequalities above are the formalized statements.

[Theorem 1.1 of Bradač et al.](https://arxiv.org/pdf/2601.15245#page=2)
gives an ordinary coloring with $O(d/\log(d/\log |V|))$ colors for
$|V|\le2^{cd}$. A bound on $\Delta$ allows connected graphs of arbitrarily
large order. The paper explains the consequence for graphs excluding a
clique immersion on [page 22](https://arxiv.org/pdf/2601.15245#page=22).
The immersion application is outside this formalization.

## Local choices in a sequential process

The proof takes inspiration from the evolving weights of
[Martinsson and Steiner](https://doi.org/10.1017/fms.2025.10112) and
[Bradač et al., Lemma 2.1](https://arxiv.org/pdf/2601.15245#page=5).
Information can propagate arbitrarily far along a chain of decisions.
We use locality of the **change** in certain penalties at each step.
The penalties themselves may depend on the entire history.

Give each vertex $y$ a nonnegative penalty $p_y$. Let $J$ be a graph on
these vertices, with closed neighborhoods $N[y]$ of size at most $D$.
Use [Shearer's polynomial](https://doi.org/10.1007/BF02579368)

$$
Q(W) = \sum_{I\subseteq W,\ I\text{ independent in }J}
          \prod_{y\in I}(-p_y).
$$

Maintain $Q(W)>0$ for every $W$, so in particular $p_y<1$. Initially this
holds if $p_y\le 1/(4D)$. Indeed, deletion gives
$Q(W+x)=Q(W)-p_x Q(W\setminus N[x])$ for $x\notin W$.
Inductively $Q(W)$ is at least $(1-|W\setminus S|/(2D))Q(S)$ and
at most $Q(S)$ for $S\subseteq W$. This bounds the subtracted term by
$Q(W)/(2D)$ and gives the next step.

Suppose a decision can change penalties only in a clique $C$ of $J$,
and each updated penalty $p'_y$ has mean at most $p_y$. Only one vertex
of $C$ can occur in an independent set. Hence $Q(V)$ is affine in these
penalties with coefficients $-Q(V\setminus N[y])<0$. Choose a supported
outcome making $Q'(V)\ge Q(V)$.

This preserves **all** the strict inequalities. Otherwise take a set $W$
minimizing $\rho=Q'(W)/Q(W)\le0$. For any $x\notin W$,

$$
p'_x Q'(W\setminus N[x]) \ge \rho p_x Q(W\setminus N[x]).
$$

Outside $C$ this follows by minimality and $p'_x=p_x$. Inside $C$ the
polynomial on the left has unchanged positive value. Deletion now gives
$Q'(W+x)\le \rho Q(W+x)$. Adding all missing vertices contradicts
$Q'(V)>0$.

See [Shearer](Shearer.lean), [Initial](Initial.lean),
[Preservation](Preservation.lean), [Average](Average.lean)
and [Choice](Choice.lean).

## Color weights

Choose $m\ge4\cdot 2^{8r}$ such that $d\le nmr$. We use lists $L_y$
of size at least $32nm$. Taking $m=\lfloor d/(nr)\rfloor+1$ suffices
under the hypotheses of `list_coloring`.

Let $B_y$ be the earlier neighbors of $y$ in a degeneracy order.
Start weights $w_{yc}=a=1/(nm)$ for every vertex and color.
Weights exceeding $\beta=a2^{8r}$ freeze at their first such value.
Define

$$
H_{yc}=w_{yc}\max\left(1-\frac{1}{2r}\sum_{z\in B_y}w_{zc},0\right),
\qquad
p_y=2^{4n}\prod_{c\in L_y}(1-nH_{yc}).
$$

At $x$, take one color from $L_x$ with probability proportional to
$H_{xc}$. Write $b_c$ for its probability, zero off the list.
For each later neighbor $y$, set its unfrozen weight for the chosen
color to zero, and divide every other unfrozen weight by $1-b_c$ in
its own column. Retain all weights at $x$ for later use.

The following estimates justify this rule.

1. For nonnegative $u_i$ with $2\sum u_i\le R$ and positive integer $R$,
   $\prod(1+u_i)\le2^R$. Indeed $\prod(1-u_i/R)\ge1/2$, so
   $\prod(1+u_i/R)\le2$, and Bernoulli's inequality suffices.
2. Whenever $w_{yc}\le2\beta$, one has $nH_{yc}\le1/2$.
   If $\sum_{c\in L_y} H_{yc}\le1$, using $(1-s)^{-1}\le1+2s$
   on $[0,1/2]$ and the preceding estimate with $R=4n$ gives $p_y\ge1$.
   Thus positivity of the polynomials gives total score greater than one,
   so $b_c\le H_{xc}\le w_{xc}$.
3. Every positive score has $w_{yc}\le\beta$. In fact, maintain
   $w_{yc}\le a\prod_{z\in B_y\text{ processed}}(1+2w_{zc})$.
   For a positive score, $\sum_{z\in B_y}w_{zc}<2r$. Estimate 1 with
   $R=8r$ gives the claim. Consequently $b_c\le\beta\le1/4$.
   Since $(1-b_c)^{-1}\le 1+2b_c$, the product bound propagates,
   and each updated weight is still at most $2\beta$.
   A color picked at an earlier neighbor is therefore unavailable,
   either at weight zero or frozen.

Initially $H_{yc}\ge a/2$ and hence
$p_y\le 2^{4n}(1-1/(2m))^{32nm}\le2^{-12n}$ by Bernoulli's inequality.
Use $J=G^4$. Its closed neighborhoods have size at most
$(\Delta+1)^4\le 2^{8n}$. Thus the polynomials start positive.

See [Exponential](Exponential.lean), [Penalty](Penalty.lean),
[Available](Available.lean), [Update](Update.lean),
[Parameters](Parameters.lean) and [Start](Start.lean).

## Why the penalties work

Each individual weight has unchanged mean. Fix $y$ and consider a
decision at $x$.

* If $x\in B_y$, no vertex of $B_y$ can be adjacent to $x$ within
  that set, by triangle-freeness. The discount multiplying $w_{yc}$
  stays fixed, so $H_{yc}$ has unchanged mean. Choosing $c$ moves
  the factor $1-nH_{yc}$ upwards relative to skipping $c$.
* Otherwise $w_{yc}$ is fixed. The discount is convex in a sum of
  weights of unchanged mean. Thus the mean score can only increase.
  Choosing $c$ moves its factor downwards relative to skipping it.

Each nonnegative factor depends only on whether its own color was
chosen. At a given vertex they all move in the same direction. Their
product has mean at most the product of their means. To see the induction
step, let $F$ be one factor, $T$ the product of the others and $F_0,T_0$
their values when all colors are skipped. We have
$(F-F_0)(T-T_0)=0$ for every outcome, and
$(\mathbb E F-F_0)(\mathbb E T-T_0)\ge0$. This proves the required
covariance inequality. The new penalty has mean at most the old one.

A decision changes penalties only within distance two, a clique in $G^4$.
The local choice argument therefore applies at each step until the
whole graph is properly colored. This is an existence proof using rational
averages. No efficient evaluation of the polynomials is assumed.

See [Products](Products.lean), [Discount](Discount.lean),
[Locality](Locality.lean), [Progress](Progress.lean),
[Coloring](Coloring.lean) and [Neighborhoods](Neighborhoods.lean).
