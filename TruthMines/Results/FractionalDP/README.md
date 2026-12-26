# A universal leading constant for fractional DP-coloring

[Dhawan, Nguyen and Rathi, Question 4.2](https://arxiv.org/pdf/2609.10978v2#page=14)
asks for an absolute constant in the fractional DP-coloring bound for
$d$-degenerate $K_{1,t,t}$-free graphs. Their
[Corollary 1.15](https://arxiv.org/pdf/2609.10978v2#page=5)
gives $(16t+o(1))d/\log d$. We obtain

$$
\chi_f^{\mathrm{DP}}(G)\le (4+o_t(1))\frac{d}{\log d}.
$$

The leading constant is independent of $t$. As in that corollary we fix
$t$ and allow the threshold for $d$ to depend on $t$. A bound uniform
over all $t$ at each $d$ would fail on complete graphs with $t>d$.

## What Lean proves

In [Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) (proved in [Bounds.lean](Bounds.lean)), `fractional_dp` takes any $t$ and
$\varepsilon>0$. For every sufficiently large $d$ and every finite
$d$-degenerate $K_{1,t,t}$-free graph, there exists $q_0\ge1$ such that
for every $q\ge q_0$ and every $q$-fold DP-cover, **one independent set**
in the cover contains at least

$$
q\,\frac{\log d}{(4+\varepsilon)d}
$$

colors from **each** list. This gives the bound by
[Definitions 1.8–1.10](https://arxiv.org/pdf/2609.10978v2#page=3).
The theorem `density` gives the explicit fraction

$$
\frac{\log d-(2t+6)\log(2\log d)-16}{4d}
$$

whenever $d>0$, $2\log d\ge128$ and the numerator is positive.
All logarithms are natural. There is no bound on graph order or maximum degree.

* [Degenerate](../../Core/Combinatorics/GraphDegeneracy.lean) asks for a vertex
  of degree at most $d$ in each nonempty induced subgraph.
* [FanFree](Tuples.lean) forbids two sets of $t$ neighbors of the same
  vertex with all cross edges present. Looplessness makes the sets disjoint.
  Edges within either set are allowed.
* [Cover](Cover.lean) gives each color of the conflict graph $H$ a unique
  host vertex of $G$. Fibers are the lists. Edges project to edges of
  $G$ and the projection is injective on each neighborhood, exactly the
  partial matching condition. Lists are independent.
  [Lift](Lift.lean) orders the colors by a degeneracy order of their hosts.
  Each color has at most $d$ earlier neighbors and each neighborhood in
  $H$ is still $K_{t,t}$-free.

## Proof

Use the evolving weights of
[Martinsson and Steiner](https://doi.org/10.1017/fms.2025.10112) and the
capped updates of [Allen, Dhawan and Noel](https://arxiv.org/pdf/2607.26271#page=5).
[Kuang, Lin and Wang](https://arxiv.org/pdf/2611.26277#page=3)
give a sharp ordinary fractional bound under **global** $K_{t,t}$ exclusion
using a weighted Kővári–Sós–Turán estimate.
Here we use the exclusion only **within one neighborhood**. The main
step is to give a vertex credit for internal edges already exposed there.
This neutralizes the upward drift caused by triangles without a loss
depending on $t$ in the leading constant.

Write $X=2\log d$, $L=\log d-(2t+6)\log X$, $p=L/(2d)$,
$c=X^{-(2t+4)}$, $\delta=16/X$. Initially every color has weight $p$.
At $x$, take it with probability $r=w_x$ if $w_x\le c$, and with
probability zero otherwise. For an undecided neighbor of weight at most
$c$, set the weight to zero on a hit and divide by $1-r$ on a miss.
Weights exceeding $c$ freeze, and processed vertices keep their old weights.
Every weight has unchanged mean and stays in $[0,2c]$.

For an undecided color $y$ let $B$ be its earlier neighbors and $P$ the
processed vertices. Write

$$
S=\sum_{j\in B}w_j,\qquad
M_i=\sum_{j\in B\cap N(i)}w_j,\qquad
E=\sum_{i\in B\cap P}w_i M_i .
$$

The key estimate is $2E\le\delta L$ whenever $S\le 2L$.
For each row $i\in B$, the sum of products of weights over ordered
$t$-tuples of distinct neighbors in $B$ is at least
$(M_i-2tc)_+^t$, since each new choice excludes weight at most $2tc$.
Any tuple occurs in fewer than $t$ rows. Thus the sum of these powers
is at most $tS^t$. Rows with $M_i\le 2/X$ contribute at most $2S/X$ to
$E$. For the others $M_i-2tc\ge1/X$, so each $w_i M_i$ is at most
$4cLX^t(M_i-2tc)_+^t$. The stated estimate follows.
See [Tuples](Tuples.lean), [Credit](Credit.lean) and
[Threshold](Threshold.lean).

Give $y$ score zero when $S>L$ and otherwise give it

$$
g_y=\frac{w_y}{L}\big((1-\delta)L-S+2E\big)_+ .
$$

This lies in $[0,w_y]$. For $S\le L$ the weight at $y$ is live since
$w_y\le p\exp((1+2c)S)\le c$. When $y$ is processed replace its score
by its inclusion indicator. In every step each score has nondecreasing
mean. To see the key case, start at $S\le L$. After the update $S'\le2L$,
so the expression without the positive part is a lower bound even if
$S'>L$.

* Outside $B$ a decision leaves $w_y$ fixed. The terms of $E$ have
  unchanged mean because the first factor is already fixed.
* At $x\in B$ a hit kills $w_y$. A miss multiplies it by $1/(1-r)$.
  On that branch $S$ increases by at most $2w_x M_x$, and $E$
  increases by at least $w_x M_x$ because the row of $x$ is added.

See [Balance](Balance.lean), [Scores](Scores.lean), [Growth](Growth.lean)
and [Valid](Valid.lean).

Finally, each list starts with total score at least $q p(1/2-\delta)$.
Track the sum over lists of squared positive shortfalls from this level.
One step changes only scores within distance two, at most $(n+1)^2$
colors for $n=|V(G)|$, independently of $q$. By the sign of the mean
change, the expected increase in total loss is at most $n(n+1)^4$.
Choose a supported branch achieving that inequality at each decision.
After $nq$ decisions the loss is $O_n(q)$. A fixed positive shortfall in
density on even one list would cost order $q^2$. The explicit fraction
above is strictly below $p(1/2-\delta)$, as checked in
[Parameters](Parameters.lean). See [Fluctuation](Fluctuation.lean),
[Iteration](Iteration.lean) and [Selection](Selection.lean).
