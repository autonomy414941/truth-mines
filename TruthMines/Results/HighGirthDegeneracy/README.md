# Coloring degenerate graphs of large fixed girth

[Bradač, Fox, Steiner, Sudakov and Zhang, Problem 6.1](https://arxiv.org/pdf/2601.15245#page=21)
asks how far beyond exponential order one can still save colors in a triangle-free
$d$-degenerate graph. The last part asks about an additional large constant girth
assumption. The underlying question about graph order and degeneracy goes back
to Fox at Oberwolfach in 2025, as described on [page 2](https://arxiv.org/pdf/2601.15245#page=2).

We obtain the following bounds for every fixed positive integer $k$ and graphs
of order $n\le 2^{d^k}$.

| Minimum girth | Number of colors | Lean claim in [Statement](Statement.lean) / theorem in [Solution](Solution.lean) |
| --- | --- | --- |
| $2k+5$ | $o(d)$ | `Claim.sublinear` / `sublinear` |
| $2k+7$ | $O_k(d/\log d)$ | `Claim.logarithmic` / `logarithmic` |

For example, the first row covers $2^{d^2}$ vertices at girth nine.
The order threshold is superexponential in $d$ for each $k\ge2$.
The assumption concerns ordinary girth, including even cycles. The question
under the triangle-free assumption alone remains open here.

## Exact statements and comparison

All graphs are finite simple graphs. `Degenerate G d` means each nonempty induced
subgraph has a vertex of degree at most $d$. [Ordering](Ordering.lean) proves
that this gives an order with at most $d$ earlier neighbors per vertex.
The statements use Mathlib's `SimpleGraph.egirth` and `SimpleGraph.Colorable`.
Acyclic graphs have infinite extended girth. Both conclusions give proper vertex
colorings.

* For any integer $\ell\ge1$, put $b=4(k+1)\ell$ and $t=192\ell b^k$.
  If $d\ge 4\cdot 2^t t$, the first bound gives $\lfloor d/\ell\rfloor$ colors.
* Put $b=2(k+1)$ and $B=16 b^{k+1}$. If $d\ge B$, the second bound gives
  $\lfloor (192 b^{k+1}+4)d/\lfloor\log_B d\rfloor\rfloor$ colors.

[Theorem 1.1 of Bradač et al.](https://arxiv.org/pdf/2601.15245#page=2)
gives $Cd/\log(d/\log n)$ for triangle-free graphs on $n\le2^{cd}$ vertices.
Already at exponential order the denominator can be constant. The graph
case of [Basu et al., Theorem 1.4](https://arxiv.org/pdf/2612.22631#page=5)
also has an additive $C\log(2n)$ term. The order of the second bound in the
table is sharp up to a factor depending on $k$ by the **lower** bound of
[Allen, Dhawan and Noel, Theorem 1.4](https://arxiv.org/pdf/2607.26271#page=3).
For fixed girth $g=2k+7$, taking their size parameter $n=d^{g+1}$ and
$\delta=1/2$ satisfies (3) for large $d$, since $H_n=O_g(\log d)$.
Their fractional lower bound also bounds the ordinary chromatic number
from below. Their upper bound concerns fractional coloring. These
literature comparisons are separate from the Lean proofs of the upper bounds.

## Proof

Fix a degeneracy order. Write $L_x$ for the earlier neighbors of $x$ and
$D_h(x)$ for the endpoints of decreasing walks of length $h$ from $x$.
When the girth is at least $2h+5$, two distinct such paths from the same
vertex, even of different lengths at most $h+2$, cannot have the same
endpoint. Otherwise their union contains a cycle of length at most $2h+4$.
[Layers](Layers.lean) proves the disjointness needed below.

### Independent sets with simultaneous estimates

Take $a=1/(8m)$ where $m\ge 4\cdot 2^t$ and $d\le mt$.
We use a stopped version of the ordered independent set process in
[Martinsson and Steiner](https://doi.org/10.1017/fms.2025.10112) and
[Bradač et al., Lemma 2.1](https://arxiv.org/pdf/2601.15245#page=5).

Start each weight $w_x$ at $a$ and process vertices in order. A vertex
whose weight ever exceeds $1/4$ is frozen at that weight and never picked.
At $x$, take $p=w_x$ if active and $p=0$ otherwise. Consider picking $x$
with probability $p$. Each active later neighbor has its weight set to zero
on a pick and divided by $1-p$ otherwise. Record the weight at $x$ unchanged.
No two adjacent vertices can be picked. Let $r_x=w_x$ until processing $x$,
then use the indicator of picking $x$, retaining $r_x=w_x$ if frozen.

Both $r_x$ and $w_x$ have unchanged conditional mean at every step.
At termination we have

$$
w_u^2\le a^2\prod_{z\in L_u}(1+4w_z)
$$

by $1\le(1-p)^2(1+4p)$ on $[0,1/4]$. Hence the nonnegative factor

$$
F_u=1-r_u+16a^2\prod_{z\in L_u}(1+4w_z)
$$

is at least one whenever $u$ is missed, including when $u$ freezes.
Initially $F_u\le 1-a/2$, using $(1+4a)^m\le 2$ and $m\ge4\cdot 2^t$.

A decision changes at most one weight in the product defining $F_u$,
by disjointness of the branches below $u$. Its conditional mean is thus
preserved. Crucially, if $U\subseteq D_h(x)$, a decision can affect
$F_u$ for at most one $u\in U$. Any affected $u$ is at most two decreasing
steps from the decision vertex in the direction from $u$ to that vertex.
This accounts for the two extra levels in the girth condition.
Consequently $\prod_{u\in U}F_u$ also has unchanged conditional mean.

Given any collection of such sets $U$ of size $s^h$, sum their products
and always take a positive-probability decision that does not increase
the sum. At most a fraction $(1-a/2)^{s^h}$ of the collection is missed.
[Fair](Fair.lean), [Weights](Weights.lean), [Advance](Advance.lean),
[Factors](Factors.lean) and [OneRound](OneRound.lean) implement this
argument with rational two-outcome averages.

### From many hits to fewer colors

Include **every** $s^h$-subset of each $D_h(x)$. Since $|D_h(x)|\le d^h$,
there are at most $n2^{d^h}$ sets. Repeat on the missed sets.
If $d>0$, $n\le 2^{d^h}$ and $bs\ge d$, the choice $q=48mb^h$ gives

$$
n 2^{d^h}(1-a/2)^{q s^h}<1
$$

using $(1-a/2)^{16m}\le 1/2$. Color the union of the chosen independent
sets with $q$ colors. Every vertex now has fewer than $s^h$ uncolored
vertices in its $h$-th predecessor layer.

On the remaining vertices, remove all vertices with fewer than $s$ remaining
earlier neighbors, repeating $h$ times. Any survivor would have $s^h$
distinct uncolored predecessors at depth $h$, by branch disjointness.
Thus there are at most $h$ parts to color, each with fewer than $s$
earlier neighbors per vertex in its own part. See [Hits](Hits.lean),
[Estimates](Estimates.lean), [Palette](Palette.lean), [Peel](Peel.lean)
and [Reduction](Reduction.lean).

### Iterating the reduction

For the first bound take $h=k$, $m=\lfloor d/t\rfloor+1$ and
$s=\lfloor d/b\rfloor+1$. Greedy coloring on each part costs $s$,
so the total is at most $48mb^k+ks\le d/\ell$.

For the second bound set $h=k+1$. At degeneracy $b^jmt$, take
$s=b^{j-1}mt$ for $j>0$ and use the same reduction recursively on the
$h$ parts. It suffices that $n\le2^{(bmt)^h}$ for all the nontrivial
steps. Since $b=2h$, summing the costs and coloring greedily at $j=0$
gives at most

$$
96b^jmb^h+h^j(mt+1)
$$

colors. Take $j=t=\lfloor\log_B d\rfloor$ and $m=\lfloor d/(b^tt)\rfloor+1$.
Then $m\ge4\cdot 2^t$, $d\le b^tmt\le2d$ and $(b^t)^h\le d$.
In particular $d^{h-1}\le(mt)^h$, so the size condition holds throughout.
Finally $t h^t\le b^t$ bounds the contribution from the last parts.
[Iteration](Iteration.lean) and [Bounds](Bounds.lean) prove the recurrence
and the rounded bounds.
