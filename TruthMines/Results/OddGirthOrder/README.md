# The order of a 4-chromatic graph of large odd girth

Let $G$ be a finite simple graph on $n$ vertices with chromatic number
at least four. Suppose each odd cycle has length at least $2k+1$.
[Solution.lean](Solution.lean) proves

$$
n>1{,}005{,}100\left\lfloor \frac{k-1}{1000}\right\rfloor^2
\qquad (k\ge100{,}001)
$$

in `order_gt`, and gives the simpler inequality **$200n\ge201k^2$**
for $k\ge21{,}000{,}000$ in `order_bound`. The statements use Mathlib's
`SimpleGraph`, `Walk.IsCycle`, `Colorable` and `chromaticNumber`. There
are no extra restrictions on even cycles, intersections of odd cycles,
or embeddings.

## The external problem

[Ngoc and Tuza (1995)](https://doi.org/10.1016/0012-365X(94)00221-4)
asked for the smallest $c$ such that the odd girth of a 4-chromatic
graph is at most $(c+o(1))\sqrt n$. The generalized Mycielski example
has order $2k^2+k+1$. [Beaudou, Foucaud and Naserasr (2022), p. 565 and
footnote 1](https://perso.limos.fr/ffoucaud/Publications/Papers/J40_OddCycleHomCritical_DAM_2022.pdf#page=2)
give both formulations and report the general lower bound $(k-1)^2+2$
from [Jiang (2001)](https://doi.org/10.1002/jgt.1006). The sharp
result of [Esperet and Stehlík](https://arxiv.org/abs/1509.07716)
applies when no two odd cycles are vertex-disjoint.

The leading coefficient of $k^2$ in the general lower bound increases
from $1$ to $1.0051$. In the original formulation this gives
$c\le 2/\sqrt{1.0051}<2$, leaving a gap to the conjectured $\sqrt 2$.
[Wang (2025), §4 and reference 7](https://arxiv.org/pdf/2509.07724#page=4)
mentions a personal communication reporting a minor improvement to
Jiang's theorem without giving the bound. [Naserasr, Pujol and Wang
(2026), p. 19](https://arxiv.org/pdf/2606.25644#page=19) still cite
Jiang for the general lower bound. The comparison here concerns the
explicit published estimates.

## Proof guide

Work in a connected component that requires at least four colors.
Set $m=\lfloor(k-1)/1000\rfloor$ and $K=1000m$. Every odd closed walk
has length greater than $2K+1$, so each closed ball $B_K(x)$ is
bipartite by distance parity. Assume for a contradiction that
$n\le K^2+5100m^2$, with $m\ge100$.

### A deletion set and its growth

Call a set $S$ bipartizing if deleting it leaves a bipartite graph.
For **any** such $S$, the subgraph of edges incident to $S$ contains
an odd cycle. Otherwise use its two colors and give one side of the
bipartition of $G-S$ a third color. Following the vertices of $S$ on
the repeated cycle gives a sequence with steps of distance at most
two and with any $K+1$ consecutive terms distinct. We call such a
sequence a run. See [Cycles.lean](Cycles.lean).

Now minimize $|S|$ and fix a two-coloring of its complement.
For a region $I$ and its outer layer, all in a common $K$-ball,
recolor $I$ by distance parity. Of the previously colored vertices
on the layer, delete those whose color disagrees with that parity.
The two flips partition the layer's previously colored vertices into
the two possible deletion sets. Each set has size at least $|S\cap I|$
by minimality. Thus the layer has at least $2|S\cap I|$ vertices.
We can also select the cheaper flip with respect to a weight on the
layer. See [Exchange.lean](Exchange.lean).

At a term $x$ of a run with at least $K$ predecessors, write
$s_j=|S\cap B_j(x)|$. The run gives $s_j\ge j$ for $j\le K$, whence

$$
j(j-1)\le |B_j(x)|\le j(j-1)+5110m^2.
$$

The upper bound follows by summing the mandatory growth from $j$ to
$K$. Moreover, if $s_j<K$, the first terms outside the ball on the
two sides of $x$ are distinct and in $B_{j+2}(x)$. Thus $s_{j+2}\ge
s_j+2$. If $s_j>j+e$, the excess over the basic bound stays at least
$e$ up to radius $K-e$. This costs $2e(K-e-j)$ vertices in excess
growth. [Growth.lean](Growth.lean) deduces $s_j\le j+5m$ for $j\le420m$
and $s_j\le j+21m$ for $j\le854m$.

### Choosing where to change the deletion set

At a center $x=f(2K)$ on a reference run $f$, take $u,v$ at offsets
$\pm180m$. Apply the layer inequality to the union of balls of equal
radius $j$ about $u,v$. These lie in $B_K(x)$ up to radius $480m$.
The run supplies at least $\min(2j,j+360m)$ distinct vertices of $S$
in the union. Sum the resulting growth bound for the union, and use
the individual upper bounds to estimate the intersection
$L=B_{480m}(u)\cap B_{480m}(v)$. It contains $B_{120m}(x)$ and has at
most $10220m^2$ additional vertices. See [Overlap.lean](Overlap.lean).

Count vertices in $L$ twice. Summing the weighted layer sizes as
$r$ ranges from $120m$ to $191m-1$ gives an excess over $\sum 2r$ of
at most $(5110+10220)m^2$. Since $2\cdot109\cdot71>15330$, at some
radius $r$ the cheaper flip on $B_r(x)$ adds a set $D$ of new
deletions on the next layer satisfying

$$
|D|+|D\cap L|\le r+109m,\qquad |D\cap L|\le109m.
$$

The second inequality uses $|D|\ge s_r\ge r$.
[Layer.lean](Layer.lean) chooses this exchange at each candidate center.

### Why the new deletion set cannot have a run

Make the exchanges simultaneously at a maximal collection of centers
at pairwise distances greater than $465m$. The changed regions are
disjoint and nonadjacent. A run in the new deletion set must exist.
There are two cases.

* If a sufficiently late term is a new deletion at $x$, take the
  interval about it that stays in $B_{274m}(x)$, truncated at $500m$
  steps each way. No other change reaches that ball. Of the old terms,
  all but at most $5m$ are accounted for by the reference run at offsets
  within $\pm137m$. Only the two portions with absolute offset greater
  than $r/2$ can survive, at most $77m$ vertices each. Both portions must
  be visited. Indeed, a truncated end gives at least $500m$ terms, more
  than $77m+5m+300m$. With two actual exits, the first and last $41m+1$
  terms each lie outside $B_{191m}(x)$, giving more than $82m$ old terms.
  See [Exit.lean](Exit.lean).
* Otherwise a tail is an old run. By maximality a center on this tail
  is within $465m$ of a chosen $x$. Take $194m$ steps each way about
  that term. All $388m+1$ terms are in $B_{854m}(x)$. Using the reference
  offsets within $\pm427m$ and excluding offsets within $\pm60m$ leaves
  at most $367m$ vertices per side, plus at most $21m$ exceptions.
  Again both sides occur.

Choose occurrences of opposite sides with smallest index gap $g$.
In the first case, $g\ge r-5m$. Indeed, if the reference indices are
$i<j$, then $j>i+r$. A shorter passage would place the reference terms
from $j$ through $j+5m$ in $B_{2r}(f(i))$ in addition to the terms at
indices $i-r$ through $i+r$, violating the surplus bound. The same
argument with $120m$ in place of $r$ rules out the second case, where
$g-1\le21m$.

Finally each endpoint in the first case is within $360m-r$ of its
respective pole $u$ or $v$. Put $d=\lfloor(r+120m)/2\rfloor$.
Intervening terms at most $d$ steps from both ends belong to $L$.
If $g\le d$, all $g-1$ do, exceeding $109m+5m$. Otherwise, counting
intervening terms with weight two in $L$ gives weight at least
$(g-1)+(2d-g+1)=2d$, exceeding $r+109m+2\cdot5m$. This contradiction
finishes the proof. See [Window.lean](Window.lean),
[Passage.lean](Passage.lean) and [Packing.lean](Packing.lean).
