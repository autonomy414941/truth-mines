# The logarithmic transition from three colors to four

For a simple graph $G$, say the budget $f$ holds if for every finite
vertex set $X$ one can delete at most $f(|X|)$ edges to make $G[X]$
bipartite. This is `DeletionBound` in [Statement.lean](Statement.lean).
It uses unordered pairs. Allowing nonedges in a deletion set has no effect
since one can discard them. Passing to arbitrary subgraphs on the same
vertex sets gives the same condition.

Write $L(n)=\lfloor\log_2 n\rfloor$, with $L(0)=0$.

* **Forcing.** The budget $\lfloor L(n)/16384\rfloor$ forces a proper
  three-coloring, even for infinite graphs. If it holds only for
  $n\ge N$, deleting finitely many edges suffices for three colors.
* **Sharp order.** There is a graph on $\mathbb N^3$ obeying the budget
  $20L(n)$ whose chromatic number remains exactly four after every
  finite edge deletion.

The Lean claim specifications (`Claim.colorable_three`, `Claim.eventually_colorable_three`,
and `Claim.logarithmic_threshold`) live in [Statement.lean](Statement.lean), and the public
theorems (`colorable_three`, `eventually_colorable_three`, and `logarithmic_threshold`) are
proved in [Solution.lean](Solution.lean). The optimal multiplicative
constant remains open.

## Comparison

[Erdős, Hajnal and Szemerédi (1982), Definition 3.1 and Problem 3](https://www.renyi.hu/~p_erdos/1982-11.pdf#page=5)
study this profile and ask how slowly it can grow for infinite chromatic
number, including logarithmic growth. The later universal question
[Erdős #74](https://www.erdosproblems.com/74) already has a negative answer.
[Adamczewski and Bloom, Appendix B.2, Theorem 2](https://arxiv.org/pdf/2609.25050#page=10)
report a formal proof that **some** divergent budget forces three colors
and suggest order $\log n/\log\log n$ for the argument.

The gain here is a **logarithmic budget forcing three colors**. This pins
down the order of the first transition. An
[anonymous unrefereed manuscript, Theorem 5.1 and §8, question 2](https://doi.org/10.5281/zenodo.25091168)
gives the $O(\log n)$ example direction via expanding layers and asks
about the gap. Its classification of budgets permitting infinite chromatic
number is a different threshold. The proof here includes a direct
quadrangulation construction to check both directions in Lean. No priority
is claimed for the order of the example or the disproof of #74.

## Why the forcing bound is logarithmic

The induction uses the idea of repairing a binary assignment with a third
color across four levels, as in
[one earlier formal proof](https://github.com/tadamcz/erdos74/blob/e127ee587c7c91267eecdb3569443d2b0ad64b52/Erdos74/Resolutions/Erdos74_81usd_13h.lean#L1853).
There the radius obeys a factorial-scale recurrence and the certificate
uses a branching tree. Two changes work together here. Control the
third color in **every** integer height function to get a linear radius.
Then use bounded-support terminal flows to get a singly exponential
witness even at that radius.

### A small witness inside the region to repair

Store both orientations of every edge of a finite graph. Start with a
binary assignment $b$ with $t>0$ monochromatic arcs. Let $D$ be their
endpoints, so $|D|\le 2t$. Take the induced region $H$ within $R=6t$
steps of $D$. In $H$ keep only the arcs proper under $b$, giving $B$.
Every vertex incident to $B$ still lies within $R$ steps of $D$ in $B$.
Indeed, one can restart a path at the last monochromatic edge.

For a new binary assignment, its agreement set with $b$ cuts $B$.
A crossing edge of $B$ becomes monochromatic. All originally
monochromatic edges have endpoints in $D$. It suffices to remember on
a small vertex set $W\supseteq D$ all terminal cut sizes up to $t$.

For each of the at most $2^{2t}$ splits $S,T$ of $D$, take the minimum
separating cut size capped at $t$, say $k$. A flow with value $k$ on at most
$2\cdot 4^{R+k+1}k$ arcs exists by the argument below. Put all these
flow endpoints in $W$ along with $D$. Then
$$
 |W|\le 2t+2^{2t}\cdot 4\cdot 4^{6t+t+1}t\le 2^{32t}.
$$
Any separation on $B[W]$ of cost below $t$ has cost at least $k$, so
the same split of $D$ can be realized on $B$ with no increase.

The assumed budget gives an assignment on $W$ with $q$ monochromatic
arcs where $8192q\le L(|W|)\le32t$. Its agreement cut costs at most
$q<t$. Extend the terminal split as above. The new assignment on $H$
has $s\le q+2q$ monochromatic arcs, hence $64s\le t$. See
[TerminalCuts](TerminalCuts.lean), [Defects](Defects.lean) and
[Neighborhood](Neighborhood.lean).

### Why a short flow exists

Maintain a set of used arcs with net value $r$ across every separating
cut, and integer potentials $p$ in $[0,M]$, pinned to $0,M$ on $S,T$.
Used arcs strictly increase $p$, and every arc increasing it by at
least two is used. Start with zero flow and potential.

While $r<k$, every level below $M$ occurs at an endpoint of $B$.
Otherwise all arcs crossing out of the corresponding sublevel set are
used and none enter it in the flow, giving a cut of size $r$. Thus
$M$ has a maximum for the current used set. At a maximum there is a path
from $S$ to $T$ of unused forward steps increasing $p$ by one and
reversed used steps decreasing $p$ by one. If there were no such path,
raising $p$ outside the reachable set would increase $M$. Toggle the
arcs along a shortest such path. The value increases by one and the
potential remains valid. This also keeps every level below $M$ occupied
at the last augmentation. See [Augment](Augment.lean) and
[Potential](Potential.lean).

On the line of levels put all unit edges and the projections of the used
arcs. Every cut between consecutive levels has at most $k+1$ edges
across it, since exactly $k$ used arcs cross it. This graph contains the
projection of every path in $B$ after collapsing stationary steps.
Hence two balls of radius $R$, centered at $0,M$, cover the levels.
The number of used arcs is at most $Mk$.

In any ordered graph of cutwidth $w$, a radius-$R$ ball contains at most
$4^{R+w}$ points. For $w=0$ it is a singleton. Otherwise take shortest
paths from the center to the two extreme points of the ball. Restrict
to the ball and remove edges with both endpoints on the union of the
paths. This reduces the width by at least one, as every relevant cut
loses an edge. On a shortest path to any point, the last meeting with
these two paths at depth $i$ leaves at most $R-i$ steps in the new
graph. There are at most two such meeting points at each depth. Induction
bounds the size by $2\sum_{i=0}^R4^{R-i+w-1}\le4^{R+w}$.
This additive exponent yields the required flow bound. See
[Spine](Spine.lean), [Width](Width.lean) and [ShortFlow](ShortFlow.lean).

### Repair with a simultaneous height bound

Induct on $t$ to produce a proper three-coloring whose third color
occupies at most $32t$ levels of **any** integer-valued nonnegative
1-Lipschitz height. The case $t=0$ is immediate. Apply induction on $H$
with the improved binary assignment above. Write $Z$ for the resulting
third color. For the distance from $D$ there are four consecutive levels
$4j+1,\ldots,4j+4$ avoiding $Z$, with $j\le32s$.

Use the core $U$ consisting of $D$ and the members of $Z$ up to level
$4j$. Its radius-four neighborhood lies in $H$ and contains no members
of $Z$ outside $U$. In the four layers around $U$ both assignments are
proper and binary. Keep common colors. Where the assignments disagree,
use the successive pairs $(0,1),(2,1),(2,0),(1,0)$ indexed by the
inner binary color. This gives a proper three-coloring equal to the old
binary assignment outside the neighborhood.

Every new use of color two lies within four steps of $U\subseteq D\cup Z$.
Thus for any height it occupies at most $9(2t+32s)\le32t$ levels. This
closes the induction. See [Layers](Layers.lean) and [Repair](Repair.lean).

Compactness gives the result for arbitrary vertex types. If the bound
only holds from order $N$ and no finite deletion suffices, repeatedly
apply the uniform theorem by contraposition, erasing all pairs inside
previously chosen sets. Each step supplies a set of fewer than $N$
vertices requiring another deletion on a fresh edge. The union of $k$
such sets needs at least $k$ deletions and has at most $kN$ vertices,
contradicting the eventual bound for large $k$.

## The matching example

Fix odd $m\ge3$ and put $R=2^m$. At row $j=0,\ldots,R$ take a cycle of
length $2M_j$ with $M_j=m3^j$. Identify opposite positions on row zero.
Join each $i$ to $3i$ and $3i+2$ on the next row. Cap the last row with
a pole adjacent to all even positions.

* In a three-coloring, give steps between colors signs $\pm1$ according
  to cyclic order. Their sum on a quadrilateral is zero, being even,
  divisible by three and of magnitude at most four. The row totals
  coincide. The cap forces zero, while the first row traverses an odd
  cycle twice. Four colors suffice by adjusting the checkerboard at two
  sites above the bottom cycle. See [Rings](Rings.lean),
  [Rotation](Rotation.lean) and [FourColors](FourColors.lean).
* For a set of at most $n$ vertices with $n\ge R$, delete at most $6m$
  edges incident to the bottom row and use the checkerboard above.
  For $n<R$ some row $h$ between $1$ and $R$ is missing. Use the
  checkerboard above it. Below it flip the checkerboard on
  $a_j<i\le a_j+M_j$, with $0\le a_j<M_j$ and
  $3a_j\le a_{j+1}\le3a_j+2$. This descends to the identified bottom
  row. Only the horizontal edge and the edge to $3i+2$ starting at
  $i=a_j$ or $i=a_j+M_j$ can fail.
* Set $p=0$ when $n<m$ and $p=L(n)+1$ otherwise, so $M_p>n$.
  Choose $a_p$ and scale by $3^{j-p}$, rounding down. Each selected site
  on rows $j\ge p$ forbids at most one $a_p$. Avoiding all of them leaves
  at most $4p$ deletions. See [CutPosition](CutPosition.lean),
  [Checkerboard](Checkerboard.lean) and [BlockBudget](BlockBudget.lean).

Take disjoint blocks starting at $m=3$ and advancing to $2\cdot2^m+1$.
For any $n$, the blocks with $2^m\le n$ contribute at most $12L(n)$ by
geometric growth. At most one further block has $m\le n$, costing at
most $8L(n)$. Every finite edge deletion leaves an intact block. See
[GeometricBudget](GeometricBudget.lean) and [Examples](Examples.lean).
