# How expensive can the cheapest potential minimum be in a broadcast game?

For every sufficiently large $n$ there is an undirected broadcast game with
$n$ players, one per non-root vertex, and strictly positive edge costs in
which **every global minimizer** $P$ of Rosenthal's potential satisfies

$$
\frac{\operatorname{cost}(P)}{\mathrm{OPT}}
\ge \frac{\log\log n}{768\log\log\log n}.
$$

The theorem is [`TruthMines.Results.BroadcastPotential.potentialOptimal_lower`](Solution.lean) (statement [`Claim.potentialOptimal_lower`](Statement.lean)).
It includes attainment, the Nash property and positivity of the denominator.
It uses the [ordinary game model](../../Core/GameTheory/ShapleyNetworkDesign.lean).
A player chooses any simple path to the common root. An edge of cost $c$
and load $f>0$ contributes $c/f$ to each user's payment, $c$ to social
cost, and $cH_f$ to the potential, where $H_f$ is the harmonic sum.

## The gap in the literature

[Kawase and Makino, TCS 482 (2013)](https://doi.org/10.1016/j.tcs.2013.02.031)
call the ratio using the cheapest potential minimum the *potential-optimal
price of stability*. Their [lower bound, Theorem 18 in the technical report](https://www.keisu.t.u-tokyo.ac.jp/data/2011/METR11-38.pdf)
is $\Omega(\sqrt{\log\log n})$ in the number of players. Their separate
$\Omega(\log |V|)$ bound allows many players per vertex. It does not give
the corresponding player-count bound.

[Huang and Yuan, §6](https://arxiv.org/abs/2612.04364) identify the gap
between that square-root lower bound and $O(\log\log n)$ for potential
minima in multicast games. [Mamageishvili, Theorem 1](https://arxiv.org/abs/2612.09624)
also gives the latter upper bound. Broadcast is a subclass. The construction
here leaves a factor of order $\log\log\log n$ in this comparison.

The ordinary price of stability takes the cheapest of **all** pure Nash
equilibria. [Bilò, Flammini and Moscardelli](https://doi.org/10.1016/j.geb.2014.09.010)
proved a constant upper bound for that ratio in broadcast games. The present
result quantifies the loss from insisting on global potential minimization.
The ordinary price of stability for general terminal pairs remains open.

## Why the population grows more slowly

In the dyadic construction of Kawase and Makino the detour estimate for
a missing level-$k$ shortcut allows only one unit of extra cost on top of
a cost of $2^{k-1}$. To ensure that unit dominates the potential of smaller
groups, they use group sizes $2^{2^{k^2}}$. Here the discount is **per unit
of distance**, and all the missing groups at one scale move together.
This leaves a gap proportional to $2^k$ even after accounting for overlaps.

Take the complete graph on $0,\ldots,2^m-1$ with root zero. A nonzero
vertex $x$ has level $k=\nu_2(x)$ and a link to $x-2^k$ at price
$u_k=2m+2-k$ per unit of length. Every other edge costs $2m+3$ per unit.
Put $M_k=2^{h(k+1)}$ players at each level-$k$ source, where

$$
h(k)=2^{3m}\big(16(2m+3)\big)^{k+1}.
$$

Any extra players go to the unique highest source, increasing its $M_k$.
The following steps refer to this game before separating the sources.

1. **Work down from the coarsest grid.** All players at a source follow
   the same route at a potential minimum, by [pairwise properness](Game.lean).
   If a route uses its link, its suffix follows the parent route. Suppose
   the sources on the $2^{k+1}$ grid already stay on that grid. Let $A$ be
   the level-$k$ sources omitting their links.
2. **Count shared edges once.** For $x\in A$, the function
   $t\mapsto(2^k-|t-x|)_+$ drops from $2^k$ to zero on the route.
   Only edges off the coarser grid costing at least $u_k+1$ per unit
   can contribute to its variation on that route. The tents have disjoint
   interiors, so the sum of their absolute changes on any edge is at most
   its length. Thus the union of the contributing edges has cost at least
   $|A|(u_k+1)2^k$. See [Geometry](Geometry.lean).
3. **Compare potentials.** Reroute all of $A$ using their links and the
   old parent routes. Each contributing edge drops from at least $M_k$
   users to at most $T_k=2^m 2^{h(k)}$ users, all from smaller levels.
   Each new link costs at most $u_k2^kH_{M_k}$ in additional potential.
   Every edge of the copied suffix already carries at least $M_k$ players,
   so adding the group increases its harmonic sum by at most one. Even
   charging the sum $W$ of all edge costs per group, [Estimates](Estimates.lean)
   gives

   $$
   (u_k+1)2^k(H_{M_k}-H_{T_k}) > u_k 2^k H_{M_k}+W.
   $$

   Consequently $A$ is empty. [Rerouting](Rerouting.lean) proves this
   comparison and the descending induction.
4. **Count levels and players.** Each level contributes $2^{m-1}$ in
   span at rate at least $m+1$, while consecutive unit edges suffice
   for the social optimum. [Cost](Cost.lean) gives a ratio at least $m/6$.
   [Population](Population.lean) chooses the last depth with
   $2^{m+h(m)}\le n$, then pads the highest group. This gives
   $\log\log n\le64m\log\log\log n$.
5. **Separate sources.** [Broadcast](Broadcast.lean) and [Transfer](Transfer.lean)
   put all but one player at each source on individual new leaves. The
   compulsory leaf edges have total cost at most the old optimum. Projection
   sends every new potential minimum to an old one, by comparison with the
   lifts of arbitrary old profiles. This costs a factor of at most two
   in the ratio.
