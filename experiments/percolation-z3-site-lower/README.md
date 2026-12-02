# Site percolation on the simple cubic lattice

**Theorem.** The critical probability for site percolation on the simple
cubic lattice satisfies $p_c^{\mathrm{site}}(\mathbb Z^3)>0.277874$.

This computation strengthens the finite geodesic-walk transfer criterion in
[Ashton's site lower bound](https://doi.org/10.5281/zenodo.23489793).
Ashton's length-17 calculation proves a bound of 0.275908 using disjoint
shortcuts. The extension below also counts intersecting shortcuts when their
union fits in a small group.

## Reproduce the certificate

Build with a C++20 compiler and GMP development headers. The commands use
sixteen worker threads for the main calculation.

```sh
g++ -std=c++20 -O3 -pthread -Wall -Wextra verify.cpp -lgmpxx -lgmp -o verify
./verify 17 3 277850 16 3 6
```

The arguments are walk length, largest number of internal shortcut sites,
probability in millionths, worker count, parent priority, and group size
limit. The run prints 6,454,283,451 reflection representatives,
861,083,848,998 extensions counted with their incoming types, and
`CONTRACTION`. The full extension count agrees with Ashton's walk count at
the same length. The matrix numerators and a comparison vector are in
[certificate.txt](certificate.txt). The integer proof tolerates other
positive comparison vectors when their row inequalities hold.

The shorter test `./verify 14 3 277000 4 3 6` exits with status 1 and prints
`NOT CERTIFIED`. An independent implementation reproduced the walk counts
and every integer matrix entry at lengths 4 through 9 at $p=0.277000$ and
at lengths 12 and 14 at $p=0.275908$. The length-17 enumeration uses the
verifier above. Its final integer row inequalities were checked independently.

## Transfer criterion

Each site of the nearest-neighbour graph on $\mathbb Z^3$ is independently
open with probability $p$. For a two-step nonbacktracking walk $(0,q,r)$,
delete $q,r$ and their neighbours, except the origin. Write $X_t$ for the
deleted set, where $t$ specifies the two directions of the walk. Let
$\theta_t$ be the probability that the origin belongs to an infinite open
component in the graph without $X_t$.

In that component, give each vertex at distance $j>0$ a parent at distance
$j-1$, using a strict priority on the parent directions and breaking any
remaining ties arbitrarily. The priority may depend on the vertex and its
distance. The resulting rooted tree is finitely branching, so an infinite
component gives an infinite tree path. Each prefix $W=(v_0,\ldots,v_L)$
avoids $X_t$ and is induced, since an edge joining nonconsecutive vertices
would shorten the path.

A shortcut is a route from $v_j$ to $v_i$ through $k$ distinct off-path
sites. It qualifies if $k+1<j-i$ or if $k+1=j-i$ and the direction of the
route's first site from $v_j$ has higher priority than that of $v_{j-1}$.
If it avoids $X_t$, its internal sites cannot all be open. In the length
tie, the first site would have distance $j-1$ and would be a preferred
parent. For $k=1$, put each qualifying off-path site into a set $F(W)$.
The implementation includes the shared neighbours of nonconsecutive
path vertices with a gap of at least three, and the preferred other corner
of each two-step turn. For $k=2,3$, select qualifying sets of internal sites
that avoid $X_t$, $W$ and $F(W)$.

Let $Y$ be $X_t$ together with the first $L$ vertices of $W$ and all their
neighbours, with $v_L$ retained. The infinite tree path beyond $v_L$ stays
outside $Y$, since it is induced. The three events implied by this choice
of prefix are

- the first $L$ vertices are open and the sites of $F(W)\setminus X_t$
  are closed;
- none of the selected shortcuts has all its internal sites open;
- $v_L$ belongs to an infinite open component outside $Y$.

The first event depends on sites disjoint from the other two. For the last
event this uses the fact that each site in $F(W)$ is adjacent to a vertex
preceding $v_L$. The second event is decreasing and the third increasing,
so their intersection has probability at most the product of their
probabilities by Harris's inequality. The third event has probability at
most $\theta_{t'}$, where $t'$ reads the final two steps of $W$ backwards
from $v_L$. The two predecessor neighbourhoods defining $X_{t'}+v_L$ are
contained in $Y$.

The selected shortcut sets are placed in disjoint groups of sites. For a
group $G$, let $Q_G(p)$ be the probability that its open set contains none
of the assigned shortcut sets. Independence across the groups gives
$$
w_t(W;p)=p^L(1-p)^{|F(W)\setminus X_t|}\prod_G Q_G(p).
$$
The sum of these weights over all admissible $W$ with successor type $t'$
defines $M_{tt'}(p)$. Taking a union bound over prefixes gives
$\theta\le M(p)\theta$. If a positive vector $v$ satisfies
$M(p)v<v$, comparison with the largest entry of $\theta_t/v_t$ gives
$\theta=0$. Every infinite open component at the origin in the full
lattice has an induced ray from the origin by the same tree argument.
After its first two steps its tail avoids a translate of $X_t$ for some
$t$, so a finite union bound also rules out full-lattice percolation.
All weights are polynomials in $p$, hence strict contraction persists on
a neighbourhood of the certified $p$.

The computation uses $p_0=0.277850$. For $p\ge p_0$, the closed-site factor
and each $Q_G$ are nonincreasing in $p$, since forbidding a fully open
shortcut is a decreasing event. For the same walk and groups this gives
$w_t(W;p)\le(p/p_0)^L w_t(W;p_0)$. Multiplying the upper matrix from the
run by $(277874/277850)^{17}$ still gives a strict row inequality with its
stored comparison vector. The largest ratio before multiplication is
$955037103199241065228453249/956480507111199988221214720$. The final
comparison can be checked with integers.

```python
assert (
    955037103199241065228453249 * 277874**17
    < 956480507111199988221214720 * 277850**17
)
```

## Enumeration and arithmetic

Use incoming types given by the ordered pair of backwards axes. Their nine
classes have two directions for a straight pair and four sign combinations
for a turn. The percolation probabilities agree within each class by
coordinate reflections. Choose the representative of each walk under
reflections by requiring its first step on each used axis to be positive.
For each representative, sum its weights over all compatible incoming
types in each class and multiply by $2^a$, where $a$ is the number of axes
it uses. Dividing each row by its incoming class size averages the original
inequalities. A reflected walk may use the reflected groups of its
representative. The choice of reflection on unused axes merely permutes
the incoming types being summed, even if the selected groups use those
axes.

The priority in mode 3 prefers a parent closer to the root in Euclidean
distance, then a smaller coordinate axis index. A parent direction with
sign $s$ on coordinate axis $i$ is ranked by $3s(v_j)_i+i$.
This ranking commutes with sign reflections. Mode 0 compares only the
axes. The solver enumerates candidates in path order, trying two-site
sets before three-site sets and omitting sites that are part of the final
walk or forced closed. For a fixed incoming type, it first uses candidates
outside the union of all predecessor neighbourhoods. It then considers
the other candidates that avoid the actual incoming neighbourhood. A
candidate starts a new group if it touches none, or extends a single
group if the resulting size is within the limit. Candidates touching
two or more groups may be dropped. Each accepted set imposes a necessary
condition, so dropping candidates gives an upper bound independently of
the greedy order.

For each group with $n\le6$ sites, the program enumerates subsets in a
64-bit mask and removes every superset of a selected shortcut. The sum of
the probabilities of the remaining subsets gives $Q_G(p)$. The elementary
weights $p^k(1-p)^{n-k}$ and the prefactors $p^L(1-p)^f$ are rounded up on
the grid $2^{-60}\mathbb Z$ using integer arithmetic. Products are rounded
up on the same grid. The displayed matrix lists integer numerators before
division by $2^{60}$ and the respective row's class size. Floating point
arithmetic proposes the positive comparison vector, while the verdict
uses only strict integer inequalities.

For the supported $L\le20$, a walk is inside coordinate range $[-20,20]$.
Shortcut probes and neighbourhood lookups stay inside the integer lattice
encoding of width 53. Each group contributes at most one except for
upward rounding in its elementary weights, which is capped at one. The
rounded numerator of a matrix entry is bounded by
$30\cdot 6\cdot 5^{L-1}\cdot 2^{60}<2^{112}$, and row-vector products
are evaluated with GMP integers.
