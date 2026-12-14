# A rational upper bound for cubic bond percolation

For independent nearest-neighbour bond percolation on the simple cubic lattice,
the exact calculation below proves
$$
p_c(\mathbb Z^3)\ \le\ (589317/1000000)^2
  = 0.347294526489 < 2\sin(\pi/18).
$$

[Yu and Wierman](https://doi.org/10.1017/jpr.2020.111) compared the cubic
and triangular thresholds by a growth process and gave the bound $0.347297$.
The strict comparison with the triangular lattice already follows from
[Martineau and Severo, Corollary 2.2](https://arxiv.org/html/1803.09686).
[Gomes, Pereira and Sanchis, Proposition 9](https://arxiv.org/html/2106.10388v2#S3)
give its critical probability as an upper bound for the cubic lattice.
We give an explicit rational upper bound below that value. The local
partition comparison and exploration use the covering-coupling approach
of [Martineau, Poudevigne–Auboiron and Rax, Section 6](https://arxiv.org/html/2504.02427v3#S6).

## Reproduce

With Python 3.10 or later, run the following commands from this directory.

```sh
python3 -E -B -O verify.py 589317000 589318552 1000000000
python3 -E -B -O verify.py 589316000 589318552 1000000000
```

The first command prints `CERTIFIED` for 13,203 boundary partitions. The
second prints `REFUTED` and exits with status 1. It detects an increasing
event whose probability is smaller in the augmented cell law than in the
reference law. This failure concerns the proposed coupling at that parameter.

## Cells in the base and cover

Let the triangular lattice have vertex set `Z²` and edge directions
`(1,0), (0,1), (1,1)` and their negatives. The map
$\pi(x,y,z)=(x+z,y+z)$ from $\mathbb Z^3$ is a graph covering because the six
signed coordinate steps project bijectively to those six directions at every
vertex. A circuit around an elementary triangle lifts to a length-three
walk with net displacement $\pm(1,1,-1)$.

Partition the base vertices into translates of the triangle
`{(0,0),(1,0),(1,1)}` by vectors `(x,y)` with `x+y=0 mod 3`. Those three
vertices represent the three residues of `x+y`, so the translates are disjoint
and cover the lattice. Split every edge between triangles at its midpoint in
both graphs. A cell consists of its three interior vertices, its three
internal edges and its twelve half-edges to boundary midpoints, four per
interior vertex. Midpoints can belong to two cells. Edges belong to just one,
so the sets of physical edges above different cells are disjoint.

Give each split half-edge probability $r$ and each internal edge probability
$p=r^2$ in the cover. Opening an original edge exactly when both of its halves
are open gives independent bond percolation at $p$. The reference base law
uses $R$ and $R^2$ in the same way. With $R=589318552/10^9$ and
$r=589317/10^6$, the checker evaluates $q(u)=u^3-3u+1$ and verifies
$q(R^2)<0<q(r^2)$ exactly. The cubic
polynomial decreases on $(0,1)$ and its root there is $2\sin(\pi/18)$,
the [triangular bond threshold](https://doi.org/10.2307/1426685).
Thus the reference process is supercritical and $r^2$ lies strictly
below that threshold.

## The augmented cell law

The first boundary midpoint used to enter a cell is terminal 0. Call its
interior neighbour 0 as well, with other interior vertices 1 and 2. Number
the other terminals arbitrarily within their groups of four. Take the
ordinary independent edge statuses in the cell with probabilities $r,p$ as
above. Construct a random partition of the terminals by ordinary
connectivity and the following extra connections.

If the entry half-edge is open and the interior vertex 0 is connected by
ordinary edges to both other interior vertices, the ordinary core has one
component. Its exploration tree uses two edges. Read the ordinary edges
$01,02$ first. When both are open, the tree has edges $01,02$ and the two
spare walks visit interior labels $(2,0,1)$ and $(1,0,2)$, respectively.
For each walk, read independent $p$ coins, stop at the first failure and
retain the prefix visited. The first step of each walk is across a lift
of $12$ from the opposite end to its first listed vertex.

When just $0i$ is open among $01,02$, the tree exists if $ij$ is open, where
$\{i,j\}=\{1,2\}$. Use one spare walk $(0,i,j)$, crossing a spare lift of the
failed $0j$ edge from $j$ on its first step. The third ordinary edge in the
two-open case has no effect on connectivity. A failed entry or a disconnected
ordinary core leaves the ordinary boundary partition unchanged.

For each interior label $v$ visited by a spare walk, offer one independent
half-edge of probability $r$ to each of its nonentry terminals for that
visit. A success joins the terminal to the group containing the entry.
The effective half-edge probability for a nonentry terminal at a label
visited $k$ times is $1-(1-r)^{1+k}$. Conditional on the spare prefixes,
these effective statuses are independent, and the entry is open.

### Realizing the extra connections in the cover

From a reached lift of terminal 0 read its unique half-edge in the cell.
If it is open, read $01,02$ from the reached lift of interior vertex 0 to
their two distinct neighbours and, if just one is open, read $ij$ from the
reached lift of $i$. If this reaches all three labels, their physical
representatives form a length-two path on the lift of the internal
triangle. The internal triangle lifts to a disjoint union of infinite
lines. Indeed, each lift has degree two in this subgraph, and going around
the triangle once translates by a nonzero vector of infinite order.
Consequently the two exterior arms of the path are disjoint and avoid
its two edges.

If both $01,02$ were open, neither arm has been read. If only $0i$ was open,
the arm from interior vertex 0 has just failed. The other arm starts at
$j$ with the lift of $j0$ distinct from the failed lift of $0j$ and is
fresh. In each case the spare walks above are the first three steps on
the indicated fresh arms. Every successful prefix is joined physically
to the entry by open edges. Each step lands on a lift distinct from all
earlier interior representatives. Its half-edges are distinct from the
ordinary ones, from the entry half-edge, from one another, and from
edges in every other cell. They are also fresh, since the cell is being
entered for the first time. Test the spare half-edges before returning
to ordinary exploration. For each newly reached terminal retain one
of the resulting physical lifts as its representative.

The ordinary part can be implemented with deferred decisions. Store a
representative for each reached projected vertex or midpoint. In an
exposed cell, test each unread ordinary edge when it first has a reached
endpoint and an unreached endpoint. Read the physical edge leaving the
stored representative of the reached endpoint. If it is open, assign
the endpoint of its lift to the new projected vertex. A closed status
is kept closed, even if the other endpoint is later reached by a
different path. An unread edge with both ends reached can be skipped
because it enlarges no reached set. If a projected vertex already has a
representative, keep it. Its known connection to the physical root
suffices for all future exploration.

Each ordinary test uses a physical edge with its own projected edge label,
apart from the fresh spare tests just described. An ordinary test in a
cell with spare walks can only read an unread half-edge from its ordinary
interior representative, since the three interior vertices are already
reached. In particular such a test never reuses a spare half-edge. Each
test chooses an identity using the history of revealed statuses and
independent coins, so it has the required conditional Bernoulli law.
Equivalently the ordinary and
spare variables can be sampled as a fresh independent array in each cell,
revealing only the entries used by this exploration. The ordinary
reachability closure from the reached terminals is the same as the
closure calculated from the whole array. When the spare walks are used,
their successes can be added before taking ordinary closure because the
connected core already has its ordinary representatives. This keeps
every projected vertex reached by the augmented exploration connected
to the physical root at one of its lifts.

## Comparison and infinite exploration

Order partitions by refinement, with coarser partitions above finer
ones. The verifier routes the probability excess of the reference law
at each state to the states with excess augmented probability. The
state-to-state arcs only coarsen. Both distributions use denominator
$d^{52}$, where $d$ is the common denominator of $r,R$. The ordinary core
uses denominator $d^6$ and the twelve half-edges use $d^{12}$. The
augmentation correction uses $d$ for the entry half-edge, $d^6$ for
the ordinary core, $d^{12}$ for the two walks (including an unused walk
if necessary), and $d^{33}$ for the eleven nonentry half-edges, allowing
up to three copies each. Adding the ordinary mass and the correction
gives the augmented law. The correction replaces ordinary nonentry
statuses by the effective ones, conditional on the walk prefixes.

The arcs reverse two types of splitting steps. The first removes one
terminal into a singleton. The second splits a block along the groups
of terminals incident to the three interior vertices. Both steps
preserve realizability, and the first also handles a split into one
singleton and one remaining block. Any refinement in the support can
be obtained by first removing terminals that are singletons in the finer
partition and then splitting its remaining groups. Indeed no two
nontrivial blocks of an ordinary cell can use the same interior vertex.
There are at most three interior vertices, so each split into two
nontrivial blocks separates at least one interior vertex from the others.
Routing the full excess and pairing remaining mass at each state gives
a coupling in which every reference partition refines its augmented
partition, by decomposition of the flow into directed paths. Even a
subset of the valid arcs suffices for the positive certificate.

Start from a fixed boundary midpoint and one of its lifts. At each step
first close the reached sets under the partitions of exposed cells.
Among unexposed cells touching the augmented reached set, pick one
using a fixed enumeration with finite initial segments and choose an
already reached terminal in that cell as its first entry. Expose the
pair of cell partitions using the finite coupling in the appropriate
labelling. The reference marginal is the same ordinary law independently
of the first entry. Each cell is exposed once, and the choice uses only
past explored cells. Equivalently the reference partitions can all be
drawn independently in advance, with the corresponding augmented law
sampled conditionally at the time of exposure. The choices and closure
of the augmented reached set are determined by its own reached sets
and partitions. Therefore its marginal exploration is exactly the
one realized in the cover above.

At all steps the reference reached set is contained in the augmented
one. The schedule is fair to each eligible cell, and the closures on
already exposed cells use every new reference terminal. Induction along
a finite reference path shows that it is eventually explored. Thus an
infinite reference cluster gives infinitely many reached projected
vertices and hence infinitely many physical vertices in the root
cluster. An endpoint of the chosen midpoint’s edge in the triangular
lattice has positive probability of belonging to an infinite cluster.
This probability is still positive when the edge is forced open, by
monotonicity. On that event its two half-edges are open in the subdivided
graph, which puts the midpoint in an infinite cluster. The comparison
therefore gives positive probability of percolation at $p$ and proves
the bound.
