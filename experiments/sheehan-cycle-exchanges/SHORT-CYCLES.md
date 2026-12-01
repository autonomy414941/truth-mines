# Short cycles and Hamiltonian exchanges

For a specified Hamiltonian cycle $C$, the size of an exchange to another
Hamiltonian cycle $H$ is the number of edges in $H\setminus C$. The girth of
a simple 4-regular graph does not give an upper bound on this number, even
when the graph has a unique short cycle and decomposes into two Hamiltonian
cycles. The first construction below preserves prescribed short cycles.
The second gives a linear lower bound on exchanges from a specified
Hamiltonian cycle in a graph with exactly one triangle.

## Prescribing the short cycles

**Theorem.** Let $C$ be a cycle on $n$ vertices, and let $F$ be a set of
chords of $C$ that forms a linear forest (a disjoint union of paths). Let
$L\ge 3$. If $n-|F|\ge 10$ and $n>3^L-1+|F|$, there is a Hamiltonian
cycle $D$ disjoint in edges from $C$ and containing $F$ such that every
simple cycle of length at most $L$ in $C\cup D$ is contained in
$C\cup F$.

**Proof.** Partition the vertices into the paths of $F$, with singleton
paths for isolated vertices. There are $r=n-|F|$ paths. Orient each path
arbitrarily, fixing its entry and exit vertices. Join two distinct paths in
an auxiliary graph when the edges from the exit of each path to the entry of the other
are both outside $C$. For each path, at most two other paths are excluded by its
exit and at most two by its entry, because each vertex has two neighbors in
$C$. The auxiliary graph has minimum degree at least $r-5\ge r/2$.
Traverse a Hamiltonian cycle of the auxiliary graph in cyclic order,
using the chosen orientations, to obtain a Hamiltonian $D$ that
contains $F$ and avoids $C$. The auxiliary Hamiltonian cycle exists by
[Dirac's theorem](https://doi.org/10.1112/plms/s3-2.1.69).

Among all such $D$, choose one minimizing lexicographically the counts of
cycles of lengths $3,\ldots,L$ outside $C\cup F$. Write $G=C\cup D$.
Suppose $\ell\le L$ is the shortest length of a cycle outside $C\cup F$.
Orient $D$, and choose an edge $ab\in D\setminus F$ of such an
$\ell$-cycle, pointing from $a$ to $b$ along $D$. In $G-ab$, the balls
of radius $\ell-1$ about $a$ and about $b$ each have at most
$1+3+\cdots+3^{\ell-1}=(3^\ell-1)/2$ vertices. Both roots have degree three,
and each later vertex has at most three new neighbors.

Choose a directed edge $cd\in D\setminus F$ with $c$ outside the ball
about $a$ and $d$ outside the ball about $b$. Each vertex excludes one
edge of $D$ as a tail and one as a head, so the two tests and membership in
$F$ exclude at most $3^\ell-1+|F|<n$ edges in total. All four endpoints
are distinct. In particular, $b$ lies in the ball about $a$ and $a$
lies in the ball about $b$, via the rest of the chosen cycle. Replace
$ab,cd$ with $ac,bd$. This reverses the segment of $D$ from $b$ to
$c$, yielding another Hamiltonian cycle. The distance tests ensure that
both inserted edges are absent in $G$, and the switch preserves $F$.

A cycle using exactly one inserted edge needs a path of length at least
$\ell$ in the old graph with the two deleted edges removed. For a cycle
using both inserted edges, the two remaining paths pair either $a,b$ and
$c,d$, or $a,d$ and $b,c$. In the first pairing, each path has length at
least $\ell-1$, because restoring its deleted edge would complete a cycle
outside $C\cup F$. In the second pairing, each path also has length at
least $\ell-1$. In $G-ab$ the edge $cd$ gives
$d(a,d)\ge d(a,c)-1$ and $d(b,c)\ge d(b,d)-1$. Thus no cycle of length at
most $\ell$ is created. At least the chosen $\ell$-cycle is destroyed,
contradicting lexicographic minimality. $\square$

**Corollary.** Fix $k\ge 2$, $3\le g\le 2k$ and $n>9^k$. There is a
simple 4-regular graph on $n$ vertices of girth $g$, with exactly one
simple cycle of length at most $2k$, and a specified Hamiltonian cycle
from which every alternate requires an exchange of size at least $k+1$.
The graph decomposes into two Hamiltonian cycles.

Apply the theorem to the cyclic order $0,1,\ldots,n-1$, with $L=2k$
and $F=\{\{0,g-1\}\}$. The three cycles in $C\cup F$ have lengths
$g,n-g+2,n$, so only the first can have length at most $2k$. If a
Hamiltonian cycle $H$ differs from $C$ in at most $k$ inserted edges,
the symmetric difference $H\mathbin{\triangle}C$ has at most $2k$ edges
and all its degrees are even. Decompose it into simple cycles. Each has
length at most $2k$, so $H$ is contained in $C\cup F$. The only
Hamiltonian cycle in $C\cup F$ is $C$. The other cycle in the Hamiltonian
decomposition gives an alternate of exchange size $n$. $\square$

More generally, the same symmetric-difference argument puts all exchanges
of size at most $\lfloor L/2\rfloor$ inside the prescribed $C\cup F$.
Thus a fixed set of prescribed chords can force an exchange of bounded size
for all sufficiently large completions only if those chords already give
an alternate. The bound on $n$ leaves the order-22 search open.

## Linear exchange distance with exactly one triangle

**Theorem.** For every $m\ge 9$ there is a simple 4-regular graph on
$2m$ vertices with exactly one triangle and a decomposition into two
Hamiltonian cycles $C,D$. The minimum number of edges outside $C$ in an
alternate is $\lceil(m-1)/4\rceil$. In particular it is exactly one eighth
of the number of vertices when $m$ is divisible by four.

**Construction.** Use vertices $L_i,R_i$ indexed modulo $m$.
The edges of $C$ are $L_iR_{i-1}$ and $L_iR_i$. Start a second
cycle with edges $L_iR_{i+3}$ and $L_iR_{i+4}$, tracing it in the
order $L_i,R_{i+4},L_{i+1}$. In this second cycle replace the three edges
$L_0R_4,L_1R_5,L_3R_6$ by $L_0L_1,R_4R_6,L_3R_5$.
The cuts leave paths with successive endpoint pairs
$(R_4,L_1)$, $(R_5,R_6)$ and $(L_3,L_0)$. The three new edges join
the paths cyclically to form $D$. All edges in $D$ are outside $C$.

A triangle must contain $L_0L_1$ or $R_4R_6$, since all other edges
run between the two parts. The common neighbors of $L_0,L_1$ consist of
$R_0$ alone. The original cross-neighbor sets of $R_4,R_6$ were
$\{L_0,L_1,L_4,L_5\}$ and $\{L_2,L_3,L_6,L_7\}$, disjoint,
and only edges to $R_5$ are added between the two parts. Thus the only
triangle is $L_0L_1R_0$.

**Lower bound.** Let $H\ne C$ be Hamiltonian and let $k=|H\setminus C|$.
In the symmetric difference, color the $k$ deleted edges red and the
$k$ added edges blue. The red and blue degrees agree at each vertex.
Summing over the left part shows that $H$ uses both same-part edges or
neither: the number of blue incidences on the left is $k$ plus the
number of left-left blue edges minus the number of right-right blue
edges. Orient red edges from right to left and cross-part blue edges from
left to right. Their forward index advances are respectively $0,1$ and
$2,3,4$, interpreted as integers before taking residues modulo $m$.

If the two same-part edges are present, temporarily remove them. The
remaining directed edges decompose into cycles and two paths from
$R_4,R_6$ to $L_0,L_1$. At each of the two sources one more edge
leaves than enters, at each sink one more enters than leaves, and all
other vertices are balanced. The sum of the path advances is at least
$2m-9$, since each path wraps and the total sink index minus the total
source index is $0+1-4-6=-9$. The total advance on all directed edges
is at most $k+4(k-2)=5k-8$. Consequently $k\ge(2m-1)/5$, which
implies the desired bound.

If neither edge is present, the directed difference is balanced. Every
directed cycle has positive advance divisible by $m$, since it contains
a blue edge. If the total advance is at least $2m$, then $5k\ge2m$,
which also suffices.
Otherwise the total advance is exactly $m$, and the difference is one
alternating cycle. Its red edges occur in the same cyclic order as on
$C$ because the successive left indices strictly increase and wind just
once. Number the red cuts in that order. Let gap $j$ be the surviving
path of $C$ from cut $j$ to cut $j+1$, with indices taken modulo
$k$. A cut of offset $-1$ is just before its left vertex along $C$.
A cut of offset $0$ is just after its left vertex. The blue edge from
the left end of cut $j$ to the right end of cut $j+1$ therefore joins a
gap in $\{j-1,j\}$ to a gap in $\{j,j+1\}$. At any cut of offset $-1$,
the blue edge departing its left end starts in the following gap, and
the blue edge arriving at its right end ends in the preceding gap.
Thus no blue edge passes the boundary at that cut. If there are two or
more such boundaries, the gaps between successive boundaries give
disjoint nonempty parts of $H$, contradicting connectivity. There is
at most one cut of offset $-1$, so the total advance is at most $4k+1$.
This gives $k\ge\lceil(m-1)/4\rceil$.

**Equality.** Set $k=\lceil(m-1)/4\rceil$. For $m\ge9$ we have
$3k\le m-1\le4k$. If $k=2$, then $m=9$, and otherwise
$m\ge4k-2\ge3k+1$. Choose $b_0,\ldots,b_{k-1}\in\{3,4\}$ with
sum $m-1$, and take $r_0=-1$ and $r_j=0$ for $1\le j<k$.
Choose $i_0$ modulo $m$ and define cyclic indices by
$i_{j+1}=i_j+b_j-r_{j+1}$. The positive advances sum to $m$, so
the cut indices $i_j$ are distinct and occur in order along $C$.
Remove $L_{i_j}R_{i_j+r_j}$ and add $L_{i_j}R_{i_j+b_j}$ for each $j$.
Each new right endpoint is the right endpoint of the following deleted
edge, so all degrees stay two.

All added edges are present for some choice of $i_0$. Each of the
three missing shift-three or shift-four edges forbids at most $k$
translations, and $3k<m$. After contracting the gaps, the new edges
join gap $0$ to gap $1$, gap $k-2$ to gap $k-1$, and gap $j-1$
to gap $j+1$ for $1\le j\le k-2$. This connects both parity chains
and hence all gaps, giving a Hamiltonian cycle. $\square$

## Reproduce

The constructor starts from a seeded shuffle containing the prescribed
chord. It finds an undesired short cycle using bounded breadth-first search
with one edge removed and applies the switch. A separate depth-first search
checks every simple cycle of length at most the requested limit in the
resulting graph.

```sh
python3 -B experiments/sheehan-cycle-exchanges/short_cycle_completion.py
```

The completion examples cover girths three and four at order 82 with
$L=4$ and at order 730 with $L=6$. The program checks the Hamiltonian
decomposition and that the planted cycle is the only short cycle in each
example. For the linear construction it independently checks all chord
subsets smaller than the claimed bound for $9\le m\le 12\$, and verifies
the equality witnesses over all residue classes modulo four and at larger
orders.

## Prior work

The distant-edge switch follows the high-girth construction of
Alon, Butler, Graham, and Rajkumar. Their Lemma 3.3 uses it for the union
of two Hamiltonian paths, and Proposition 3.5 discusses high-girth unions
of two Hamiltonian cycles.
[Permutations resilient to deletions, §3](https://web.math.princeton.edu/~nalon/PDFS/permres2.pdf#page=6)

Blair also gives a protected-edge switch when the protected edges create
no cycles below the girth target. The completion theorem keeps even those
short cycles that are entirely protected. It initializes the second cycle
via Dirac's theorem and uses a distance test on just two pairs of endpoints.
[Blair, protected-edge switch](https://github.com/derekblair/math-proofs/blob/1a634b07d95de02be416d2df108a771004b38bf6/research/reports/quartic-total-domination/TOTAL-VS-CLOSED.md#preserving-hamilton-cycles-while-increasing-girth)

The linear construction adapts Blair's bipartite example and signed
winding argument. Blair obtains exact distance $\lfloor m/2\rfloor$ on
$2m$ vertices in a bipartite 4-regular graph. Here a three-edge switch
introduces a unique triangle, and the path case of the winding argument
handles exchanges using the two new same-part edges.
[Blair, sharp switch radii](https://github.com/derekblair/math-proofs/blob/8fc94565616f5f37c4bd3a88cd3a6120bc76433f/research/reports/sheehan-bicirc-switch-radius/README.md)
