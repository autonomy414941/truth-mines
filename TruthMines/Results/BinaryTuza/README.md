# An integral 8/3 bound for weighted binary geometries

[Solution.lean](Solution.lean) proves `TruthMines.Results.BinaryTuza.weighted_tuza` (statement [`Claim.weighted_tuza`](Statement.lean)).

Let $E$ be any subset of the nonzero vectors in $\mathbf F_2^n$ containing
no copy of the seven nonzero vectors in a three-dimensional subspace.
Let $w:E\to\mathbf Z_{\ge0}$ be arbitrary. A triangle is a three-element
subset summing to zero. Write $\nu_w$ for the largest size of a multiset
of triangles using each point $x$ at most $w(x)$ times and $\tau_w$ for
the minimum weight of a set meeting all triangles. Then

$$3\tau_w \le 8\nu_w.$$

## Problem and comparison

Nomoto and van der Pol proposed $\tau\le 2\nu$ for simple binary geometries
without a Fano restriction. They give Haxell's $66/23$ bound in this
setting and prove factor two for cographic matroids. See
[Tuza's Conjecture for Binary Geometries](https://arxiv.org/abs/2112.06385),
Conjecture 2, Theorems 3 and 4, and §2.4 for weights
([journal version](https://doi.org/10.1137/22M1511229)).
The new bound improves $66/23$ for unit weights and also permits arbitrary
parallel classes. The conjectured factor two remains open in general.

The distinction between the binary and graphic settings matters.
[Vuong](https://arxiv.org/abs/2612.12882) proves $8/3$ for simple graphs.
[Shi's working paper](https://github.com/shiruilin2026/tuza-conjecture/blob/1a37944d654785dbfb68e5c51976d264e706f6dd/Tuza_Exchanges.tex)
reports a stronger simple-graph bound of $3462/1411$. We use the idea of
optimizing disjoint singles and books, and repairing a cut at singles,
from that paper and the earlier notes it credits. We make no claim to a
simple-graph record. Neither graph result is used as a premise.
For the weighted graph model see also
[Chapuy et al.](https://arxiv.org/abs/1012.0372). The bound here compares
two **integral** optima.

## Proof

Replace each point by $w(x)$ distinct indices carrying its column. A line
is a triple of indices whose columns sum to zero. Projection sends
disjoint lines to a feasible integral packing. From a cover of indices
take the points all of whose copies were paid. This costs at most the
size of the cover and hits every triangle, since otherwise we could
pick three unpaid copies. This includes weight zero. Both projections
are proved in [Solution.lean](Solution.lean).

A single is one line. A book consists of two lines sharing exactly one
index, the spine. Its other four indices are its spokes. All pieces in
a family have disjoint supports. A family of $p$ pieces gives $p$
disjoint lines by taking one page per book. Put $D=4s+5a$ for a family
with $s$ singles and $a$ books.

### First cover

Maximize $D$. Take all singles and spines. Every surviving line uses two
spokes of one book, or else dropping at most three pages and inserting
the line would improve $D$. A copy of the spine outside this cover is
impossible. It would split the book into two disjoint lines at the cost
of at most one more dropped page.

Write the two pairs of spoke columns as $x,x+b$ and $y,y+b$, with spine
$b$. The two possible transverse sums are $x+y$ and $x+y+b$. If one is
a nonzero column different from $b$ and occurs in the geometry, the
other cannot occur, by the Fano exclusion. Call the former the closing
column. Each of the two opposite transverse pairs sums to this column.

Pay all remaining copies of the closing columns. One copy per column
can be charged to the book it closes. Two remaining copies must both
lie on a second book. Otherwise they would split the first book into two
lines worth eight at a cost of at most seven. The second book has
parallel spokes, so has no proper closing and holds at most two copies of
the column. Two distinct doubled columns cannot use the same second book.
The three books would give four disjoint lines worth sixteen in place of
fifteen. Thus the number of copies paid is at most $a$. The cover costs
at most $3s+2a=7p-D$. See [Deterministic.lean](Deterministic.lean) and
[Counting.lean](Counting.lean).

### Second cover

Independently maximize $5s+7a$. For each unused closing index, reserve it
for one book it closes. No book can claim two such indices, since it
would split into two lines. Each enlarged book can avoid any one of its
six indices by retaining an ordinary or transverse page. Pay the spines
of the other books unconditionally.

A line avoiding these compulsory spines and containing an unused index
must have exactly one unused index and meet a single. Otherwise we could
insert it by dropping at most two pages, or attach it to a single.
The same-book case uses the reservation of all unused closings and the
absence of the seventh point. Call such a line a contact.

At a single form the bipartite graph joining its three indices to the
unused tips of their contacts. A matching of size three would give three
disjoint contacts with partners outside the single. A repeated partner
would give a line with two unused tips on the third index of the single.
A partner inside the single would make a tip parallel to the third
index and yield the same obstruction. Remove the single and install the
contacts. Each partner piece gains at least two per contact, even for
repeated hits. In particular a book hit twice can keep a page avoiding
one hit and, if necessary, attach that page to the other contact.
The total gain of six exceeds the cost of five. Thus Hall's theorem
gives at most two choices of indices or tips meeting every contact at
the single. See [Attachments.lean](Attachments.lean) and
[Repairs.lean](Repairs.lean).

Take a uniformly random linear functional. Pay all used indices with
value zero, including reserved ones, and the compulsory spines. At each
single pay its chosen indices of value one and its chosen tips of value
zero. Every line has a zero. A missed line would therefore be a contact
with two ones and a zero tip, which the choices cover. Each specified
value occurs half of the time on a nonzero column. Twice the expected
cost is at most $5s+6a=p+D$ by [CutCover.lean](CutCover.lean).

### Comparison

Write $P$ for the larger of the two family sizes, and $T$ for the
smaller cover size. The first family's score $D_1$ is at least the
second family's $D_2$. Hence
$3T\le(7P-D_1)+(P+D_2)\le8P$.
[Integral.lean](Integral.lean) makes both choices explicitly.
