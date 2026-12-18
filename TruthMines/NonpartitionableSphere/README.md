# Nonpartitionable simplicial spheres

Yirong Yang asks whether there is a nonpartitionable simplicial sphere
in [*Solving puzzles of shellable simplicial spheres*, AMS Spring Central
Sectional Meeting 2025, slide “What's next?”](https://jeremymartinmath.github.io/AMS2025Spring/AMSCentralYirongYang.pdf#page=34).

**Yes.** In fact the deficit in interval top sizes can be arbitrarily
large. For each integer $k\ge 0$, there is a simplicial sphere of rank
$R$ such that every partition of its face poset into Boolean intervals
has some upper endpoint $u$ with

$$|u|+k<R.$$

The rank is the number of vertices of a facet, one more than the
dimension. At $k=0$ the inequality rules out a partition with facets
as upper endpoints.

## Precisely what is checked

[`exists_sphere_obstruction`](Counterexample.lean) gives a finite pure
constructible complex $B$ of rank $R+1$. Each ridge is in at most two
facets and at least one ridge is in exactly one. The complex
[`boundary B R`](Boundary.lean) consists of all subfaces of the
ridges with exactly one incident facet. Lean proves this boundary is
pure of rank $R>0$, proves it is nonpartitionable in the usual
facet-top sense, and proves both existence of unrestricted interval
partitions and the displayed bound on every such partition.

The topological interpretation uses
[Frohmader, Section 2 and Theorem 2.4](https://pi.math.cornell.edu/~froh/sesquiconstructible.pdf#page=2),
citing Björner, *Topological Methods*, Theorem 11.4. A constructible
complex with at most two facets per ridge is a ball or a sphere.
The degree-one ridge excludes a sphere. The boundary just defined
is thus a simplicial sphere of dimension $R-1$. These standard
topological facts are external. Constructibility is certified for
the filling ball. No constructibility assertion for the sphere is needed.

## How to force a deficit on a sphere

Start with the [nonpartitionable constructible ball](../NonpartitionableBall/README.md)
$K$ of rank $d+1$ and let $m$ be its number of faces, including the empty
face. Take the join of $n+1$ copies of $K$. Write faces as rows, one
per factor. The join is constructible, and a facet is a tuple of
facets. Deleting a vertex from one row of a facet gives a ridge, and
every ridge arises this way. The other rows are already maximal, so
the number of completions is exactly the number for the deficient
row. See [Rows](Rows.lean) and [Ridges](Ridges.lean).

A partition of the boundary need not give a partition of the entire
ball. Instead, choose a degree-one ridge $a$ of $K$ and fix the first
row to $a$. The boundary contains the **whole slice** $a\times K^n$
in row coordinates. Indeed, completing the other rows to arbitrary
facets gives a ridge with a unique completion. This also supplies
a degree-one ridge of the join. See [Boundary](Boundary.lean).

Intersect a boundary partition with this slice. An interval meets it
precisely when its first-row endpoints enclose $a$. For each such
interval drop that row. The resulting intervals partition $K^n$,
since distinct intervals cannot cover the same lifted face.
The original upper endpoint has at most $d+1$ more vertices than
the projected upper endpoint. See [Intervals](Intervals.lean).

Lift the projected intervals $[s,t]$ to Stanley spaces with base
$x^s$ and free variables $t$. By the [power bound](../StanleyDeficit/Power.lean)
some projected top has size at most $n(d+1)-\lceil n/m\rceil$.
The corresponding boundary top therefore satisfies

$$|u|\le (n+1)(d+1)-\lceil n/m\rceil
=R+1-\lceil n/m\rceil.$$

This is [`sphere_bound`](Bound.lean). Fixing the ridge costs at most
one unit of the deficit, regardless of the number of copies. Taking
$n=m(k+2)$ gives the claim.
