# A negative total weight on a triangulated ball

[Adiprasito's signed-measure question](https://mathoverflow.net/questions/454551/signed-measures-and-poset-inequalities)
asks whether nonnegative sums on all intervals ending at facets of a
triangulated ball force a nonnegative total. **The answer is no.**

In [Counterexample.lean](Counterexample.lean),
`TruthMines.SignedBall.signed_ball` gives a finite pure constructible
simplicial complex $K$ with real weights $ω$ such that

$$
\sum_{G\subseteq H\subseteq F} ω(H)\ge 0
\quad\text{for every facet }F\text{ and every }G\subseteq F,
\qquad \sum_{H\in K} ω(H)<0.
$$

Both sums include the empty face whenever applicable. Lean proves every
ridge is in at most two facets and some ridge is in exactly one. The
topological interpretation uses [Frohmader, Definition 2.2 and Theorem
2.4](https://pi.math.cornell.edu/~froh/sesquiconstructible.pdf#page=3),
citing Björner, *Topological Methods*, Theorem 11.4. Constructibility
and the degree bound give a ball or a sphere. The degree-one ridge
[excludes the sphere](https://pi.math.cornell.edu/~froh/sesquiconstructible.pdf#page=2).
This published classification is external to the Lean proof.

Raman Sanyal's answer in the question thread addresses the wider
Cohen–Macaulay setting. Adiprasito explicitly left the ball question
open. The earlier [nonpartitionable ball](../NonpartitionableBall/README.md)
excludes a partition into intervals with facets at the top. Here one
must also exclude all **fractional** partitions, in which intervals
have nonnegative coefficients and each face is covered with total
coefficient one. Indeed, summing the interval inequalities with any
such coefficients would give a nonnegative total.

## A difference of two complexes

A binary class $A$ gives a complex $K(A)$ of partial labelings. A row
$x$ has facet $\{(i,x_i): i\in X\}$. Write $D\subseteq A$ for two
ample classes, meaning each shattered mask occurs as the free directions
of a cube. Consider nonnegative masses $c(S,x)$ on intervals with
bottom domain $S$ and top row $x$. Require coverage of each partial
labeling to equal its indicator in $K(A)$ minus its indicator in $K(D)$.
Even top rows outside $A$ are allowed in this test.

Fix the labels outside $U$ to a string $z$, denoting the restricted
classes by $A_z,D_z$. For $T\subseteq U$, summing the coverage equations
on $T\cup U^c$ with these labels gives

$$
\sum_{x|_{U^c}=z,\ S\cap U\subseteq T} c(S,x)
=\sum_{V\subseteq T} ([V\in\mathrm{Sh}(A_z)]-[V\in\mathrm{Sh}(D_z)]).
$$

Here $\mathrm{Sh}$ denotes the shattered sets. Fixing labels and
projecting both preserve ampleness, giving the trace count on the right.
Subset inversion therefore gives the same formula with $S\cap U=T$
and only the term $V=T$ on the right. See [Projections](Projections.lean)
and [Slices](Slices.lean). Three consequences in [Marginals](Marginals.lean)
drive the proof.

* Each mask $S$ shattered by $A$ alone carries mass one.
* Every positive entry there has its bottom trace missing from $D$ by
  exact coverage. Its entire $S$-cube lies in $A$, by using $U=S$
  with the outside labels of its top row.
* If $S$ and $S\cup\{i\}$ are both shattered by $A$ alone, the
  marginals of bit $i$ are complementary. Fix just bit $i$ to either
  label and take $T=S$. The two masses with this label sum to one.

## Three arms force too much mass

Start with the disjoint seven-coordinate classes $D_0,F_0$ and the
[closed walk of fourteen implications](../AmpleObstruction/README.md#two-copies-of-a-forced-bit).
Give each of three arms a disjoint copy. On each arm use blocks
$L=\{0,1,2\}$ and $R=\{3,4,5,6\}$. The baseline is one at site 3
and zero everywhere else. A block is active if it deviates from baseline.

For a primary block and a class $C$ in which this block is always
active, form a class of triples by the following rules.

1. At most one secondary block is active.
2. If all primary blocks outside arm $i$ are inactive, the row on
   arm $i$ belongs to $C$ and every other arm is at baseline.

Use $L,D_0$ to form $D$, and use $R,F_0$ to form $A^c$. These two
classes are disjoint by rule 2 and disjointness of the base classes.
[Tripod](Tripod.lean) checks ampleness. If a shattered mask contains
all primary blocks except possibly one, set those complete blocks to
baseline and reduce to the remaining arm. Otherwise fix an unobserved
site in each of two incomplete primary blocks away from baseline.
At most one secondary block has any observed site, by rule 1.

Lift a mask on arm $i$ by adjoining the other two left blocks.
[Lift](Lift.lean) shows each mask of the walk remains shattered by $A$
alone. Every positive entry projects to an allowed candidate for the
original walk. At each step an implication gives an inequality of
marginals, and crossing to the next mask complements the changed bit.
The walk starts at $L$ with bit 3 equal to one and returns with it equal
to zero. Hence the probability of zero is at least one half.

The three lifted starting masks are identical. In any cube there with
two central zeros, setting all left blocks to baseline would give a
row of $A^c$. Thus at most one central zero is possible. The three
probabilities sum to at most one, contradicting their lower bounds.
See [Cycle](Cycle.lean).

## Passing from relative to absolute weights

[Dual](Dual.lean) and [Coverage](Coverage.lean) separate the infeasible
system. This gives weights $w$ with nonnegative interval sums up to
every total row and negative sum $r$ on $K(A)\setminus K(D)$. This
step is existential and uses real infima.

Take $N$ copies of $A$ allowing at most one row outside $D$. This
[fan](../AmpleObstruction/Fibers.lean) is ample, with a nonempty proper
row set, so its signed complex meets the constructible ball criterion.
Give weight $M=\max w$ to every face in $K(D)^N$. Give every other
face the weight $w$ of its single exceptional component.

Within any facet choose one component that may go outside $D$. The
weight of each subface is at least $w$ of that component. Summing
over any interval multiplies the one-component lower bound by the
number of choices in the other components. For $m=|K(D)|>0$, the
total over the complex is

$$M m^N + N r m^{N-1},$$

which is negative for sufficiently large $N$. The product sums and
both changes of index are checked in [Product](Product.lean),
[Blocks](Blocks.lean), [Charge](Charge.lean) and [Faces](Faces.lean).
