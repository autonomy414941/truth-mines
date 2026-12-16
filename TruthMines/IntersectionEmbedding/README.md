# Intersection-closed extremal extensions have unbounded VC cost

[Rubinstein and Rubinstein, NeurIPS 2022, Theorem 4.4](https://proceedings.neurips.cc/paper_files/paper/2022/file/54d6a55225cebbdc16fbb0e45c5bdf2b-Paper-Conference.pdf)
asserts that any intersection-closed binary class of VC dimension $d$ can
be extended on the same coordinates to an intersection-closed,
shortest-path closed class of VC dimension at most $11d$.

The theorem `exists_unbounded_extension_cost` in [Obstruction.lean](Obstruction.lean)
contradicts even the existence of such an extension with any bound depending
only on $d$. For every $k$ there is a finite intersection-closed class
$C$ containing the full row, with $\operatorname{vc}(C)\le 3$, such that
every $D\supseteq C$ with both properties below has $\operatorname{vc}(D)\ge k$.

* Every proper row in $D$ can be enlarged by one coordinate within $D$,
  or $D$ is extremal in the sense $|D|=|\operatorname{Sh}(D)|$.
* For some set $F$ of coordinates, flipping every row on $F$ makes
  $D$ intersection-closed.

A shortest Hamming path to the full row starts with such a one-coordinate
enlargement. Taking $F=\varnothing$ recovers ordinary intersection closure.
Thus $k=34$ suffices for the stated contradiction. For an arbitrary
candidate bound $f$, take $k$ greater than all four values $f(0),\ldots,f(3)$.

The result concerns extensions that retain intersection closure, including
after reorienting coordinates. The question of embedding into an arbitrary
extremal class remains separate. In particular, this leaves open the weaker
embedding conclusion in [Hanneke, COLT 2024, Corollary 27](https://proceedings.mlr.press/v247/hanneke24a/hanneke24a.pdf)
and Open Question 1 of [Chase et al., COLT 2024](https://proceedings.mlr.press/v247/chase24a/chase24a.pdf).

## How the proof works

Represent a binary matrix by its positive incidences $Z(r,x)$. A
**four-crown** is a four-by-four submatrix with zeros on the diagonal and
ones elsewhere. In the family of intersections of rows, including the
empty intersection, any shattered four-set gives a four-crown among the
original rows. Indeed, each three-element trace missing just one column
must be the trace of some factor of the intersection.

We construct matrices with no four-crown and the following property for
arbitrarily large $m$. Order the zeros of each row in any way, independently
across rows. There are $m$ columns such that each of them comes first on some
row among the chosen columns where that row is zero.

### Consistency of comparisons

Use the alphabet $B$ of $m$ symbols. The row labels are subsets $S$ of $B$.
For each family of subsets nested by inclusion, make a disjoint copy with
one column per symbol and one row per set in the family. Inside that copy
row $S$ has zeros precisely at the symbols in $S$. There are no positive
incidences across copies. A four-crown is impossible since its rows would
have to occur together and be incomparable.

Process every triple $(S,i,j)$ with $i,j$ distinct elements of $S$. Take
many copies of the current matrix and identify vertices only in the three
classes labeled by $S,i,j$. Each of these classes can be shared because
there are no positive entries between the selected row and column labels.
The new matrix is the union of the positive incidences in the copies.

The identifications guarantee that any binary coloring of triples in these
three classes is constant on the product of those classes in some copy.
Two different copies share at most one vertex per selected label. The
next two paragraphs explain these properties and their use.

* [Boxes.lean](Boxes.lean) and [Partite.lean](Partite.lean) construct
  a tripartite Ramsey family with these small intersections. Iterating
  pigeonhole on whole slices gives an ordinary monochromatic box theorem.
  Take a template large enough for that theorem, with a disjoint box for
  every placement in the template. For each template triple in turn, use
  the ordinary box theorem to glue copies of the current system along
  its three label classes. Any two old boxes in different copies now
  meet in at most one vertex per part, since each box uses each label
  at most once in its part. Selecting copies in reverse order makes the
  coloring depend only on the template triple. Apply the ordinary box
  theorem to that template coloring.
* [Crowns.lean](Crowns.lean) and [Slots.lean](Slots.lean) prove that a
  four-crown cannot straddle the glued copies. Every edge has an endpoint
  belonging to just one copy. If a crown row is shared, its three adjacent
  columns belong to unique copies, all the same since any two have two
  common neighbors and copies share at most one row. This forces the
  whole crown into one copy. Otherwise each row belongs to a unique copy.
  Color the columns with two colors so two copies share at most one of each
  color. Two same-colored columns have two common rows, which must then
  belong to the same copy. Those rows together see all four columns. Each
  remaining row sees a same-colored pair too, so belongs to the same copy.

Apply this construction to binary colors recording pairwise priority
comparisons. Selecting a copy at each stage in reverse order produces
one comparison table on the labels, readable on every nested family.
For each nonempty $S$, the family consisting just of $S$ gives a winner
$i$ in that comparison table. Starting at $B$, repeatedly remove the
winner. In a copy of the resulting nested family, the winner of each
step comes first among the remaining zeros. This proves the claimed
property in [Coherence.lean](Coherence.lean) and [Winners.lean](Winners.lean).

### From orders to shattering

Add the empty row and all singleton rows and take all intersections.
The additional generators cannot participate in a four-crown, so
[Meets.lean](Meets.lean) gives VC dimension at most three.

In an extension with the enlargement property, read a path from each row
to the full row backwards. Order the zeros by their deletion times.
On the $m$ columns above, the row just after the winning deletion realizes
the full trace minus the winner. Thus all one-point deletions occur.
[Paths.lean](Paths.lean) proves this directly with integer priorities.
[Sections.lean](Sections.lean) shows that equality with the shatterer
also suffices for enlargement. Equality passes to sections, and a section
between a row and a minimal strict extension contains just two rows.
Consequently these rows differ in exactly one coordinate.

Set $m=2k$. On the unflipped chosen columns the full row and all one-point
deletions still occur. On the flipped chosen columns the empty row and the
singletons supply exactly those traces after flipping. Each part is
therefore shattered by intersections, and at least one has size at least
$k$. Flipping coordinates preserves shattering.
