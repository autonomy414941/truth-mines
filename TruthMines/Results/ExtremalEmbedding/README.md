# Extremal extensions of unbounded dimension from VC dimension at most three

[Chase, Chornomaz, Hanneke, Moran and Yehudayoff, COLT 2024](https://proceedings.mlr.press/v247/chase24a/chase24a.pdf)
ask in Open Question 1 whether every binary class of VC dimension $d$ is
contained in an extremal (or maximum) class of VC dimension bounded by a
function of $d$. Their Theorem A gives a lower bound of $2^d-1$.

**The answer is negative for both kinds of extension.** For every $k$,
there is a finite intersection-closed class $C$ containing the full row
with $\operatorname{vc}(C)\le 3$ such that every extremal class containing
$C$ has VC dimension at least $k$. The extension can be arbitrary apart
from extremality. Take $k$ greater than $f(0),\ldots,f(3)$ to rule out
any proposed bound $f$.

[Solution.lean](Solution.lean) proves `exists_unbounded_cost`
with Mathlib's VC dimension. A class $D$ is extremal if its cardinality
equals its number of shattered sets and maximum if it attains equality
in the Sauer–Shelah bound. These are Definitions 5 and 3 of Chase et al.
The theorem accepts either equality.

This also contradicts [Hanneke, COLT 2024, Corollary 27](https://proceedings.mlr.press/v247/hanneke24a/hanneke24a.pdf).
For this $C$, the all-ones centered star number equals its VC dimension
by Theorem 19 there, so $s_{\min}(C)\le 3$. Taking $k=34$ rules out the
asserted extremal extension of VC dimension at most $11s_{\min}(C)$.
The result concerns the embedding step of the Floyd–Warmuth program.
The general sample compression conjecture remains open.

## Induction on the required dimension

A four-crown is a four-by-four submatrix with zeros exactly on its
diagonal. We construct a finite table $Z_k$ with a full row, no four-crown,
and the following property.

> If all its rows occur on selected coordinates of an extremal family,
> that family has VC dimension at least $k$.

After the induction take all intersections of the rows, including the
empty intersection. A shattered four-set would require all four
co-singleton traces. Each must already occur in a factor of the
corresponding intersection, giving a four-crown in the table
([Meets.lean](../IntersectionEmbedding/Meets.lean)).

The base $k=0$ uses a single positive entry. The step rests on two facts.

* **Forcing one direction.** From $Z_k$ build a larger four-crown-free
  table $A$. However one orders the zeros of each row of $A$, there is
  a copy of $Z_k$ and one additional column $i$, zero on every chosen
  row, preceding all the zeros of the copy on their respective rows.
  Adjoin a full row to $A$ to obtain $Z_{k+1}$. A full row cannot occur
  in a four-crown since the diagonal must be zero.
* **Passing to edges.** In an extremal realization, flip extra coordinates
  if necessary so that a witness for the full row is full everywhere.
  Flipping preserves extremality and VC dimension
  ([Traces.lean](Traces.lean)). Grow each row to the full row by
  successive single-coordinate insertions, possible by
  [ExtremalSetFamily.lean](../../Core/Combinatorics/ExtremalSetFamily.lean).
  Apply the first fact to the induced insertion orders. When inserting
  $i$ on a selected row, the ones of its copy are still present and
  none of its zeros have been inserted. Thus the **upper endpoints**
  of the $i$-edges realize all of $Z_k$ on the copy.

The upper endpoints of the $i$-edges form an extremal family. They are
the positive section at $i$ after down-compressing in direction $i$.
Down-compression preserves cardinality and can only lose shattered sets,
so it preserves extremality by Pajor's inequality. Fixed sections inherit
extremality. Every set shattered by the upper endpoints avoids $i$ and
can be enlarged by $i$ in the original family by using both endpoints.
Since the edge family is nonempty, its VC dimension is strictly smaller
([ExtremalSetFamily.lean](../../Core/Combinatorics/ExtremalSetFamily.lean)). Induction now gives the lower bound
$k+1$ in [Induction.lean](Induction.lean).

## Forcing one direction

Let $m$ be the number of columns of $Z_k$. Use an alphabet $B$ of
column labels. Row labels are subsets $S$ of $B$. A positive entry
can occur only when the column label lies outside the row label.

[Blocks.lean](Blocks.lean) starts with a disjoint copy of $Z_k$ for
every injective labeling of the columns and every assignment of row
labels agreeing with the zeros on those columns. Labels outside the
copy can be included or omitted freely. Off-block entries are zero.
There are also isolated vertices of every label.

Apply the [comparison construction](../IntersectionEmbedding/README.md#consistency-of-comparisons)
to this entire table. For each row label $S$ and distinct $i,j\in S$,
it glues copies along just these three label classes, preserving the
absence of four-crowns. The generalized lemma `stabilize` in
[Coherence.lean](../IntersectionEmbedding/Coherence.lean) gives a table
$A$ in which every coloring of those comparisons has a copy of the
starting table where the colors depend only on the three labels.

Color by which zero is inserted first. For each nonempty $S$, inspect
the isolated row labeled $S$ and the isolated columns with labels in
$S$ in the selected copy. Choose the label of the earliest of these
columns. The stabilized comparisons make that label earliest among
the labels of $S$ on **every** row labeled $S$, regardless of the
vertices used for the other labels.

[Selection.lean](Selection.lean) shows that the sets selecting one
common label $i$ shatter a set $J$ of at least $m$ labels. Indeed, take
$B=[m+2]\times[N]$ with $N>(m+2)(m+1)(m+2)^m$. Among the $N^{m+2}$
graphs of functions from $[m+2]$ to $[N]$, more than $(m+1)|B|^m$
choose the same $i$, by pigeonhole. A family of VC dimension at most
$m$ has at most that many members by Sauer–Shelah. Necessarily
$i\notin J$, since every set in this family contains $i$.

Embed the old columns into $J$. For each old row choose a set $S$
from this family whose trace on $J$ is the complement in $J$ of the
positive labels of that row. The corresponding block exists. The
column with label $i$ from the isolated vertices is zero on all these
rows and precedes every old zero on each row. This is the copy and
direction required in [Pivot.lean](Pivot.lean).
