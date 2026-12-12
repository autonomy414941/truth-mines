# The maximum number of β-flats in a binary hyperplane section

An abstract section in $H=\mathbb F_2^6$ is a set of planes (vector dimension
three) with each nonzero point on five planes and each line on at most one.
A β-flat is a five-space whose inner planes share a nonzero point, its focus.
The maximum number of β-flats is **15**. The minimum number of non-focal
points is therefore **48**. If the foci span $H$, the sharp maximum is **11**.

This answers [Kurz, Problems 8.1 and 8.2](https://arxiv.org/pdf/2611.30333#page=17).
Kurz gave the interval $[15,22]$ and a section attaining 15 in Appendix B.
An [independent improvement](https://isitsolved.com/journal/2611.00173/the-41-bound-for-alpha-points-is-not-sharp-every-binary)
gave 42 non-focal points. The existing [Lean development](../../TruthMines/BinaryQFanoAlphaBounds/)
gave 44, or an upper bound of 19 β-flats.

There are exactly **eight** extremal sections up to $\mathrm{GL}(6,2)$.

| Dimension of focal span | Rank of its alternating form | Automorphism group orders, with multiplicity |
| --- | --- | --- |
| 4 | 2 | 8, 8, 16, 32, 32 |
| 5 | 4 | 8, 16, 16 |

These are results about abstract sections. Whether any section extends
to a binary $q$-analogue of the Fano plane remains open.

## Reproduction and proof boundary

Run the following commands at the repository root with Python 3.10 or later.
Only the standard library is needed.

```sh
python3 -E -B -O experiments/binary-q-fano-extremal-sections/verify_sections.py
python3 -E -B -O experiments/binary-q-fano-extremal-sections/test_sections.py
lake build TruthMines.BinaryQFanoAlphaBounds.ExtremalSections
python3 -B tools/verify_lean.py --compiled TruthMines/BinaryQFanoAlphaBounds/{AnchoredStars,NonSpanningAndMainBounds,ExtremalSections}.lean
```

[AnchoredStars.lean](../../TruthMines/BinaryQFanoAlphaBounds/AnchoredStars.lean)
reduces the upper bounds to the explicit finite proposition `StarBounds`.
[ExtremalSections.lean](../../TruthMines/BinaryQFanoAlphaBounds/ExtremalSections.lean)
uses it to exclude the registered sixteen-flat question and transfer the
bounds to designs. Both developments keep the finite check as a hypothesis.
The existing fifteen-flat witness is already checked by the Lean kernel.

[verify_sections.py](verify_sections.py) checks that hypothesis by independent
exhaustion. It also checks the orbit classification and the eleven-focus
spanning witness. This part is outside Lean. Kernel evaluation of the direct
section predicate would involve $\binom{1395}{45}$ candidates. Even the reduced
search uses graphs with up to 3,528 vertices, repeated intersections of
thousands of bits and complete enumeration of the 20,160 elements of
$\mathrm{GL}(4,2)$. The verifier reconstructs the search from the axioms.
It accepts no solver output, pruned tree, group generators or equivalence
claims on trust.

In [classes.txt](classes.txt), each row gives the focal dimension, the
automorphism order and 45 comma-separated triples of basis vectors, one
triple per plane. [spanning.txt](spanning.txt) gives just the 45 triples for
a section with eleven spanning foci. Integers are six-bit vectors, addition
is XOR and the point set of a plane consists of all seven nonempty subset
sums. All representatives are checked directly. The search for upper bounds
does not use these representatives.

## Reduction to two marked points

Double counting point-plane incidences gives 45 planes. A five-space
contains five of them, since every other plane meets it in a line and
$7b+3(45-b)=31\cdot5$ forces $b=5$. The five planes at a focus $x$ lie in
its β-flat $G(x)$ and partition $G(x)\setminus\{0,x\}$ after removing
$0,x$ from each plane. Conversely, if all five planes at $x$ lie in a
hyperplane, it is a β-flat with focus $x$. Call this set of planes a star.
The union determines the hyperplane. Two distinct points cannot both lie
on all five planes, by the line condition.

Write $G(x)=\ker f_x$ for the unique nonzero binary linear form with this
kernel. Distinct foci have distinct rows $f_x$. For any set $A$ of at
least twelve marked foci, $f_x(y)=f_y(x)$ on $A$ because vanishing means
that the points coincide or share a plane. The diagonal is zero. On
$F=\langle A\rangle$ these rows give an alternating form $\omega$.
Indeed, extend the rows from a basis in $A$ linearly. Symmetry with the
basis shows agreement with every other marked row on $F$.

Some $P,Q\in A$ satisfy $f_P(Q)=1$. Otherwise the distinct supporting
hyperplanes all contain $F$, and $\dim F\ge4$ allows at most three such
hyperplanes. Split off this pair by setting $U=\ker f_P\cap\ker f_Q$.
Then $H=\langle P,Q\rangle\oplus U$ and
$F=\langle P,Q\rangle\oplus T$ for $T=F\cap U$. The rows of $P,Q$ read
the coordinates of $Q,P$, respectively.

The checker uses $P=1,Q=8$ and axes $2,16,4,32$ for $U$, starting with
a basis of $T$. The form on $T$ has dimension 2, 3 or 4. For each dimension
`models` checks that the proposed forms, pairing consecutive axes up to the
given rank, cover **all** alternating matrices under changes of basis
preserving $T$. It checks all 2, 8 or 64 upper triangles, respectively.
For every nonzero $x\in F$ all nonzero forms agreeing with
$\omega(x,-)$ on $F$ are allowed as labels. Outside $F$ the different
rows can be extended independently. A model with too few distinct labels
in the dual space cannot supply the required number of foci.

## Exhaustion

The precise check for `StarBounds` is that every such $A$ has size at
most 15 and has proper span. If $F=H$, seek twelve marked points spanning
$H$. Otherwise only $|A|\ge15$ needs checking, and we seek fifteen marked
points spanning $F$. In either search the two marked points can be kept.
Extend them to a basis using points of $A$ and then fill to the requested
size from $A$. In particular, a section with sixteen or more foci cannot
escape the test by having extra, unmarked foci.

* For each label $(x,f)$, `stars` partitions the 30 other points of
  $\ker f$ by repeatedly covering the least uncovered point. The 56
  possibilities are the vertices for this label. Edges require different
  points, different forms and no two distinct planes in the union sharing
  a line. Identical planes may be shared.
* The two prescribed labels have 1,680 compatible ordered pairs of stars.
  `anchor_orbits` removes a pair only by exhibiting it as the image of a
  searched pair under an invertible map of $U$ preserving $T$ and its
  form. This map extends by the identity on $P,Q$ and preserves the
  full set of possible labels.
* In the spanning case, the form is determined everywhere. Give a marked
  point weight equal to the number of planes in its star on which the form
  is nonzero. We may choose $P$ of largest weight, then $Q$ of largest
  weight among marked points outside $G(P)$. There is such a $Q$ since
  the points span. The weights are invariant under the coordinate changes
  above. Thus we can skip reversed weights and enforce both maxima on the
  remaining candidates. Running `verify_sections.py --all-anchors` drops
  this optimization and checks the same conclusions.
* To find $k$ more vertices of a clique, `branch_vertices` greedily removes
  up to $k-1$ independent sets. Every $k$-clique hits the remainder.
  Branch on the first such vertex of the clique, retaining the previously
  colored vertices and intersecting with its neighbors. Discard only
  branches with too few candidates, more than 45 planes or a point of
  degree greater than five.
* At the required size, keep only the specified span. `completions` tries
  every legal new plane on the first point of deficient degree. Some
  such plane is forced in any completion, and 45 planes with all degrees
  at most five have every degree exactly five. There is no completion
  with twelve spanning foci. For every other completion `section_data`
  checks all 63 hyperplanes by both the inner-plane and star definitions
  and finds exactly fifteen foci.

| $\dim F$ | Rank on $F$ | Marked points | Pair orbits before weight pruning | Distinct sections after normalization |
| --- | --- | --- | --- | --- |
| 4 | 2 | 15 | 8 | 240 |
| 4 | 4 | 15 | 8 | 0 |
| 5 | 4 | 15 | 14 | 64 |
| 6 | 4 | 12 | 8 | 0 |
| 6 | 6 | 12 | 9 | 0 |

## Removing the marking

Each isomorphism to a representative sends $P,Q$ to an ordered pair
$a,b$ of foci with $b\notin G(a)$. It maps $U$ onto $G(a)\cap G(b)$,
taking the two ordered line spreads cut out by the stars to the corresponding
two spreads. Conversely the images of $P,Q$ and a linear isomorphism on
$U$ determine the entire linear map. For each possible pair, `classify`
chooses coordinates on the intersection and tries every element of
$\mathrm{GL}(4,2)$ matching a source spread pair. It pulls back all 45
planes to identify the source. It checks that the eight sets of sources
are disjoint and cover all 304 normalized sections. Each representative
is among the sources, so the count of maps from itself gives its
automorphism order.

## Consequences for a putative design

Each α-point in a hyperplane is a focus of its section, so there are at
most 15 per hyperplane. If there are more than 15 globally, choose a
hyperplane maximizing the intersection with the α-points. They must span
it. Otherwise their span has dimension at most five, so adjoining one
outside α-point still fits in some hyperplane, contradicting maximality.
The spanning bound now gives at most eleven α-points in every hyperplane.
The binary Griesmer transfer with $63-11=52$ gives at least **108**
non-α-points and at most **19** α-points globally.

Each of the 127 hyperplanes contains at least 48 non-β five-spaces and
each five-space belongs to three hyperplanes. At least $127\cdot48/3=2032$
of the 2667 five-spaces are non-β, leaving at most **635** design β-flats.
