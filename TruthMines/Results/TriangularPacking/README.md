# The strong cube of every triangular graph

For every width \(n\), the maximum number of pairwise disjoint products
of three two-element subsets of an \(n\)-set is

\[
 H(3,n)=\left\lfloor\frac n2
 \left\lfloor\frac n2\left\lfloor\frac n2\right\rfloor\right\rfloor
 \right\rfloor .
\]

This is the independence number of the third strong power of the triangular
graph \(T_n\). Two different vertices of \(T_n\) are adjacent if their
two-subsets intersect. Two different triples are therefore adjacent in
the strong power precisely when the corresponding products meet.
The pairs need not be consecutive in any cyclic ordering.

[Mathew, Östergård and Popa, *On the Shannon Capacity of Triangular
Graphs*](https://doi.org/10.37236/3214) give the slicing upper bound in
Theorem 4. The construction here attains it uniformly. In particular it
closes all open intervals in the third-power column of their Table 1.

| Width | Table 1 | Exact |
| ---: | ---: | ---: |
| 13 | 248–253 | 253 |
| 15 | 384–390 | 390 |
| 21 | 1092–1102 | 1102 |

The statement is about third powers. It leaves asymptotic Shannon
capacities open.

## Statement and upper bound

`Solution.lean` proves `TruthMines.Results.TriangularPacking.optimal` (stated in `Statement.lean`), an
`IsGreatest` statement over all feasible cardinalities. In `Statement.lean` and `Boxes.lean`
each axis independently takes one bit. Injectivity jointly in the
box index and the three bits ensures eight distinct corners per box and
global disjointness. Slicing by the first letter counts each box twice.
Within each slice, slicing by the second letter again counts each
rectangle twice. Each resulting line holds at most \(\lfloor n/2\rfloor\)
pairs. These three counts give the nested floors.

## Transferring faces at widths 5 and 7 modulo 8

Write \(n=8t+5+d\) with \(d=0\) or \(2\). Split the alphabet into
\(q=2t+1\) blocks of size four and \(1+d\) shared letters. Put the blocks
in \(t\) pairs and one singleton. Call these the groups. Designate the
first shared letter by \(\infty\) and the first letter of block \(j\)
by \(s_j\).

Label the blocks by the cyclic group of order \(q\). Mark a triple of
block indices \((i,j,k)\) when \(i+j=2k\). Every ordered pair in every
projection has a unique completion. Repeated indices in a marked triple
force all three equal. In particular, a marked triple contained in one
group is diagonal.

Consider triples of blocks spanning at least two groups.

* An unmarked triple gives eight boxes by pairing letters within blocks.
* For a marked triple, take the packing of 12 boxes in `Tile12.lean`.
  It uses a fifth symbol on each axis, with at most one fifth symbol
  at any point. On the first axis substitute \(\infty\) for this symbol
  when \(j,k\) belong to different groups. When they are partners,
  **transfer the whole face** by substituting \(s_j\) instead.
  Use the cyclic rotations of this rule on the other axes.
* Whenever \(j,k\) belong to different groups and \(d=2\), use the two
  further shared letters on the first axis to add four boxes.
  Again apply this in all orientations.

A transferred point has its ordinary block indices of the form
\((j,j,k)\) up to cyclic rotation, with distinct partners \(j,k\).
It is therefore inside a group, and the repeated index determines
the orientation of the transfer. A point using a shared letter also
determines its orientation. In either case the two unchanged blocks
determine the marked triple uniquely. This proves disjointness between
external triples. The details are in `Grid.lean`, `Latin.lean` and
`Faces.lean`.

Within the singleton group, use an optimal packing on its four letters
and all shared letters, of size 12 or 35. In each paired group, the
six transferred faces must be avoided, as must every point entirely
on shared letters. `Tile73.lean` and `Tile139.lean` provide packings
respecting these restrictions on nine and eleven letters. For example,
the nine-letter template uses ordinary blocks 0–3 and 4–7, and keeps
free the plane \(\{0\}\times\{0,1,2,3\}\times\{4,5,6,7\}\), its block
swap and their rotations. These finite constructions were found with
the help of exact-cover search. The proof checks their explicit
endpoint lists directly in the Lean kernel via `CheckTiles.lean`.
It uses no solver optimality claim or external proof assumption.

The count in `Counting.lean` and `Assembly.lean` is

\[
 L_d+t(73+33d)
 +8(q^3-1-8t)+4(q^2-q)+6d(q^2-1-4t),
 \qquad (L_0,L_2)=(12,35).
\]

The three external terms count the base boxes, the four extra boxes
per external marked triple, and the extra shared layers for ordered
pairs in different groups. Substitution gives the nested floors.

## Other widths

Even widths allow a product of perfect matchings. For \(n=8t+1\)
use cyclic sums. Choose the first two starting letters freely and
the third to make the sum \(8a\) for \(0\le a<t\). Allow shifts of 1, 2
and 4 on the respective axes. The sum recovers \(a\) and the three bits.
For width \(8t+3\) adjoin a pair, partition by which axes use the new
pair, and use the same sum construction on the remaining axes.
`Cyclic.lean` verifies both classes.
