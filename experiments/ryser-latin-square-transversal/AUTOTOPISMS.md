# Transversals under prime-order symmetry

Every Latin square of order 11 or 13 with an autotopism of prime order at
least 5 has a full transversal. Every Latin square of order 15 with an
autotopism of prime order at least 7 has one. Here an autotopism is a triple
of permutations acting separately on the rows, columns, and symbols and
preserving the set of cells. The single moving cycle cases below use an
exhaustive finite check.

Every Latin square of order 11 with a subsquare of order 5 also has a
transversal, with no symmetry assumption. This follows from the
$2f+1$ extension used by [Heinrich, Theorem 2](https://doi.org/10.4153/CMB-1983-023-7).
For any prime $p$ and odd integer $1\le f<p$, a Latin square of order $2p+f$
with an autotopism of order $p$ has a transversal whenever its fixed
subsquare does. In particular this holds for odd $f\le9$, by
[the known check through order 9](https://users.monash.edu.au/~iwanless/papers/numtransvDCC.pdf).

## Fixed labels and moving orbits

Suppose the square has order $n$ and the autotopism has prime order $p$.
Each permutation consists of fixed points and $p$-cycles. If a permutation
is the identity, say the row permutation, and a column is fixed, then the
symbols in that column are all fixed. Both remaining permutations would
then be the identity. The same argument applies after permuting the three
coordinate roles.

If $p$ does not divide $n$, each permutation has a fixed label, so none is the
identity. Any two fixed coordinates force the third coordinate of the cell
to be fixed. For example, any fixed row restricted to fixed columns is
injective into fixed symbols, and its inverse maps fixed symbols into fixed
columns. Using also a fixed column shows the three fixed sets have the same
size $f$. They form a Latin subsquare. The entries of a moving row in the
$f$ fixed columns are distinct moving symbols, so $f\le n-f$.

In fact, for any Latin square with a subsquare of order $f>0$, each
outside row belongs to exactly $n-2f$ cells with all three labels outside.
The row contains $f$ entries in the fixed columns and $f$ entries with
fixed symbols, and these two sets are disjoint. The argument applies to
each coordinate. Thus if $n=2f+1$, the all-outside cells form a matching
that covers all outside labels. A full transversal of the subsquare
completes it. This proves the order-11 result for a subsquare of order 5.
Every square of order 5 has a transversal by the check through order 9
cited above.

If $p=n$, every nonidentity coordinate permutation is a single $p$-cycle.
When all three move, any cell orbit is a transversal. When just two move,
relabel the axes so they are the column and symbol permutations, and
label their cycles by $\mathbb F_p$ with action $x\mapsto x+1$. For each row
$r$, its entries are $c+v(r)$ where $v(r)$ is its entry in column $0$.
The $v(r)$ are distinct. Choosing column $v(r)$ in row $r$ gives distinct
symbols $2v(r)$ because $p$ is odd in the cases under consideration.

## Two moving cycles per coordinate

When $p$ does not divide $n$, project the orbits of all-moving cells to a
3-partite multihypergraph. Each vertex represents a moving orbit of one
coordinate. Each cell orbit meets a moving orbit it uses once at each of
its $p$ labels. The degree is $d=n-2f$ at every vertex by the count above.
A perfect matching of projected edges lifts to a transversal of all moving
labels.

If there are two moving orbits per coordinate and $d$ is positive and odd,
a perfect matching exists. Label the choices in each part $0,1$ and combine
repeated triples by adding multiplicities. A perfect matching is a pair
of complementary binary triples. If it does not exist, the support has
at most four triples. A triple of multiplicity $d$ would use up the whole
degree of its three vertices, forcing all other triples to equal its
complement. Hence every positive multiplicity is less than $d$. Each side
of each coordinate split of the support has weight $d$ and must then
contain at least two triples. There must be exactly four support points,
split $2+2$ by each coordinate. If two coordinate splits coincide as
unordered splits, one of the corresponding bits is determined by the
other. The four distinct triples then use all four pairs of values in the
first and remaining coordinates, forcing a complementary pair. Otherwise
the three splits are the three distinct $2+2$ partitions of a four-point
set. Equality of the two weights in each split forces all four
multiplicities equal, making $d$ even. This proves the claim.

For $n=2p+f$ with odd $1\le f<p$, the fixed-set bound rules out one moving
cycle per coordinate, and $n<3p$ rules out three. The fixed subsquare and
the lifted matching combine. This handles $(n,p)=(11,5),(13,5),(15,7)$.

## One moving cycle per coordinate

Write $(p,f)$ for the number of moving and fixed labels in each coordinate.
Use $\mathbb F_p$ for the moving labels so that the same autotopism adds $1$
on all three axes. This is the bordered diagonally cyclic form. We use the
prime-cycle case of [Wanless's partial orthomorphism description, Theorem 5](https://doi.org/10.1016/j.ejc.2003.09.014).
Each orbit of an all-moving cell has the form
$(x,x+d,x+v)$ for one pair $(d,v)$. The values of $d$, $v$, and $v-d$ are
each distinct across the pairs, because any two coordinates determine a
cell. The number of pairs is $p-f$ since $n-2f=p-f$.

An independent translation of the column and symbol labels makes one pair
$(0,0)$. If there is another pair, a common nonzero multiplication makes
its first coordinate $1$. This changes the generator of the acting cyclic
group without changing the orbits. The second pair must then be $(1,v)$
with $v\notin\{0,1\}$. It suffices to enumerate every profile with these
two normalized pairs and $p-f-2$ additional pairs.

The mixed cells are forced up to names of fixed labels. Name a fixed
symbol by the missing $d$ whose moving row and column determine that
symbol. Name a fixed column by the missing $v$ whose moving row and
symbol determine that column. Name a fixed row by the missing $v-d$
whose moving column and symbol determine that row. These complement
labels give a bijection in each fixed coordinate. For example, a fixed
column's moving symbols are $x+v$ in moving row $x$ by invariance, and
the corresponding $v$ cannot occur in the all-moving profile. Once this
part is determined, the fixed subsquare can be filled by any labelled
Latin square of order $f$. Reduction of that subsquare alone could change
the attachment to outside cells, so the check covers every filling.

For $(p,f)=(7,6)$ there is one pair after normalization, $(0,0)$. Leave
the all-fixed cells blank. The checker verifies that for every choice of
three fixed labels per coordinate, a matching of the outside cells covers
exactly these labels and all moving labels. There are $\binom{6}{3}^3=8000$
choices. In the actual fixed subsquare, pick any partial transversal of
size three. This can be done greedily, since after choosing $k\le2$ cells,
an unused row has at least $6-2k$ entries with unused columns and symbols.
Its complementary fixed labels are among the verified choices for an
outside matching. The two matchings give a full transversal.

For the other cases, the checker enumerates profiles and fixed subsquares
as follows. It searches for a transversal by taking an uncovered row
with the fewest cells in uncovered columns with uncovered symbols.
Each branch takes one such cell and removes its three labels.

- A full transversal of the fixed subsquare is enough by joining any
  all-moving orbit to it.
- For $f=4$, a three-cell partial transversal in the fixed subsquare and
  a matching on its complementary labels outside the subsquare also
  suffice. The checker computes possible triples of leftover fixed labels
  for every fixed square and tests the corresponding outside matchings.
  If that does not suffice, it searches the full square.

| Order | Autotopism order | Normalized profiles | Fixed squares per profile | Checked combinations |
| ---: | ---: | ---: | ---: | ---: |
| 11 | 7 | 85 | 576 | 48,960 |
| 13 | 7 | 1 | All | 8,000 complementary label choices |
| 13 | 11 | 403,092 | 2 | 806,184 |
| 15 | 11 | 1,343,286 | 576 | 773,732,736 |
| 15 | 13 | 16,273,235 | 2 | 32,546,470 |

Here profiles can represent the same square under relabelling. The rows
for $f=4$ count full or near-transversal extensions represented by the
check. The replay reported zero fallbacks to the full-square search in
both rows.

The primes in the claimed ranges are $5,7,11$ at order 11, $5,7,11,13$
at order 13, and $7,11,13$ at order 15. The only divisible cases have
$p=n$. For the rest, the number of moving cycles per coordinate is
positive, and $n<3p$ gives at most two. When $n=p+f$ with $f<p$, there
is one cycle and the case is in the table. When $n=2p+f$ with $f<p$,
one cycle would leave $p+f>n/2$ fixed labels, so the two-cycle argument
applies.

## Reproduce the check

Compile the standalone C++20 checker from this directory.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -Werror verify_autotopisms.cpp -o verify-autotopisms
./verify-autotopisms seven-four
./verify-autotopisms maximal-subsquare
./verify-autotopisms eleven-two
./verify-autotopisms eleven-four
./verify-autotopisms thirteen-two
```

The negative control `./verify-autotopisms --negative-control` asks for
extension of every choice of **one** fixed label per coordinate in the
$(7,6)$ case. It must exit 1, with 6 successful and 210 missing
complements. The search tree uses integer bitmasks for at most 15 labels
per coordinate. The five cases in the table rely on this finite check.

## A neighborhood of prime cyclic squares

Let $p$ be an odd prime. If a Latin square differs from the addition table
$r+c$ of $\mathbb F_p$ in fewer than $3(p-1)/2$ cells after relabelling,
it has a transversal consisting entirely of unchanged cells.

To prove this, let $S$ be the set of changed cells in the affine plane
$\mathbb F_p^2$. The three exceptional directions are the directions with
$r$ constant, $c$ constant, or $r+c$ constant. Any line in another direction
has distinct rows, columns, and original symbols. A line in such a
direction disjoint from $S$ gives the required transversal. Otherwise
$S$ meets every such line, and adjoining the three exceptional points at
infinity gives a blocking set in the projective plane. This set cannot
contain the line at infinity because $3<p+1$. If it contained an affine
line, the $p$ affine points of that line would be in $S$. Along at least
one of the row and column coordinates, these points would hit each label
once. Every row or column with a changed cell has at least two changes,
since its original and modified contents are permutations of the same
symbols. Thus $|S|\ge2p$, a contradiction. By
[Blokhuis's bound on nontrivial blocking sets](https://doi.org/10.1007/BF01305953),
the blocking set has size at least $3(p+1)/2$. Subtracting the three
points at infinity contradicts the bound on $|S|$.

## Scope and related results

[Falcón's cycle-structure classification through order 11](https://arxiv.org/abs/0709.2973)
concerns which autotopisms can occur. The proof here uses only the prime
cycle structure and gives a transversal check.
[Allsop and Wanless, Sections 3 and 4](https://arxiv.org/abs/2506.02455)
enumerate the 687,115 species of row-Hamiltonian squares of order 11 and
compute their transversal counts. General order 11, and autotopisms whose orders
have only prime factors 2 and 3 at that order, are outside these checks.
The results concern unsigned transversals, independently of the
integer-weight questions in [the main note](README.md).
