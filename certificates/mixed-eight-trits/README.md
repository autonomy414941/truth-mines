# Distance seven on four bits and eight trits

Let $N(b,t,d)$ be the largest size of a subset of
$\{0,1\}^b\times\{0,1,2\}^t$ with pairwise Hamming distances at least $d$.
The codes need not be linear. We prove

$$
 N(4,8,7)\le 26,\qquad N(5,8,7)\le 52,\qquad N(6,8,7)\le 104 .
$$

The first bound excludes every code of size 27. The other two follow by
shortening on one binary coordinate at a time. The exact value of
$N(4,8,7)$ remains open between 24 and 26.

## Comparison

| Bits | [Brouwer, distance seven](https://aeb.win.tue.nl/codes/23codes.html#d7) upper bound | [Previous repository bound](../../TruthMines/Results/MixedHammingCodes/SectionOptima.lean) | Here |
|---:|---:|---:|---:|
| 4 | 36 | 32 | 26 |
| 5 | 72 | 64 | 52 |
| 6 | 130 | 128 | 104 |

The 130 is also in [Litjens, Table 1](https://arxiv.org/pdf/1606.06930#page=11).
Brouwer attributes the 24-word construction to Pucho. The previous
repository bounds use the exact three-bit optimum 16. Shortening that
optimum alone permits two sides of size 16. The obstruction here comes
from keeping the relative positions of **four** sections in one common
ternary coordinate system.

## Verification boundary

[EightTritGrid.lean](../../TruthMines/Results/MixedHammingCodes/EightTritGrid.lean)
proves `EightTritGrid.bounds` from the five concrete finite predicates of
`GridTests`. The [C++ checker](verify.cpp) verifies those predicates outside
the Lean kernel by exhaustive enumeration. It reads a [census](census.txt)
for comparison and reconstructs every search space independently. There
are no unverified input representatives or solver calls. Run both parts
from the repository root with

```sh
lake build TruthMines.Results.MixedHammingCodes.EightTritGrid
python3 -E -B -O tools/verify_certificates.py certificates/mixed-eight-trits --tier standard
```

The [manifest](manifest.toml) pins the census and a [negative test](false-census.txt).
The latter incorrectly replaces six extensions to a 15-word side by zero.

## From 27 words to five tests

Fix two bits and delete them, obtaining sections $A,B,C,D$ at $00,01,10,11$
in that order. Distances within a section are at least seven. They are at
least six between adjacent sections and five across a diagonal.
A two-bit, eight-trit section has at most nine rows. Ten would require an
unordered distance sum of at least $7\binom{10}{2}=315$, exceeding
$2\cdot25+8\cdot33=314$. These bounds follow by distributing each
column's symbols as evenly as possible.

1. **Nine plus seven.** In three bits and eight trits a nine-row side
   cannot have seven rows opposite. This check also discharges the finite
   premise of the earlier `bits3Trits8_optimal` theorem. Hence each side
   of a binary split of the putative 27-word code has size at most 16.
2. **Fifteen plus ten.** A 15-row side cannot have ten rows opposite.
   Inside that side, split on one more bit. The larger part has eight
   or nine rows by the preceding distance sum bound. The checker enumerates
   this part and every extension to 15, restores the bit, and searches
   the opposite side. In particular a 27-word code would have every
   binary split of sizes 14 and 13.
3. **Nine-row corner.** Take any 14-row side $A\cup B$. If $|A|=9$,
   then $|B|=5$. The other binary split gives $|C|\ge4$ and $|D|\ge8$.
   The checker excludes a grid of sizes $(9,5,4,8)$.
4. **Eight-row corner.** The same argument for $|A|=8$ gives the
   forbidden sizes $(8,6,5,7)$. In both tests we can discard a surplus
   row. Consequently every 14-row side splits as seven and seven on
   each of the three other bits.
5. **Seven-row corner.** Choose the two bit values so that both
   $A\cup B$ and $A\cup C$ have 14 rows. The sizes are now $(7,7,7,6)$.
   In each of the two remaining binary positions, every symbol occurs
   seven times in $A\cup B$ and seven times in $A\cup C$. The final test
   excludes this grid with these balance conditions.

The nine- and fifteen-row searches impose only distances. This suffices
for the `NoExtension` predicates, which also include an upper bound on
the ternary contribution to the distance sum.

## Exhaustiveness of the replay

### Anchor sections

The anchor is $A$, of size seven, eight or nine. At most three rows can
have any one binary label, since four rows of eight trits have distance
sum at most $8\cdot5 < 7\binom42$. Enumerate all four multiplicities from
zero to three with the required total. Keep the lexicographically largest
tuple under the eight isometries of the binary square.

Put rows in binary label order. Within each ternary column rename symbols
in order of first appearance, beginning with zero. Then sort columns.
In `Anchors::extend` the next row may use the symbol 2 only in a column
whose prefix already contains 1. Adjacent columns with equal prefixes must
remain in order. Intersect these constraints with the distance masks from
all previous rows. This generates exactly the normalized matrices.
For row permutations compatible with a binary isometry, renormalize and
sort the columns again. Keep the least matrix in each orbit. Every
isometry used here acts on the entire prospective code.

### Completing the grid

For a fixed anchor, `candidates` intersects masks over all $3^8$ possible
ternary words for each remaining binary label. The candidate graph joins
two rows precisely when their distance is at least seven. The ordinary
clique enumeration chooses the largest remaining index and recurses on
its earlier neighbors. The branch omitting that index then continues.
Branches with too few vertices are dropped.

For eight or nine anchor rows, enumerate $B$ as a clique and restrict the
pool for $C$ by distance at least five from **all** of $B$. For seven
anchor rows, if $A$ has multiplicities $s_0,\ldots,s_3$, a neighbor has
multiplicities $x,y,z,t$ satisfying

$$
x+y+z+t=7,\qquad s_0+s_1+x+y=7,\qquad s_0+s_2+x+z=7.
$$

Enumerate every such tuple with entries from zero to three. The search
`BalancedCliques` fills these quotas in a fixed cell order, using increasing
indices within a cell and intersecting the live candidate masks after
each choice. Both $B$ and $C$ come from this same list. They can be
interchanged, and they must be different. Test each unordered pair for
cross-distance at least five. A cached rejection only records that one
particular row failed against the current $B$.

Finally `opposite` adds a temporary bit set on $A$ only. Requiring distance
six from $A,B,C$ with this bit gives exactly the desired diagonal and
adjacent conditions on $D$. A last clique test excludes $D$ of the
required size. All graph capacities are checked before use.

## Census

| Anchor size | Normalized matrices | Representatives | 15-row sides | Choices of $B$ in grid test | Compatible pairs $B,C$ | Candidate rows for $D$, summed over pairs |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 1,188 | 12 | 6 | 2,990 | 11,798 | 368,392 |
| 8 | 774,692 | 6,664 | 15,653 | 3,584,139 | 10,850,363 | 62,606,706 |
| 7 | 2,053,030 | 105,139 | — | 13,305,244 | 216 | 169 |

The census file breaks these columns down by binary multiplicity tuple
in label order $00,01,10,11$. The 15-row column is zero when that test
does not apply. Only anchors are counted up to isometry. Subsequent
counts are actual extensions of the retained representatives, with
unordered pairs in the seven-row test.
