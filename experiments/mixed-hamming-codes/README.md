# Ten is optimal for one binary and thirteen ternary coordinates at distance ten

Let $N(m,n,d)$ be the largest size of a code with $m$ binary and $n$ ternary
coordinates and minimum Hamming distance at least $d$. We obtain

$$N(1,13,10)=10.$$

This closes the interval 10–12 in [Brouwer's mixed-code table](https://aeb.win.tue.nl/codes/23codes.html#d10)
at distance 10, row 1, column 13. The alphabet restriction matters.
[Letourneau and Houghten](https://combinatorialpress.com/jcmcc-articles/volume-051/optimal-ternary-117-and-1410-error-correcting-codes/)
give 13 as the optimum when all 14 coordinates are ternary. Their
[Section 3.2](https://brocku.ca/mathematics-science/computer-science/wp-content/uploads/sites/109/cs0220.pdf#page=5)
considers 2,703 inequivalent six-row bases of minimum distance ten.
Here all six rows must be *equidistant*, and the five added words must
all share one new symbol in the binary coordinate.
[Todorov and Bogdanova, Proposition 14](https://scik.org/jmcs/article/10-6-p2713/jmcs-10-6-p2713.pdf#page=5)
report optimal equidistant ternary codes of sizes 6 and 12 at lengths 13
and 14. These results leave open whether eleven words can coexist with
one coordinate restricted to two symbols.

## Reduction in Lean

[DistanceTen.lean](../../TruthMines/MixedHammingCodes/DistanceTen.lean)
checks an explicit ten-word code in `ten_words`. For the upper bound,
restrict any larger code to eleven words. The distance sum over ordered
pairs is at least $11\cdot10\cdot10=1100$. A column with symbol counts
$m_a$ contributes $\sum_a m_a(11-m_a)$. A binary column contributes at
most 60, attained only with counts 6 and 5, and a ternary column contributes
at most 80. Since $60+13\cdot80=1100$, every distinct pair has distance
exactly ten and the binary coordinate splits the words into groups of six
and five.

Remove the binary coordinate. Within each group, every pair of rows must
agree in exactly three of the thirteen positions. Between groups, every
pair must agree in exactly four. The Lean proposition `NoExtension` says
that no such two groups exist. The theorem `optimal_size_of_noExtension`
takes this finite statement as its only hypothesis.

## Independent finite certificate

[extensions.txt](extensions.txt) gives the thirteen columns of a six-row
base on each line, followed by `|` and the rows of a largest possible
second group. [verify_extensions.py](verify_extensions.py) checks
`NoExtension` outside the Lean kernel. A direct kernel search would start
with $3^{78}$ possible six-row arrays. Even after quotienting by the
symmetries below, there are $242\cdot3^{13}$ possible choices for a
single additional row. The verifier uses exact integer arithmetic and
reconstructs the search space independently of the certificate.

### Covering the six-row bases

Relabel each column by order of first appearance and sort the columns.
These operations preserve distances when applied also to the second
group. Each column partitions six row labels into at most three blocks.
The verifier generates all such columns from the $3^6$ symbol assignments.

Count the agreeing unordered pairs in a column and subtract three to
obtain its cost. The minimum cost is zero, attained exactly by a perfect
matching of the six labels. The total cost is
$\binom{6}{2}\cdot3-13\cdot3=6$. Also, each row agrees with the other
rows a total of $5\cdot3=15$ times, two more than it would in thirteen
matchings.

1. Enumerate sorted multisets of positive costs summing to six. Split
   each list in half and enumerate all multisets of columns with the
   prescribed costs on each side. In a block of size $b$, a row contributes
   $b-2$ excess agreements relative to a matching. Join the two halves
   whenever the excesses sum to two at every row.
2. Start from a demand of three agreements for each pair and subtract
   the chosen columns. Discard negative residual demands. Recursively
   subtract perfect matchings in nondecreasing order, allowing repeats,
   until every demand is zero. If the total remaining demand is $3t$,
   a pair needing more than $t$ agreements is impossible since each
   matching uses it at most once.
3. This yields 131,985 bases with row labels retained. Apply all $6!$
   row permutations to each supplied base, relabelling and sorting
   columns again. Check that the resulting orbits are disjoint and
   exhaust the computed set. Permuting these six rows preserves the
   conditions on the second group.

### Checking the largest second group

For each representative, enumerate all ternary prefixes of length six
and suffixes of length seven. Join them when their vectors of agreement
counts with the six base rows add to four in every entry. This gives
exactly the possible new rows. Connect two such rows when they agree
in three positions. A valid second group is precisely a clique.

Check the supplied rows directly and rule out a clique one vertex larger.
For each possible least vertex, recurse on its later neighbors, stopping
when too few vertices remain. Every nonempty clique has a unique least
vertex, so this covers every possibility.

| Maximum number of additional rows | Base orbits |
| ---: | ---: |
| 0 | 9 |
| 3 | 6 |
| 4 | 227 |

None of the 242 orbits admits five rows, proving `NoExtension`.

## Reproduction

Run from the repository root with the project's Lean toolchain and
Python 3.10 or later. The Python checks use only the standard library.

```sh
lake build TruthMines.MixedHammingCodes.DistanceTen
python3 -E -B tools/verify_lean.py --compiled TruthMines/MixedHammingCodes/DistanceTen.lean
python3 -E -B -O experiments/mixed-hamming-codes/verify_extensions.py
python3 -E -B -O experiments/mixed-hamming-codes/test_extensions.py
```

The tests damage the orbit cover and witnesses, enumerate candidates
directly for one base, and compare the clique search with brute force
on every graph on five vertices.
