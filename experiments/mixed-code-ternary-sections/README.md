# Two exact sizes and a classification of mixed codes at distance seven

Let $N(B,t,d)$ be the largest size of a code with $B$ bits, $t$ trits
and pairwise Hamming distances at least $d$. Codes are unrestricted.
We determine

$$
N(9,4,7)=18,\qquad N(2,9,7)=19.
$$

There are exactly **14 equivalence classes** of optimal codes for
$(2,9,7)$ under permutations of coordinates within each alphabet and
independent symbol permutations in each coordinate. Fix any of these
codes as the zero section of one new coordinate. The maximum number of
additional words is **eight** for a bit. For a trit, the maximum across
both remaining sections together is **11** for five classes, **12**
for five classes and **13** for four classes.

## Comparison

The table compares with [Brouwer's distance-seven table](https://aeb.win.tue.nl/codes/23codes.html#d7).
The first two published upper bounds also appear in
[Litjens, Table 1](https://arxiv.org/pdf/1606.06930#page=11).
The [four-trit result](../mixed-code-four-trits) in this repository
had already reduced them to 20 and 40. The improvements here are in
the upper bounds. Brouwer credits the size 19 lower bound to Oscar Sanchez.

| $(B,t)$ | Brouwer | Earlier local upper bound if stronger | Here |
| --- | ---: | ---: | ---: |
| $(9,4)$ | 18–23 | 20 | **18** |
| $(10,4)$ | 28–41 | 40 | 28–36 |
| $(2,9)$ | 19–24 | | **19** |
| $(3,9)$ | 30–48 | | 30–36 |
| $(4,9)$ | 48–96 | | 48–72 |
| $(5,9)$ | 73–174 | | 73–144 |
| $(2,10)$ | 36–56 | | 36–54 |
| $(3,10)$ | 57–112 | | 57–108 |
| $(4,10)$ | 86–224 | | 86–216 |

## What is verified

[TernarySections.lean](../../TruthMines/MixedHammingCodes/TernarySections.lean)
and [NineTrits.lean](../../TruthMines/MixedHammingCodes/NineTrits.lean)
prove the reductions and consequences. The Lean kernel checks explicit
codes of sizes 18 (imported from [FourTrits.lean](../../TruthMines/MixedHammingCodes/FourTrits.lean))
and 19, and an eight-word opposite section for the latter.
The Lean upper bounds take the finite hypotheses stated below. Separate
C++20 and Python checks establish those hypotheses, the classification
and the two-section maxima for a new trit. The searches include over
200 million six-word sections alone, so they run outside the kernel.

### Nine bits and four trits

Take any 19 words and delete the first trit. Sort its three sections by
decreasing size. Within a section the distance is at least seven. Across
sections it is at least six. Conversely, these conditions suffice to
restore the trit. If the largest size is below eight the sizes can only
be $(7,6,6)$ or $(7,7,5)$. This gives the three hypotheses of
`nineBitsFourTrits_optimal`. The finite checks in [triples.cpp](triples.cpp)
and [triples.hpp](triples.hpp) use the following procedure.

* For `NoLargeTriple 9 3 7 19 8`, fix any eight rows in the first
  section. From the entire shortened space collect the words at distance
  at least six from all eight. Within that set enumerate all cliques of
  further first-section words, including the empty clique, requiring
  distance seven to the base and to each other. Intersect the other
  sections' candidates with the distance-six-or-more neighbourhood of
  each added word. Test whether the two remaining sections together can
  supply the rest of the 19. Either can be empty, and neither is assumed
  smaller than the first section.
* For `NoTriple 9 3 7 7 6 6`, fix seven rows and visit every six-clique
  in their common distance-six-or-more neighbourhood, using distance
  at least seven for edges. Test for a six-clique compatible across
  sections with the chosen six.
* For `NoTriple 9 3 7 7 7 5`, append a vertex larger than all six indices
  to form the second seven-clique. Every seven-clique is reached by
  deleting its largest vertex in reverse. Test for a compatible five-clique.

None of the tests finds a completion. In the first case 7,567 bases
yield 10,933 choices of the extended first section, counting the bases
themselves. The seven-row check is split by total distance excess $e$
over all pairs in the base, to bound the runtime of each verifier.

| $e$ | Seven-row bases | Six-cliques | Seven-cliques |
| --- | ---: | ---: | ---: |
| $e\le 6$ | 5,828 | 52,880,109 | 1,873,053 |
| $e=7$ | 11,704 | 50,709,596 | 1,048,696 |
| $e\ge 8$ | 33,197 | 105,231,039 | 2,067,810 |

### Two bits and nine trits

In any code of size 19 some value of the first bit occurs at least ten
times. Flip it to zero if necessary and choose ten such words. Delete
this bit from the ten to get a base with one bit and nine trits.
[classify.cpp](classify.cpp) scans every residue and allows **both**
values of the deleted bit on the nine remaining words. A residue needs
distance at least seven from the base for bit zero and at least six
for bit one. A nine-clique at full distance seven completes the code.

There are 86 such completions across the representative bases. Each
is mapped to one of the 14 entries in [optimal-codes.txt](optimal-codes.txt)
by exact comparison of normalized columns after a row permutation.
Every entry occurs. To separate them independently, [replay.py](replay.py)
projects onto each triple of columns and sorts the multiplicities of
the occupied cells. The multiset of these lists, tagged by the number
of binary columns in the triple, is invariant under the allowed operations.
It is different for every entry.

The finite hypothesis `NineTritProfile` requires three facts for every
19-word code. For each representative the checker scans all $4\cdot3^9$
words. None is at distance at least seven from all 19, so no twentieth
word exists. Among the words at distance at least six from all 19,
the checker verifies an explicit eight-clique and excludes a nine-clique
at threshold seven. This proves the claimed single-section maximum.
For a new trit, the same candidates serve both additional sections.
The checker verifies a pair attaining the stated total and rules out
a pair one larger. Deleting words would reduce any larger pair to that size.

### Consequences

With three bits and nine trits, splitting at a bit gives at most 18
words on each side unless one side has 19, in which case the other
has at most eight. This gives 36. With two bits and ten trits, a
55-word code would have a trit section of size at least 19. Its size
is then exactly 19 and at least one other section has size at least
18, again impossible. This gives 54. All remaining bounds follow by
fixing an additional bit to each value and adding the two bounds.

## Exhaustiveness and encoding

Each line of a base file is a list of shortened words, one code per
line. A word with $b$ bits and $t$ trits is the integer $x+2^b z$,
where $x$ and $z$ give the bits and trits respectively in increasing
order of significance. The catalogue uses $(b,t)=(2,9)$ throughout.
Its four fields separated by vertical bars give the optimum, an opposite
section for a new bit, then the two additional sections for a new trit.
The last two fields constitute a separate extension of the first field.

| Base file | $(b,t)$ | Rows $n$ | Excess bound $E$ | Leaves | Orbits |
| --- | --- | ---: | ---: | ---: | ---: |
| [Seven rows](seven-row-sections.txt) | $(9,3)$ | 7 | 9 | 58,991 | 50,729 |
| [Eight rows](eight-row-sections.txt) | $(9,3)$ | 8 | 11 | 15,840 | 7,567 |
| [Ten rows](ten-row-sections.txt) | $(1,9)$ | 10 | 7 | 290,042 | 18,656 |

[cover.hpp](cover.hpp) checks these covers using the
[row deletion argument](../mixed-code-row-deletion#why-the-base-search-is-exhaustive).
It shares the word representation and isometry test with that checker
and recomputes incident excesses and tie histograms at every step.
For nine trits it takes the product of the six-trit space with three
successive ternary alphabets. The one-hot encoding uses 27 bits.
The excess of a pair is its distance minus seven. Balancing the symbol
counts in each column bounds the sum by
$E=b\lfloor n^2/4\rfloor+t\lfloor n^2/3\rfloor-7\binom n2$.
Repeatedly deleting a row of maximum incident excess leaves, at size
$k$, at most $E k(k-1)/(n(n-1))$ by averaging. Building in reverse
order gives every base up to isometry, with prefix normalization and
the invariant tie rule described in the linked proof. Each supplied
base is validated, every leaf must match one, and duplicate or unused
representatives are rejected. All base isometries extend to the full
space by fixing the deleted coordinate. Exact column comparison is safe
even at 19 rows since $3^{19}<2^{31}$.

For fixed clique size $s$, partition candidates by their low bit. Either
at least $p$ vertices have low bit zero or at least $s+1-p$ have low bit
one, exclusively. Choose the first required vertices of that part in
index order. Choose the rest in order from its remaining tail and the
whole other part, always intersecting with the chosen vertices'
neighbourhoods. This enumerates each clique once, with $(s,p)=(6,3)$
or $(9,5)$.

For an unspecified split of a total between two sections, `pair`
builds the larger section in increasing order. After $c$ choices with
$r$ words still required, it tests for an $r$-clique in the common
cross neighbourhood whenever $r\le c$. If $a$ candidates remain for
the larger section, taking $k\le a$ of them requires $r-k\le c+k$.
Thus $r>c+2a$ safely ends the branch. All clique searches discard
branches with too few remaining candidates.

## Reproduction

Run from the repository root with Lean, Python 3 and a C++20 compiler
(`g++`). Each verifier compiles into a temporary directory.

```sh
lake build TruthMines.MixedHammingCodes.NineTrits
python3 -E -B tools/verify_lean.py --compiled TruthMines/MixedHammingCodes/{TernarySections,NineTrits}.lean
for verifier in experiments/mixed-code-ternary-sections/verify_*.py
do
    python3 -E -B -O "$verifier" || exit 1
done
python3 -E -B -O experiments/mixed-code-ternary-sections/test_sections.py
python3 -E -B -O experiments/mixed-code-row-deletion/test_completion.py
```

The tests check the catalogue and all nine-trit word tables by direct
digit comparison, corrupt the covers, compare small clique and pair
searches with exhaustive subsets and assignments, and plant completions
across word boundaries in the bitsets.
