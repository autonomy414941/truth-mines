# Five exact sizes of mixed codes by row deletion

Let $N(B,t,d)$ denote the largest number of words with $B$ binary and $t$
ternary coordinates and pairwise Hamming distances at least $d$. No
linearity assumption is made. We close five intervals in Brouwer's
tables for [distance seven](https://aeb.win.tue.nl/codes/23codes.html#d7)
and [distance eight](https://aeb.win.tue.nl/codes/23codes.html#d8).

| $(B,t,d)$ | Brouwer | Exact size |
| --- | ---: | ---: |
| $(6,6,7)$ | 18–23 | **18** |
| $(10,3,7)$ | 16–18 | **16** |
| $(12,2,7)$ | 20–24 | **20** |
| $(13,1,7)$ | 16–19 | **16** |
| $(8,6,8)$ | 20–24 | **20** |

The improvements are to the upper bounds. We include explicit codes
attaining the known lower bounds. At $(6,6,7)$ every optimal code splits
**9 and 9 at every bit**. Shortening once and twice gives two further
improvements over [Litjens, Table 1](https://arxiv.org/pdf/1606.06930#page=11).

| $(B,t,d)$ | Previous upper bound | Upper bound here |
| --- | ---: | ---: |
| $(7,6,7)$ | 41 | 36 |
| $(8,6,7)$ | 74 | 72 |

## From a code to a completion problem

[RowDeletion.lean](../../TruthMines/MixedHammingCodes/RowDeletion.lean)
uses the definitions and shortening theorem of
[BinarySections.lean](../../TruthMines/MixedHammingCodes/BinarySections.lean).
The Lean kernel checks all five constructions unconditionally. The upper
bounds and the balance statement in Lean take the corresponding
`NoCompletion B t d n r` hypothesis below. The separate integer verifier
[completion.hpp](completion.hpp) checks these five finite hypotheses.
For scale, just one of the searches involves eleven rows chosen from
$2^7 3^6 = 93{,}312$ words before symmetry reduction.

Fix a bit. Choose $n$ rows with the same value there. Move that bit to
the front, flip it to zero if necessary, and delete it from these rows.
The result is a **base** of length $b+t$ where $b=B-1$, still at minimum
distance $d$. In contrast to the [opposite-section problem](../mixed-code-sections),
the $r$ further rows can each independently use **either value** of the
distinguished bit. `NoCompletion` excludes every such base and extension
of sizes $n,r$.

In any code of size at least $n+r$, a bit value occurring at least $n$
times would give the forbidden configuration by choosing any $r$ rows
outside those $n$. Thus both values occur at most $n-1$ times. Since
$r<n$, a code larger than $2(n-1)$ would meet the threshold, giving a
contradiction. In the first case even size 18 meets the threshold, so
both counts must be nine. For shortening, the two parts obtained by
fixing an additional bit each have size at most the preceding upper bound.

| $(B,t,d)$ | $n$ | $r$ | Excess bound $E$ | Search leaves | Base orbits | Largest extension |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [$(6,6,7)$](five-bits-six-trits.txt) | 10 | 8 | 8 | 7,072 | 1,437 | 7 |
| [$(10,3,7)$](nine-bits-three-trits.txt) | 9 | 8 | 9 | 2,592 | 163 | 7 |
| [$(12,2,7)$](eleven-bits-two-trits.txt) | 11 | 10 | 25 | 269,896 | 18,219 | 9 |
| [$(13,1,7)$](twelve-bits-one-trit.txt) | 9 | 8 | 15 | 14,908 | 242 | 7 |
| [$(8,6,8)$](seven-bits-six-trits.txt) | 11 | 10 | 10 | 98,420 | 11,974 | 9 |

## Why the base search is exhaustive

**Deletion order.** Give each pair of rows weight equal to its distance
minus $d$. All weights are nonnegative. In a column with symbol counts
$c_i$, the number of differing unordered pairs is $(n^2-\sum_i c_i^2)/2$.
Balancing the counts maximizes this. Summing over the columns bounds
the total weight by

$$
E = b\lfloor n^2/4\rfloor + t\lfloor n^2/3\rfloor - d\binom n2.
$$

On $k$ rows with total weight $e$, delete a row of largest incident
weight. Break ties by the lexicographically largest histogram of ternary
distances to the rows, comparing counts from distance $t$ down to zero.
Any remaining tie is allowed. At least $2e/k$ weight disappears by
averaging. The factor $(k-2)/k$ for the remaining weight telescopes.
In reverse deletion order every prefix of $\ell$ rows therefore has
total weight at most

$$
\left\lfloor E\,\frac{\ell(\ell-1)}{n(n-1)}\right\rfloor.
$$

`Search::extend` builds this order, starting at one all-zero row.
It tests the displayed bound and verifies that the newest row is a
permitted deletion from the enlarged prefix. The histogram fits in
base 16 since there are at most eleven rows. Including the row itself
adds the same count at distance zero to every histogram.

**Candidates.** Maintain each remaining word's total weight against
the prefix. Discard a word if it violates minimum distance or if its
weight already exceeds the remaining budget. If $h$ more words are
needed, their contribution is at least the sum of the $h$ smallest such
weights, even ignoring their mutual pairs. Stop if that sum exceeds the
budget or fewer than $h$ words remain.

**Symmetries.** One can permute rows, permute columns within each
alphabet, and rename symbols independently in each column. Every
coordinate or symbol operation extends to the whole space by fixing the
distinguished bit. These operations preserve total and ternary distances.
For any row order, rename the symbols of each column in order of first
appearance and sort the columns lexicographically within each alphabet.
The first row becomes zero. Each next row must keep its digits sorted
within runs of equal column prefixes and avoid 2 in all-zero ternary
columns. The masks `equal` and `zero` impose precisely these tests.
They apply only to the next row. A word failing them can still occur later.

Through six rows the checker keeps one prefix per orbit within each
search. To see why this is safe, transport the unbuilt tail of a valid
base by an isometry taking its current prefix to the retained row set.
The order of the already built rows has no effect on future deletion
tests or weights. Restore column normalization by permuting unused
symbols and columns with identical prefixes. These operations leave
the retained prefix unchanged. Thus every continuation is still
represented up to isometry.

For distance eight three searches divide the distinct five-row prefixes
cyclically in the same deterministic enumeration. Their orbit tables
at size six are local, so the leaf count includes some repetitions.
At size $n$ every leaf must match a supplied representative. The checker
also rejects duplicate representatives and requires every one to occur.

`Base::equivalent` either matches the same unordered row set directly
or tries row permutations and compares the full normalized columns.
The distance lists and checksum used to narrow the permutation search
are invariant under the allowed operations. The checksum sums over
column pairs, using the alphabet types, sizes and intersection size of
the two symbol classes containing the selected row. A collision can
only cause additional comparisons. No hash match suffices for acceptance.

## Certificates and maximum extensions

Each line gives $n$ base words, a vertical bar, and a largest extension.
Put $U=2^b3^t$. Each decimal integer represents

$$
aU + 2^b z + x,
$$

where $a$ is the distinguished bit, $x$ has $b$ binary digits and $z$
has $t$ ternary digits, least significant digit first in each block.
The base always has $a=0$. The checker validates the ranges, row counts
and all pair distances in each supplied witness.

For each representative, scan every residue from $0$ to $U-1$. If its
minimum distance to the base is at least $d-1$, include the full word
with $a=1$. If at least $d$, also include the one with $a=0$. Join two
included words exactly when their full distance is at least $d$. The
ternary distance is half the XOR weight of the two one-hot encodings.

A completion is a clique. To rule out a clique one larger than the
witness, `Graph::clique` tries every possible first vertex in a fixed
order and recurses on its remaining neighbours. It stops a branch when
there are too few vertices. This proves the claimed maximum for each
representative, all strictly below $r$. The wrappers also check the
leaf count and the entire distribution of maxima against [replay.py](replay.py).

## Reproduction

Run from the repository root with Lean, Python 3 and a C++20 compiler
(`g++`). The scripts build in temporary directories.

```sh
lake build TruthMines.MixedHammingCodes.RowDeletion
python3 -E -B tools/verify_lean.py --compiled TruthMines/MixedHammingCodes/RowDeletion.lean
python3 -E -B -O experiments/mixed-code-row-deletion/verify_distance_seven.py
python3 -E -B -O experiments/mixed-code-row-deletion/verify_distance_eight.py
python3 -E -B -O experiments/mixed-code-row-deletion/test_completion.py
```

Tests decode every witness separately in Python, corrupt certificates,
compare the base search with small exhaustive subset and row-permutation
enumerations, and check clique sizes against brute force. They include
a partial final block of 32 residues and graphs crossing 64-bit boundaries.
