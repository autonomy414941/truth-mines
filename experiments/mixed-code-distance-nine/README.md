# Four binary and ten ternary coordinates at distance nine

We prove $N(4,10,9)\le 19$ for unrestricted codes in the Hamming metric.
[Brouwer's mixed-code table](https://aeb.win.tue.nl/codes/23codes.html#d9)
lists 18–20 at distance 9, row 4, column 10. The new upper bound leaves
18 and 19 as the possibilities. The original
[Brouwer, Hämäläinen, Östergård and Sloane tables](https://neilsloane.com/doc/Me226.pdf)
cover lengths through 13. The distance-nine improvement in
[Litjens, Table 1](https://arxiv.org/pdf/1606.06930#page=11)
concerns one binary and thirteen ternary coordinates.

## Equality inside each binary half

[DistanceNine.lean](../../TruthMines/MixedHammingCodes/DistanceNine.lean)
reduces the bound to the finite proposition `NoBalancedArray`. Restrict
a putative counterexample to twenty words. Call the rows sharing one
specified value of a specified bit a *half*. Within a half only three
binary and ten ternary positions contribute to distances.

For $m$ rows, a column with symbol counts $n_a$ contributes
$\sum_a n_a(m-n_a)$ to the ordered distance sum. The two cases give

| Rows | Minimum required | Maximum possible |
| ---: | ---: | ---: |
| 11 | $11\cdot10\cdot9=990$ | $3\cdot60+10\cdot80=980$ |
| 10 | $10\cdot9\cdot9=810$ | $3\cdot50+10\cdot66=810$ |

No half contains eleven rows, so each has ten. Equality forces all
remaining bits to split each half five to five and each ternary column
to have counts 4, 3, 3 there. Every two distinct rows sharing any bit
have distance exactly nine. These are precisely the conditions used by
the certificate. Pairs with complementary binary patterns may be left
unconstrained.

## Exhausting the columns

[verify_columns.py](verify_columns.py) checks `NoBalancedArray` outside
the Lean kernel. It works with integer histograms to avoid a direct
search over $3^{20}$ assignments for even one labelled ternary column.

A binary table $n$ counts the rows with each four-bit pattern, indexed
from 0 to 15. The first two bits have table $(5,5,5,5)$. For each new
bit, split each old entry into its two nonnegative parts in every way
that puts ten rows on each side and five in each cell with any previous
bit. The checker verifies that all 96 tables are covered by three
representatives under coordinate permutations and bit flips.

For a ternary symbol let $v_i$ count rows of binary pattern $i$ carrying
that symbol. Every entry lies between 0 and $n_i$. In each of the eight
halves the entries sum to 3 or 4. Thus the symbol occurs 6, 7 or 8 times,
and the only possible size triples are $(6,6,8)$ and $(6,7,7)$.
Enumerate every such histogram and every triple summing to $n$, sorting
equal-size blocks. This forgets the ordering of rows within each pattern,
which has no effect on any of the scores below.

## Four integer inequalities

For $i\le j$, count unordered pairs of distinct rows with binary patterns
$i,j$. In a block with histogram $v$ this count $P_{ij}(v)$ is $v_i v_j$
for different patterns and $\binom{v_i}{2}$ for equal patterns. A ternary
column with blocks $u,v,w$ contributes
$P_{ij}(u)+P_{ij}(v)+P_{ij}(w)$ agreements. Let $A_{ij}$ be their sum
over all ten columns. When $i,j$ share a bit, their binary distance
$d_B(i,j)$ forces

$$A_{ij}=(1+d_B(i,j)) P_{ij}(n).$$

The four weight lists in the checker were found by integer optimization.
Each specifies a linear combination of pair counts by giving coefficients
for representatives under bit permutations. The checker expands the
lists, fixing the high bit for `SINGLE` and `TRIPLE_BOUND`. It evaluates
the score on **every** column and substitutes the known agreement totals
above. The optimization software plays no role in verification.

Write $X_b=A_{b,15-b}$ for $b$ in $\{1,2,4,8\}$, using the smaller
index first in the subscript. The minimum score per column gives a lower
bound on the ten-column score by multiplication by ten.

| Table | Weights | Columns | Minimum per column | Ten-column score |
| --- | --- | ---: | ---: | ---: |
| `EVEN` | `EVEN_BOUND` | 2,932 | 0 | $-1$ |
| `TRIPLE` | `TRIPLE_BOUND` | 2,390 | 1 | $9$ |
| `MIXED` | `SINGLE` | 17,699 | 3 | $17+2X_8$ |
| `MIXED` | `TOTAL` | 17,699 | $-14$ | $-113-\sum_b X_b$ |

The first two rows are immediate contradictions. In the last case
$2X_8\ge 13$, so $X_8\ge 7$ by integrality. The multiplicities of
`MIXED` are invariant under every permutation of the bits. Applying the
same inequality with each bit distinguished in turn gives
$\sum_b X_b\ge 28$. The last row gives $\sum_b X_b\le 27$.
This excludes the final table.

## Reproduction

Run from the repository root with the project toolchain and Python 3.10
or later. The certificate and tests use only the standard library.

```sh
lake build TruthMines.MixedHammingCodes.DistanceNine
python3 -E -B tools/verify_lean.py --compiled TruthMines/MixedHammingCodes/DistanceNine.lean
python3 -E -B -O experiments/mixed-code-distance-nine/verify_columns.py
python3 -E -B -O experiments/mixed-code-distance-nine/test_columns.py
```

The tests check the binary margins, corrupt one weight, and independently
reproduce all column sets by colouring the two labelled halves of ten
rows separately and joining their symbol counts on the remaining bits.
