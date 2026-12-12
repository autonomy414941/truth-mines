# Mixed codes with four ternary coordinates at distance seven

For unrestricted codes with $B$ bits and $t$ trits, let $N(B,t,d)$ be the
largest size at minimum Hamming distance at least $d$. We narrow two
intervals from [Brouwer's table](https://aeb.win.tue.nl/codes/23codes.html#d7).
Both previous upper bounds are in
[Litjens, Table 1](https://arxiv.org/pdf/1606.06930#page=11).

| $(B,t,d)$ | Previous interval | Here |
| --- | ---: | ---: |
| $(9,4,7)$ | 18–23 | **18–20** |
| $(10,4,7)$ | 28–41 | **28–40** |

For $(9,4,7)$ the maximum is **exactly 18** under the additional condition
that some bit takes a common value on at least eleven words. Thus every
19-word code would have to split 10 and 9 at every bit, and every
20-word code would have to split 10 and 10. Whether either size is
attainable remains open here.

## Proof

Choose eleven rows on which a distinguished bit is constant. Flip it
to zero if needed and delete it from these rows to get an eleven-row
base in eight bits and four trits. The certificate checks that at most
seven more words can be added in the full space. These may use either
bit value, independently for each word.

Consequently any code of size at least 19 has at most ten occurrences
of each value in each binary coordinate, giving the bound 20. Fixing
each value of an additional bit yields two codes of size at most 20,
giving 40 in ten bits.

[FourTrits.lean](../../TruthMines/MixedHammingCodes/FourTrits.lean)
checks an attaining 18-word code and its 11–7 split by kernel reduction.
It proves the upper bounds and the necessary balance at size 20 from
`NoCompletion 9 4 7 11 8`, defined in
[RowDeletion.lean](../../TruthMines/MixedHammingCodes/RowDeletion.lean).
The finite hypothesis is verified outside Lean by
[four_trits.cpp](four_trits.cpp) using the
[orbit and completion checker](../mixed-code-row-deletion/completion.hpp).

## Exhaustion and certificate

Use the [row deletion argument](../mixed-code-row-deletion) with total
excess at most

$$
8\lfloor 11^2/4\rfloor + 4\lfloor 11^2/3\rfloor - 7\binom{11}2=15.
$$

Here `generate` recomputes incident excesses directly from the prefix.
It starts with zero and keeps every word at distance at least seven
from all rows so far. A proposed next row must satisfy the following.

1. The columns remain sorted within each alphabet and symbols are
   named in order of first appearance. These tests are reapplied to
   the next row only.
2. On $k$ rows after the addition, the sum of pair distances minus
   $7\binom{k}{2}$ is at most $15k(k-1)/110$.
3. The new row maximizes incident excess on these $k$ rows, breaking
   ties by the largest histogram of ternary distances read from four
   down to zero. This is precisely an allowed reverse deletion step.

Through six rows `visit` keeps one prefix per orbit. At eleven rows
many deletion orders yield the very same set of words. The checker
sorts the eleven integers and caches the full tuple. Of 3,420,430
leaves there are 433,582 distinct sets. Each must match one of the
7,212 supplied representatives by an exact isometry. The checker
rejects missing, duplicate and unused orbits.

Each line of the [certificate](eight-bits-four-trits.txt) gives the
base, a vertical bar, and a largest extension. The word $20736a+256z+x$
encodes the distinguished bit $a$, eight binary digits of $x$ and
four base-three digits of $z$, with least significant digits first.
The verifier checks pairwise distances, enumerates all possible
additional words, and excludes a clique one larger than each witness
in the graph joining words at distance at least seven.

| Maximum number of further rows | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Orbits | 2 | 44 | 569 | 4,801 | 1,356 | 440 |

## Reproduction

Run from the root with Lean, Python 3 and `g++` supporting C++20.

```sh
lake build TruthMines.MixedHammingCodes.FourTrits
python3 -E -B tools/verify_lean.py --compiled TruthMines/MixedHammingCodes/FourTrits.lean
python3 -E -B -O experiments/mixed-code-four-trits/verify_four_trits.py
python3 -E -B -O experiments/mixed-code-four-trits/test_four_trits.py
```
