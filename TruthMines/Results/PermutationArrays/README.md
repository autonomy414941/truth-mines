# Permutation arrays just above square lengths

Let $M(n,d)$ be the largest size of a set of permutations on $n$ symbols
with pairwise Hamming distance at least $d$. At $d=n-1$ any two different
rows agree in at most one position. [Statement.lean](Statement.lean) defines
`HasArray n m` (and states all `Claim.*` propositions proved in [Solution.lean](Solution.lean)) using an actual finite set of $m$ permutations of `Fin n` and
a count of unequal entries.

For distance $q-2$, [reciprocal permutations](ReciprocalBounds.md) give
$M(q,q-2)=\Omega(q^2\log q)$ for prime powers $q\equiv5\pmod6$,
with a stronger bound for odd powers of five.

[Permutation arrays just above prime powers](PrimePowerOffsets.md) gives
a bound with leading term $p^{3/2}$ at length $p+1$ for primes $p$, and
a bound of order $q^{3/2}$ at every fixed positive offset above arbitrary
prime powers $q$. The stronger square case is developed below.

For every prime power $q$ and integer $r$ with $2\le r$ and $2r\le q+1$,
[`quadratic_extension`](Solution.lean) (proved in [Quadratic.lean](Quadratic.lean)) gives

$$
M(q^2+r,q^2+r-1)\ \ge\ q(q^2-1)+M(r,r-1).
$$

The Lean implication accepts **any** witness of `HasArray r m`. Translations
give $m=r$ for all such offsets. Affine permutations give $m=r(r-1)$ when
$r$ is a prime power. For $r=2$ and every prime power $q\ge4$,
[`quadratic_pair`](Solution.lean) (proved in [Insert2Symbols.lean](Insert2Symbols.lean)) strengthens the bound to

$$
M(q^2+2,q^2+1)\ \ge\ q(q^2-1)+6.
$$

## Comparison with earlier constructions

Bereg and Dukes discuss the earlier one-symbol bound
$M(q^2+1,q^2)\ge q^3+q^2$ and prove an idempotent variant in
[Section 4, Theorem 4.1](https://arxiv.org/pdf/1902.04153#page=6).
Here each further symbol requires the minimum distance to increase as well.

The parallel construction of Bereg, Mojica, Morales and Sudborough in
[Section 4.2, Theorem 7](https://arxiv.org/pdf/1804.08252#page=13)
requires distance at least $d$ within each old block and at least $d-2$
between blocks for two insertions. At the target $d=q^2+1$ two rows of
length $q^2$ cannot satisfy that internal hypothesis. Their two position
classes in each block are also disjoint, as are their two symbol classes.
Here the old rows within a block have distance $q^2$. The supports for
different insertions can meet at a center. Controlling the total number of
new agreements allows both changes.

### 36 strict improvements

The comparison column comes from Bereg, Miah and Islam,
[Section 6, Table 1, pp. 14–15](https://arxiv.org/pdf/2612.06826#page=14)
(arXiv:2612.06826v1). The entry in row $10t$ and column $j$ applies to
$n=10t+j$. Both columns below are lower bounds for $M(n,n-1)$.
[`table_improvements` and `distinct_lengths`](Solution.lean) (proved in [Improvements.lean](Improvements.lean)) check
the new arrays, the strict numerical comparisons, and the number and
distinctness of lengths in the range from 3 to 600. The identification of
the comparison numbers with the source table is a bibliographic check.

| Length $n$ | $q$ | $r$ | Table 1 | Here |
| ---: | ---: | ---: | ---: | ---: |
| 52 | 7 | 3 | 260 | 342 |
| 66 | 8 | 2 | 455 | 510 |
| 85 | 9 | 4 | 595 | 732 |
| 86 | 9 | 5 | 595 | 740 |
| 123 | 11 | 2 | 738 | 1326 |
| 124 | 11 | 3 | 744 | 1326 |
| 171 | 13 | 2 | 1368 | 2190 |
| 172 | 13 | 3 | 1368 | 2190 |
| 175 | 13 | 6 | 1225 | 2202 |
| 259 | 16 | 3 | 3108 | 4086 |
| 260 | 16 | 4 | 3108 | 4092 |
| 261 | 16 | 5 | 2088 | 4100 |
| 262 | 16 | 6 | 2096 | 4098 |
| 291 | 17 | 2 | 1746 | 4902 |
| 292 | 17 | 3 | 1752 | 4902 |
| 295 | 17 | 6 | 1770 | 4914 |
| 296 | 17 | 7 | 2072 | 4938 |
| 297 | 17 | 8 | 2970 | 4952 |
| 298 | 17 | 9 | 2980 | 4968 |
| 363 | 19 | 2 | 2541 | 6846 |
| 364 | 19 | 3 | 2548 | 6846 |
| 365 | 19 | 4 | 3650 | 6852 |
| 366 | 19 | 5 | 2555 | 6860 |
| 369 | 19 | 8 | 5535 | 6896 |
| 370 | 19 | 9 | 5535 | 6912 |
| 371 | 19 | 10 | 5565 | 6889 |
| 531 | 23 | 2 | 7965 | 12150 |
| 532 | 23 | 3 | 7965 | 12150 |
| 533 | 23 | 4 | 6396 | 12156 |
| 534 | 23 | 5 | 6396 | 12164 |
| 535 | 23 | 6 | 8025 | 12162 |
| 536 | 23 | 7 | 8025 | 12186 |
| 537 | 23 | 8 | 8055 | 12200 |
| 538 | 23 | 9 | 8055 | 12216 |
| 539 | 23 | 10 | 8085 | 12193 |
| 540 | 23 | 11 | 8085 | 12254 |

[SmallArrays.lean](SmallArrays.lean) checks the auxiliary arrays at
$r=6$ and $r=10$ by kernel evaluation. The 18 rows on six symbols came from
a clique search. The 49 rows on ten symbols implement the construction of
[Janiszczak and Staszewski, Theorem 5(1)](https://citeseerx.ist.psu.edu/document?doi=3cf275733b38125cb7fb84853cb0bf562bf78d73&repid=rep1&type=pdf#page=5).
Both auxiliary sizes are known.

[Affine contraction](Contraction.md) improves eight more entries in
the same table at lengths one below a prime.

## Why simultaneous insertion works

Work in a quadratic extension $E/K$ with $|K|=q$. Choose a generator $g$
of $E^\times$. For each $a\in K$ take the slope $A_a=a$ if $a\ne0$,
and $A_0=g^2$. Write $c_a=ga$ and $d_a=\lambda(a)$ for any permutation
$\lambda$ of $K$. Block $a$ consists of the old rows

$$
f_{a,b}(x)=A_a(x-c_a)+d_a+b,\qquad b\in E^\times.
$$

For $0\le j<r$ take $U_j=g^{2j}K$ and $V_j=g^{2j+1}K$.
[Directions.lean](Directions.lean) proves that $A_a U_j$ and $V_k$
intersect only in zero for every $j,k$. The exceptional slope advances
the direction index by two modulo $q+1$. Solve
$v_j=A_a u_j+b$ with $u_j\in U_j$ and $v_j\in V_j$.
Replace the entry at $c_a+u_j$ by the new symbol $j$ and put the displaced
value $d_a+v_j$ in new position $j$.

* A collision of insertion positions for different symbols would force
  both relative coordinates to vanish, contradicting $b\ne0$.
* For a fixed $j$, both the possible positions and the possible displaced
  values are disjoint across blocks. Distinct slopes allow at most one old
  agreement.
* Within one block the old words disagree everywhere. Two rows using the
  same position for $j$ have translation difference in $V_j$. If the
  displaced values agree, the difference lies in $A_a U_j$. These $2r$
  directions are distinct, so only one agreement can arise.

[Quadratic.lean](Quadratic.lean) uses a spare slope $g$ with a different
intercept for each row of the auxiliary array. These rows keep the two
alphabets separate. Their only possible mutual agreements come from the
auxiliary array.

For two new symbols, [Insert2Symbols.lean](Insert2Symbols.lean) instead selects
four distinct blocks indexed by pairs of bits $(t,i)$. Each contributes
one zero-translation row. Exchange only the center with new position $i$
after translating the new symbols by $t$. Each new-position/new-symbol
cell occurs once in these four rows. Choose $\lambda$ to swap the two
indices $a,c$ with $t=1$ and fix all others. The two further rows use
$x/g$ and $a+c-x/g$ on $E$ and translate the bits by 0 and 1 respectively.
For matching bit translations the only possible old agreement with an
exchanged row is exactly at its removed center.

## Sharpness for fully inserted rows

[`ParallelInsertion`](Statement.lean) allows any number of blocks on a
finite field $E$ of size $q^2$. Each block starts from distinct output
translates of a fixed permutation. Every row inserts all $r$ symbols at
distinct old positions. For each symbol separately, its position supports
are disjoint across blocks, and so are its displaced-value supports.
The final rows must have at most one agreement per pair.

For $q\ge3$ and $r\ge2$, [`parallel_insertion_bound`](Solution.lean) (via `HasParallelInsertion.bound` in [InsertionRange.lean](InsertionRange.lean))
gives at most $q(q^2-1)$ such rows. For prime powers $q\ge3$,
[`parallel_insertion_iff`](Solution.lean) (proved in [InsertionRange.lean](InsertionRange.lean)) proves that this size is
attainable exactly when $2r\le q+1$. This upper bound concerns only the
fully inserted rows under the stated hypotheses. The additional rows in
the lower bounds use partial exchanges or keep the alphabets separate.
The unrestricted maxima $M(n,n-1)$ may be larger.

The key step in [BlockBound.lean](BlockBound.lean) uses two new symbols.
Let $a,b$ denote their respective sums of position and value support sizes
in a block of size $s$. Any two of the four columns distinguish rows, so
$4s\le \min(a^2,b^2)$. If $s=q^2$ and $a+b\le4q$, both position-value
rectangles are full. Suppose two rows have the same difference of
displaced values. For each symbol take a row realizing the second row's
position and the first row's value. The equality of differences forces
the two chosen rows to have the same translation. The two value columns
then recover the first row and the two position columns recover the
second, so the original rows coincide. This would inject $q^2$ rows into
the nonzero differences in $E$. Thus a full block costs at least $4q+1$.

For $q\ge5$ this gives $4qs\le(q^2-1)(a+b)$ in every block. For a smaller
block with $a+b\ge4q$ use $s\le q^2-1$. If $a+b<4q$ and $a\le b$, then
$q a\le 2(q^2-1)$ and $4s\le a^2$ give the same inequality. The four
support sizes sum to at most $4q^2$ over all blocks. For $q=3,4$, use
$(4q+1)s\le q^2(a+b)$ and round down after summing.

For the range restriction, [`ParallelInsertion.agreement_bound`](InsertionRange.lean)
counts ordered pairs agreeing in the $2r$ columns. Cauchy–Schwarz gives
a lower bound per column. Every other row that agrees with a fixed row
belongs to its block and contributes at most once. For $m>0$ rows on
an old alphabet of size $N$ this gives

$$
2rm+N\le N(N+2r).
$$

At $N=q^2$ and $m\ge q(q^2-1)$ this forces $2r\le q+1$ for $q\ge3$.
