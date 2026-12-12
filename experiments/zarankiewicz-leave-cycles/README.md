# The equality case at order 33

A rectangle-free binary matrix of order 33 with six ones on every row and
column would be a symmetric configuration $33_6$.
[Kaski and Östergård, Theorem 1](https://ajc.maths.uq.edu.au/pdf/38/ajc_v38_p273.pdf#page=2)
already excluded it. We give an independent exhaustive check using the
cycle method of [Tripodo, Lemmas 2–5](https://hexagonmath.org/pdf/2611.00901v1).

The new application is **$195\le z(33;2)\le197$**. With $q=5$ and $s=2$,
[the Lean reduction](../../TruthMines/ZarankiewiczExtremalBounds/HalfOrderWindow.lean)
forces precisely these line sums at any weight at least 198.
[The lower witness](../../TruthMines/ZarankiewiczExtremalBounds/TwoSidedBrackets.lean)
is also checked in Lean. The finite nonexistence premise is checked outside
Lean by [verify_configuration.py](verify_configuration.py). The verifier
regenerates every case from the parameters, with no solver or input files.
Run it from the repository root with Python 3.10 or later.

~~~bash
python3 -E -B -O experiments/zarankiewicz-leave-cycles/verify_configuration.py
~~~

## Why the enumeration is exhaustive

Write $k=6$ and $n=k(k-1)+3$. For a candidate $M$, join two different rows
when they have **no** common one. This graph, the row leave, is a union of
cycles since every row meets exactly $k(k-1)$ others. The column leave is
defined dually. With their adjacency matrices $R,C$ we have

$$
MM^\top=(k-1)I+J-R,\qquad M^\top M=(k-1)I+J-C,\qquad RM=MC.
$$

The last identity follows by associativity and $JM=MJ=kJ$.
Since $x^\top R x\le2x^\top x$ by summing $2x_ix_j\le x_i^2+x_j^2$
over edges, $MM^\top$ is positive definite. So $R$ and $C$ are similar.
To see that their cycle lengths agree, take $P_0=2$, $P_1=X$ and
$P_{d+1}=XP_d-P_{d-1}$. On an $a$-cycle with cyclic shift $S$,
$P_d(S+S^{-1})=S^d+S^{-d}$. Its trace is $2a$ if $a\mid d$, zero
otherwise. Equality of traces determines the number of cycles of each
length successively for $d=3,\dots,n$.

### Quotient matrices

Order both sets of cycles by length. A block $B$ of size $a\times b$
satisfies $Z_aB=BZ_b$ for the cycle adjacencies $Z_a,Z_b$. Its row sums
are constant because each is the average of its two neighbours. The
column sums are constant by transposition. Call these $u,v$, so $au=bv$.
Also $P_b(Z_a)B=2B$, so a maximum in a column propagates along the orbit
of the shift by $b$ rows, in each orbit separately. Hence the block is
periodic in the rows with period $b$, and dually in the columns with
period $a$.

The verifier generates every partition into lengths at least three. In
each row cycle of length $a$ it tries all vectors of nonnegative block
row sums $u_j$ satisfying the following conditions, with column lengths $b_j$.

* Each $v_j=au_j/b_j$ is integral and $\sum u_j=k$.
* $\sum u_jv_j=a+k-3$. This counts intersections of one row with its
  own cycle, including itself with multiplicity $k$.
* For every earlier row cycle with block sums $w_j$, $\sum w_jv_j=a$.
  Every row there meets each of the $a$ rows once.
* If $a\nmid b_j$, periodicity repeats rows in the block, so $u_j\le1$.
  If $u_j,u_l>0$ with $j\ne l$, then $a\mid\operatorname{lcm}(b_j,b_l)$.
  Otherwise a nontrivial shift repeats rows in both blocks.

Within equal lengths we can sort both rows and columns of the quotient
in decreasing lexicographic order. A lexicographically largest matrix
read row by row among independent permutations has both properties.
The column test only compares columns whose prefixes still agree.

Exactly one such matrix survives for each of the following multisets,
and none for the other partitions.

| Cycle lengths | Quotients | Completions |
| --- | ---: | ---: |
| eleven 3-cycles | 1 | 0 |
| 3, 15, 15 | 1 | 0 |
| 11, 11, 11 | 1 | 0 |
| 33 | 1 | 0 |

### Lifting a quotient to binary blocks

Put $g=\gcd(a,b)$. By periodicity the block comes from a $g\times g$
array $X$ on residue classes. All surviving lengths are odd. The code
stops with an error on an unsupported nonzero block.

For odd $g$, every such block has the form

$$
B_{r,c}=\mathbf1_{c-\epsilon r\bmod g\in D},\qquad
\epsilon\in\{1,-1\},\qquad |D|=ug/b .
$$

Indeed $Z_aB=BZ_b$ implies that $X_{r+1,c+1}-X_{r,c}$ is unchanged by
$(r,c)\mapsto(r+1,c-1)$. It depends only on $r+c$. In coordinates
$(r+c,c-r)$, which are bijective modulo $g$, the increments by two in
the first coordinate therefore agree on every slice of fixed second
coordinate. Since two generates the cyclic group, the slices differ by
constants. If any slice is nonconstant, its binary range forces all
slices to coincide. Otherwise $X$ depends only on the second coordinate.

The verifier enumerates the supports $D$. A difference of one would put
adjacent columns together in a row. A repeated nonzero ordered difference
would give two common columns to distinct translates of a row. Both
are forbidden. Each row cycle can be independently rotated and reflected,
as can each column cycle. On adding a row cycle, use its symmetry at
one previously used incident column cycle, if available. Then use each
new incident column cycle's symmetry at its first nonzero block.
Each of these operations can set the sign to $+1$ and choose the least
translate of $D$ without changing earlier strips. All other blocks keep
both signs and all translates. This allows different orientations for
different blocks and imposes no global cyclicity assumption.

Finally the verifier forms all products of these choices, storing rows
as bit masks. It checks at most one intersection within the new strip
and exactly one with each earlier row. A completed matrix would make the
verification fail. The same search also recovers examples of orders 9
and 15 and checks their row sums, column sums and rectangle-freeness
directly. These are positive controls only.
