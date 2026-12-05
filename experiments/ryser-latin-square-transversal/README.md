# Integer weights on Latin squares

For unsigned transversals under prime-order symmetry and near cyclic squares,
see [Transversals under prime-order symmetry](AUTOTOPISMS.md).

Every Latin square admits a near 1-weight with any prescribed missing row
and column. A Latin square has no odd integer weight exactly when its rows,
columns and symbols can be grouped into odd-sized blocks whose pattern is
the addition table of an even cyclic group. In the latter case the cyclic
group can be taken to have order equal to the largest power of two dividing
the order of the square.

These answer questions (ii) and (i), respectively, in §5 of [Kyle Pula,
*A Generalization of Plexes of Latin Squares*](https://arxiv.org/abs/1008.0176).
An integer weight may be negative. A transversal requires cell weights in
$\{0,1\}$, so the results below leave both Ryser's and Brualdi–Stein's
transversal conjectures open.

## An integer margin criterion

Permute the row and column labels so that the square $L$ is reduced, with
$L(i,0)=L(0,i)=i$ for all $i$. Specifically, label the first row and column
by the symbol at their intersection and use their entries to label the
columns and rows, respectively. Call the intersection symbol $0$.

Let $A$ be the homomorphism from integer cell weights to row, column and
symbol sums. Its column for cell $(i,j)$ is $r_i+c_j+s_{L(i,j)}$, where
the three kinds of symbols denote distinct standard basis vectors of
$\mathbb Z^{3n}$. Write $g_i=s_0-s_i$ in the cokernel of $A$. The cells in
row and column $0$ give

$$
r_i=r_0+g_i,\qquad c_i=c_0+g_i,\qquad s_i=-r_0-c_0-g_i.
$$

Substituting into every cell relation gives $g_i+g_j=g_{L(i,j)}$.
Consequently the cokernel is $\mathbb Z r_0\oplus\mathbb Z c_0\oplus H$,
where $H$ is the abelian group on generators $g_i$ with relations
$g_0=0$ and $g_i+g_j=g_{L(i,j)}$. The maps in both directions are given by
the displayed identities and $g_i=s_0-s_i$, so this substitution preserves
the integral presentation.

The set of labels $\{g_i\}$ is all of $H$. It contains zero, is closed
under addition by the cell relations, and contains $-g_i$ because row $i$
contains symbol $0$. Translation by $g_i$ permutes the multiset of labels
since row $i$ is a permutation of the symbols. As the labels fill $H$,
each element occurs with the same multiplicity $q=n/|H|$.

For row margins $u_i$, column margins $v_i$ and symbol margins $w_i$,
their joint class in the cokernel is zero exactly when the three totals
are equal and

$$
\sum_i (u_i+v_i-w_i)g_i=0\quad\text{in }H.
$$

This gives both necessity and sufficiency for integer cell weights since
the weights range over the domain of $A$. In particular, one can find
weights by integral elimination on the incidence columns.

## Odd weights and block patterns

Put $D=\sum_i g_i=q\sum_{h\in H}h$. A constant margin $k$ is attainable
exactly when $kD=0$. Pairing each $h$ with $-h$ reduces the group sum to
the sum of the subgroup $H[2]=\{h:2h=0\}$. In this vector space over
$\mathbb F_2$, the sum is zero in dimension zero or at least two. In
dimension one it is the unique nonzero element. Thus $D$ is always
killed by two. It is nonzero precisely when $q$ is odd and $H$ has a
unique involution.

If there is no odd weight, the finite abelian group $H$ has a nontrivial
cyclic 2-primary factor. Project the labels onto that factor,
$\mathbb Z/2^a\mathbb Z$. Each fiber has size $n/2^a$, which is odd
because $q$ and the odd-primary factor of $H$ have odd order. Group
rows, columns and symbols by their projected labels. In block $(x,y)$
every entry has symbol label $x+y$. Each row and each column in this
block has $n/2^a$ distinct symbols, hence the block is itself a Latin
square on that entire symbol fiber. This is the claimed block pattern.

The converse is Pula's Theorem 4. Indeed, given an odd block size $q'$
and even cyclic order $m$, sum the row labels plus column labels minus
symbol labels against the weights cell by cell in $\mathbb Z/m\mathbb Z$.
The result is zero by the block pattern, yet constant margins $k$ give
$kq'\sum_{h\in\mathbb Z/m\mathbb Z}h=kq'(m/2)$. This is nonzero for
odd $k$.

## Prescribed holes

A near 1-weight has margin one at every row, column and symbol except
for one of each, where the margin is zero. Given missing row $i$ and
column $j$, a missing symbol $k$ is attainable precisely when

$$
D-g_i-g_j+g_k=0.
$$

All three totals are $n-1$. Since the labels fill $H$, there are
exactly $q$ choices of $k$ with $g_k=g_i+g_j-D$. The margin criterion
proves existence for every such choice. This also covers order one,
where the zero weight has the three required holes.

## Prior work and scope

The incidence presentation is the universal abelian group used for
partial Latin squares by [Cavenagh and Wanless](https://arxiv.org/abs/0807.2707)
and described by [Bonetta-Martin and McCourt](https://arxiv.org/pdf/1606.08122).
For full group tables its finite summand is ordinary abelianization,
also computed explicitly for net incidence matrices by [Eriksson,
Theorem 1](https://airr.science/papers/ARR-2026-64JGDXNGD9982R6P/).
Pula's Theorem 3 already proves existence of 2-weights and of 1-weights
in odd order. His Lemma 2 gives the near-weight obstruction in abelian
group tables. The argument here applies the integral presentation
to all three margins for arbitrary Latin squares and derives the two
conclusions above. The [odd-weight](https://github.com/tnflas/open-math-progress/issues/3)
and [near-weight](https://github.com/tnflas/open-math-progress/issues/4)
tracker entries state the same questions. Pula’s [dissertation abstract](https://digitalcommons.du.edu/etd/904/)
also lists integral weights among its topics. The dissertation text was
unavailable for comparison.

For the unsigned problem, [McKay, McLeod and Wanless](https://users.monash.edu.au/~iwanless/papers/numtransvDCC.pdf)
exhaustively verified full transversals through odd order nine.
[Best, Pula and Wanless](https://arxiv.org/abs/1911.05936) verified
near transversals through order eleven. The [order-eleven search](https://github.com/austinzhang2007/ryser-transversal-search)
reports specimens and does not certify order eleven.

## Replay

```sh
python3 -E -B -O verify.py
python3 -E -B -O verify.py --wrong-hole  # Expected exit 1
```

The replay compares the finite quotient prediction with exact integer
column-lattice membership for all reduced squares of orders one through
five and for larger group-table fixtures. It checks every hole triple
and tests a displaced feasible hole in the cyclic square of order six.
