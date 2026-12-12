# When is the rounded covering bound attained?

At length four and radius two, the minimum size of a covering code is
**87 words over 16 symbols** and **135 words over 20 symbols**.
The common obstruction is Euler's 36 officers problem. In each case a
cover with one fewer word would give two orthogonal Latin squares of
order six.

## The equality criterion

Let $n \ge 3$ and $q \ge n-1$. Divide $q$ by $n-1$, writing

$$
q = a(n-1)+p = ab+(a+1)p, \qquad 0\le p<n-1, \qquad b=n-1-p.
$$

Put $M=a^2 b+(a+1)^2p$. [Haas, Quistorff and Schlage-Puchta, Theorem 7](https://www.mathematik.uni-rostock.de/storages/uni-rostock/Alle_MNF/Mathematik/Struktur/Lehrstuehle/Algebra/papers/Codes_via_Partitions.pdf#page=5)
prove $K_q(n,n-2)\ge M$. [Rodemich](https://doi.org/10.1016/S0021-9800%2870%2980018-7)
characterizes equality in the unrounded bound $q^2/(n-1)$, which can occur
only for $p=0$. The question here is whether the **larger** bound $M$ can
be attained when $p>0$.

Write $A(n,s)$ for the existence of an array with $s^2$ rows, $n$ columns
and $s$ symbols in which every ordered pair occurs exactly once in any
two distinct columns. This is the predicate `HasOA n s`.
[rounded_lower](RoundedBound.lean) and
[rounded_bound_iff_arrays](RoundedEquality.lean) together prove

$$
K_q(n,n-2)=M \quad\Longleftrightarrow\quad
A(n,a)\ \land\ (p>0\Rightarrow A(n,a+1)).
$$

In Lean, `HasCoveringBound q n R M` means that some finite set of at most
$M$ words covers all words within Hamming radius $R$. In particular the
negative results quantify over arbitrary codes, including nonlinear ones.

## Why both orders are forced

1. **Look for an uncovered word.** Each column partitions the codewords by
   symbol. Choosing one cell in each column, all disjoint, gives a word
   agreeing with each codeword at most once. Such a transversal contradicts
   covering at radius $n-2$.
2. **Control the cost of a choice.** In [Transversal](Transversal.lean)
   a cell of size $m$ has weight $\max(2a+1-m,0)$. At most $M$ rows give
   each column weight at least $a(a+1)(n-1)$. Choosing a smallest cell
   deletes weight at most $m\max(2a+1-m,0)\le a(a+1)$ from every other
   column. A choice smaller than $a$ would give strict surplus everywhere,
   enough to finish the transversal.
3. **Separate the two sizes.** With every cell of size at least $a$,
   counting forces at least $ab$ cells of size $a$ per column. A transversal
   of $b+1$ such cells would extend to all columns. If $p>0$, each remaining
   column would still have at least $(a+1)(p-1)+1$ symbols and enough weight
   to finish. For $p=0$ the transversal would already be complete.
   [UniformPartitions](UniformPartitions.lean) shows that failure forces
   exactly $ab$ small cells per column. Each small cell meets $a$ distinct
   small cells in any other column. Hence every other cell has size $a+1$,
   and a transversal of $p+1$ large cells could be combined with $b$ small
   cells. [RoundedBound](RoundedBound.lean) proves both failures.
4. **Read off the arrays.** Within either size $s$, two available cells
   from different columns meeting a common cell in a third column must
   intersect. Otherwise, after choosing one of the disjoint cells, the
   other could no longer delete $s$ available symbols in that third column.
   [OrthogonalArray](OrthogonalArray.lean) uses this triangle property to
   isolate $s^2$ rows using at most $s$ symbols in every column. Any two
   columns distinguish the rows, so every pair occurs exactly once.
5. **Construct covers in the other direction.** Partition the alphabet
   into $b$ groups of size $a$ and $p$ of size $a+1$. Use an array on each
   group. Some two coordinates of any word belong to the same group, so
   a row agrees in both. The construction also works for arrays with
   repeated pairs, as long as every pair occurs.

## Consequences for the tables

For $s\ge2$, $A(n,s)$ implies $n\le s+1$ by `HasOA.columns_le`.
Thus for $n\ge4$ and $n-1<q<(n-1)^2$ the bound increases to at least $M+1$.
[StrictPartitionBounds](StrictPartitionBounds.lean) proves the whole range
and checks 32 specific exclusions in `excluded_partition_endpoints`.

Five further exclusions follow from $\neg A(4,6)$.
[OrderSixNormalization](OrderSixNormalization.lean) represents the
positions of each Latin symbol as a permutation. Making one permutation
the identity leaves two cycle types for the other permutation through the
origin. [OrderSixSearch](OrderSixSearch.lean) proves completeness of a
search over disjoint permutation graphs and checks both cases by kernel
reduction. This is a self-contained verification of the classical
order-six obstruction, also proved by [Stinson](https://www.math.uci.edu/~brusso/%5B40%5Dstinson1984.pdf).

The following comparisons use [Kéri's tables, pp. 6–8](https://old.sztaki.hu/~keri/codes/6-21_tables.pdf#page=6).
Each row is a theorem in [FourColumnBounds](FourColumnBounds.lean).

| Parameter | Table interval | Proved here | Lean theorem |
|---|---:|---:|---|
| $K_{16}(4,2)$ | 86–87 | **87** | `covering_number_sixteen_four_two` |
| $K_{17}(4,2)$ | 97–99 | $\ge 98$ | `lower_seventeen_four_two` |
| $K_{19}(4,2)$ | 121–123 | $\ge 122$ | `lower_nineteen_four_two` |
| $K_{20}(4,2)$ | 134–135 | **135** | `covering_number_twenty_four_two` |
| $K_{21}(5,3)$ | 111–114 | $\ge 112$ | `lower_twenty_one_five_three` |

For 16 symbols, groups of sizes $5,5,6$ give $25+25+37=87$ rows.
For 20 symbols, groups of sizes $6,7,7$ give $37+49+49=135$ rows.
The order-five and order-seven arrays use $x,y,x+y,x+2y$ modulo
the order. The 37 rows for order six are explicit. Lean checks all pair
requirements directly, without relying on the method used to find the rows.

These comparisons measure changes to the printed table. They do not assert
priority for every entry. In particular, [Patzdorf](https://doi.org/10.5281/zenodo.23214556)
reports $K_7(4,2)=19$ and [Florath](https://arxiv.org/abs/2606.16688)
proves $K_8(4,2)=23$. Theorem 6 of Haas, Quistorff and Schlage-Puchta
already gives $K_{13}(8,6)\ge26$ from the tabulated $K_{12}(7,5)\ge25$.
Florath has also deposited a [certificate bundle for the 16-symbol case](https://doi.org/10.5281/zenodo.20798745).
Its metadata describes proof files without specifying the bound certified.
The proof here does not depend on that bundle. [Marosi's Table 2](https://arxiv.org/pdf/2608.19872v3)
addresses different parameters.
