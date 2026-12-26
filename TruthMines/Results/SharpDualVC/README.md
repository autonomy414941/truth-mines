# Sharp dual VC dimension and Radon number for extremal classes

[Chase, Chornomaz, Hanneke, Moran and Yehudayoff (COLT 2024)](https://proceedings.mlr.press/v247/chase24a.html)
prove that a shattering-extremal class of VC dimension $d$ has dual VC
dimension and Radon number at most $2d+1$. Open Questions 2 and 3
([conference PDF](https://proceedings.mlr.press/v247/chase24a/chase24a.pdf),
pp. 6 and 8) ask whether each bound can be attained in every dimension.

[Solution.lean](Solution.lean) proves that **one extremal class attains
both bounds for every natural number $d$**. The theorem is
`TruthMines.Results.SharpDualVC.exists_sharp_extremal`. The separate questions
about maximum classes, which require equality in the Sauer–Shelah bound,
are outside this result.

## Construction

Set $m=2d+1$. List all $2^m$ subsets $B_i$ of an $m$-point set $X$ in any
order. Let $A_i$ be the smaller of $B_i$ and its complement. For each
increasing chain of nonempty subsets $S_0\subseteq S_1\subseteq\cdots$
of $X$, form a binary row. At column $i$, test $S_i\subseteq A_i$ and
reverse the answer if $A_i$ is the complement of $B_i$. Let $C$ be the
set of distinct rows.

On the constant singleton chains, column $i$ realizes exactly $B_i$, so
the dual VC dimension is at least $m$. For a primal lower bound, fix
$U\subseteq X$ of size $d+1$ and $a\in U$. Use the $d$ columns indexed by
$U\setminus\{p\}$ for $p\in U\setminus\{a\}$. The constant chain on
$\{a\}$ together with the points $p$ whose columns should read zero
realizes any labeling.

## Shattered sets and extremality

[Chain.lean](Chain.lean) works with arbitrary test sets and column
reversals. Call a test positive when containment holds, before any
reversal. For a nonempty shattered set $G$ of columns, all its test sets
share a point, by the all-positive labeling. For each $i\in G$, a
negative test at $i$ followed by positive tests on the rest of $G$
witnesses a point $p_i$ outside $A_i$ and inside every later $A_j$ on
$G$. The witnesses for all columns preceding the last are distinct and
lie in the last test set, together with the common point. Thus
$|G|\le |A_{\max G}|\le d$.

Map each shattered set $G$ to the row of the chain
$$S_i=\bigcap_{j\in G,\ j\ge i} A_j,$$
using $X$ for an empty intersection. Recover $G$ from this row by taking
the positive tests $i$ for which some point outside $A_i$ belongs to
**every later positive test set**. Indeed, $p_i$ works when $i\in G$,
since it belongs to all later $S_j$. If $i\notin G$, such a point would
belong to $S_i$, contradicting positivity. This injection from shattered
sets to rows, together with Pajor's reverse inequality in Mathlib, proves
extremality.

## The Radon upper bound

[Parameters.lean](Parameters.lean) uses Definitions 10–12 of the paper.
A nonempty set of rows has as its convex hull the rows of $C$ satisfying
all its unanimous labels. A dually shattered set is Radon independent
because a column separates the two sides of each nontrivial partition.

[Weights.lean](Weights.lean) and [Radon.lean](Radon.lean) give a direct
upper bound for the construction. Choose a generating chain for each row.
Encode it by $v_p=R^{-t_p}$, where $R=m^2+2$ and $t_p$ is the first index
at which $p$ enters the chain, or the number of columns if it never enters.
Write $M(v)=\sum_p v_p$ and $a_i=(m^2+1)R^i$. Then $1\le M(v)\le m$.

* On a positive test, $a_i v_p<M(v)$ for each $p$ outside $A_i$.
* On a negative test, $a_i\sum_{p\notin A_i}v_p>mM(v)$, since even one
  point of $S_i\setminus A_i$ has scaled weight at least $m^2+1$.

Decode any nonzero nonnegative combination $z$ of these vectors by
$S_i(z)=\{p:a_i z_p\ge M(z)\}$. These sets increase and are nonempty
since $a_i>m$. Each unanimous test survives decoding by the corresponding
linear inequalities above. In particular, for a unanimous negative test,
at least one of the at most $m$ outside points reaches the threshold.

A nontrivial linear dependence has coefficients of both signs by
positivity of mass. Splitting it by sign gives two combinations decoding
to the same row in both hulls, with zero coefficients assigned to either
side. Thus Radon-independent sets encode to linearly independent vectors
in $\mathbb Q^m$ and have size at most $m$. This also bounds the dual VC
dimension and proves both equalities without assuming either upper bound
from the paper.
