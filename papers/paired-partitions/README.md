# Deterministic grouped squares of read-once formulas

2026-12-30 · [Partition theorem](partitions.md) · [Circuit bounds](circuits.md) · [Lean claims](../../TruthMines/Results/PairedPartitions/README.md) · [Exact checks](check.py)

We construct a read-once arithmetic formula. On taking two copies, replacing each pair of letters in a block by a fresh independent variable can make the polynomial require superpolynomial size. Here the alphabet can be **smaller than every fixed power of the number of blocks**, and one can specify how much of the intended support survives at polynomial size. The lower bound allows arbitrary reuse and depth and holds over every computation field.

There are two ingredients. We characterize expansion for a family of partitions by explicit permutations. We then reuse one expanding component in a large number of places and charge the choices of actual positions inside the network. The first ingredient includes three Lean theorems. The second is a paper proof using the spectral results of [Zhu and Ren, v2](https://arxiv.org/abs/2612.29936v2). We have not independently verified all of those external results.

## 1. Partitions of nonzero triples

Each field element gives a partition into blocks of fifteen. For tags $l,r$ over $K=\mathbb F_{5^d}$ the superposed cliques expand with at least $|U|/4$ crossing edges on every set of at most half the vertices precisely when $r\ne l$ and $(r-l)^3$ generates $K$ over $\mathbb F_5$. Otherwise the union is disconnected. For prime $d$ the maximum pairwise compatible family of these tags has exactly $5^{d-1}$ members.

[Words of tags](partitions.md#4-expansion-and-words-of-tags) give polynomially many pairwise expanding partitions at any fixed polynomial exponent by increasing the constant block size. This derandomizes the [earlier grouped construction](../local-carving/expansion.md#3-a-polynomial-alphabet-grouped-square) on a sequence of orders, using larger blocks. The stronger quantitative result below uses only blocks of fifteen on **all** sufficiently large multiples of fifteen.

## 2. Two copies

Use $n$ blocks, $n$ a multiple of fifteen. Choose integers $w,T$ with
$$
 (\log_2 n)^{4/5}=o(w),\qquad w=O(\log n),\qquad
 2\le T,\qquad \log_2 T=o(w^{5/4}).
$$
Put $Q=2^w$ and $q=Q^{105}$. The source is
$$
 F=\sum_{j=1}^T\prod_{B\in\mathcal P_j}
              \sum_{a\in[q]}\prod_{i\in B}X_{i,j,a}.               \tag{1}
$$
Each $\mathcal P_j$ partitions $[n]$ into fifteens. The [choice of partitions](circuits.md#1-two-scales) is deterministic in time polynomial in the input and output variable counts. Each variable occurs once in (1), which can be evaluated with $O(nTq)$ binary operations.

For every pair of monomials take their ordered pair of letters at each block and use a new variable for that pair. The **grouped square** $F\boxtimes F$ is the sum of these monomials in
$$
 N=nT^2q^2
$$
variables. Each of the $T^2$ ordered tag sectors contains exactly $q^{2n/15}$ intended words, since the two labels on every group are chosen independently across the two partitions.

**Theorem.** With the indicated partitions, any binary arithmetic circuit with free affine inputs over any field needs
$$
 \boxed{\quad s\ \ge\ 2^{\Omega(w^{5/4})}\quad}
$$
even for matching **only** the set-multilinear coefficients. The remaining coefficients and degree are unrestricted, and projected Zariski closure is allowed. This remains true for any nonzero weights at the intended words and zero at the other selected words. The same bound holds on the one-hot promise at output degree $n+O(n/w^{1/4})$ with sufficiently small implicit constant. For computing the complete polynomial, including in ordinary border complexity, we have the stronger
$$
 s\ \ge\ 2^{\Omega(w^{3/2}/(\log w)^{1/4})}.
$$
Both bounds are superpolynomial in $N$. For instance take $w=\lceil(\log_2 n)^{9/10}\rceil$ and fixed $T$. Then $N=n^{1+o(1)}$ and the projected bound is $2^{\Omega((\log n)^{9/8})}$.

**Retention.** Count intended words with nonzero entries by $M$, and let $R$ be total support divided by $M$ when $M>0$. For some constant $c>0$, any polynomial-size circuit with $R\le Q^{cn/\sqrt w}$ satisfies
$$
 \frac{M}{T^2 q^{2n/15}}
 \ \le\ \frac1T+Q^{-cn/\sqrt w}.                                 \tag{2}
$$
This holds in the [three table and closure models](../local-carving/README.md#1-the-classification) with degree excess parameter $h\le cn/w^{1/4}$ where applicable. At $w=\Theta(\log n)$ and $T=n^{O(1)}$, for each fixed polynomial size bound one may replace $cn/\sqrt w$ and $cn/w^{1/4}$ throughout by $\eta n$ for some $\eta>0$.

The value $1/T$ is attainable with no spurious terms, by keeping precisely the equal-tag sectors. In (1) use a pair of symbols instead of a single symbol for each group. This is a formula of size $O(nTq^2)$ serving all three models.

Grouping is essential. Substituting outer products for the new tables gives the ordinary product of two easy polynomials. The hard task extends this computation to independent pair entries. These results make no assertion of unrestricted Boolean circuit hardness.
