# Covering density one for every prime-power alphabet

Let $q$ be a fixed prime power and $r$ a fixed positive integer. Write
$V_q(n,r)=\sum_{k=0}^r\binom nk(q-1)^k$ and let $K_q(n,r)$ be the
smallest number of closed radius-$r$ balls covering the words of length
$n$ over an alphabet of size $q$. We prove

$$
\lim_{n\to\infty}\frac{K_q(n,r)V_q(n,r)}{q^n}=1.
$$

In fact, for every $\varepsilon>0$ and all sufficiently large $n$ we
partition the words into at least $V_q(n,r)/(1+\varepsilon)$ classes
so that **every sphere of exact radius** $r$ meets every class.
The smallest class gives the upper bound. The lower bound counts all
possible changes of up to $r$ symbols per center.

[Statement.lean](Statement.lean) and [Solution.lean](Solution.lean) proves `all_lengths_partitions`,
`all_lengths_coverings` and `tendsto_minDensity` in
`TruthMines.Results.QaryPartitions`. The alphabet is any finite field.
The centers can be arbitrary subsets of the Hamming space. No
linearity of the resulting code is claimed.

## Context

[Krivelevich, Sudakov and Vu](https://doi.org/10.1109/TIT.2003.813490)
and [Shapiro, Theorem 1.1 and Corollary 1.2](https://arxiv.org/pdf/2605.19094#page=1)
study the limsup over all lengths. Shapiro obtains an upper bound
$(1+o_r(1))r\log r$ for general alphabets as the radius grows. Here
the limsup equals the counting lower bound for each fixed radius
whenever the alphabet size is a prime power. At $r=1$ the partition
gives the coupon-coloring direction of
[Chen, Kim, Tait and Verstraëte, Conjecture 1.3](https://arxiv.org/pdf/1404.6278#page=5)
for prime powers. The injective coloring question is separate.

The [binary construction](../HypercubePartitions/README.md) uses the
fact that a bit flip toggles parity. When $q>2$, no binary function
can toggle on every pair of different letters. It would also cost a
constant fraction of the available changes to use only one direction
per symbol. We use a large intermediate binary vector space $B$ and
exploit **all** its nonzero directions. Each position must support
these directions through a single additive map. This compatibility
constraint is the main new step.

## Finite additive construction

Fix $B$ and $r$. For arbitrarily large accuracy parameters $m$ we
construct a finite abelian group $G$ and $d$ additive maps
$w_i:B\to G$ with

$$
(d(|B|-1))^r\le (1+5/m)^r r!\,|G|.
$$

Every $g\in G$ is a sum of $w_i(a_i)$ at exactly $r$ distinct positions
with $a_i\ne0$. The plane and rank estimates come from the finite
binary template proof of [Guillaume Baud and the Left to Solve
contributors](https://github.com/lefttosolve2/open-math-agents/blob/84cb2dae964ed1dc2ec15751fc66c02cb14cee41/proofs/Green40.green_40.f_eq_one_for_all.lean)
as adapted in [Templates.lean](../HypercubePartitions/Templates.lean)
under the [Apache license](../HypercubePartitions/LICENSE-APACHE).

* [Heads.lean](Heads.lean) encodes a direction $a$ at position $i$
  by all pairs $(i,f)$ with $f$ a binary linear functional satisfying
  $f(a)=1$. This is injective on the labeled supports. Two nonzero
  directions at the same position share a functional, so disjoint
  encoded supports use disjoint physical positions. Summing random
  binary labels on the encoding gives additive maps to a group $Y$
  of heads. There are $\binom Dr (|B|-1)^r$ supports on $D$ positions.
  Each meets at most $\frac{r^2}{D}\binom Dr (|B|-1)^r$ others.
  The second-moment bound gives $|K|$ disjoint representations at
  almost every head, for a large field $K$ of characteristic two.
* [CompatibleRanks.lean](CompatibleRanks.lean) assigns each such
  representation a different slope in its head plane. At each position
  and in each plane there is at most one constrained direction.
  A prescribed map at any other nonzero direction extends by multiplying
  it by a linear functional equal to one there and zero on the
  constrained direction. This works independently in each plane.
  Thus, on a single representation, restriction from compatible families
  to unconstrained choices of the allowed maps is surjective. A finite
  group double count transfers the rank estimate to compatible families.
  The represented parts of the lines are disjoint at their common head.
* [Almost.lean](Almost.lean) chooses parameters so that at most a
  fraction $1/n$ of the targets are missed, with relative cost at
  most $(1+2/n)^r$. Here $n$ is an internal accuracy parameter.
* [Repair.lean](Repair.lean) embeds $B$ linearly in a larger field
  $F$ of characteristic two and replicates every position $|F|$ times.
  The extra syndrome is in $F^r$. Every nonzero direction rescales
  one row of a Vandermonde matrix by a nonzero scalar, so every
  previously covered target now reaches all extra syndromes.
  The reserve from the binary proof handles all missed targets using
  one fixed direction. Taking $n$ sufficiently large in terms of
  $m,r,|B|$ pays for this reserve.

## From additive maps to all lengths

[Blocks.lean](Blocks.lean) uses one column per projective point of a
$k$-dimensional space over the original alphabet and one zero column.
Its syndrome can be set to **any** of $q^k$ values, including the
current one, by changing exactly one symbol. Take $p+1$ such groups,
where $p$ is prime. Map each syndrome onto a scalar in $\mathbb F_p$
and a residue modulo $\ell$ with $p\ell\le q^k$. Sum the scalars
along the $p+1$ lines through the origin of a plane over $\mathbb F_p$
and add the residues separately. The required plane displacement picks
a line. That group can realize both changes, giving $p^2\ell$ labels.

Map these labels onto $B\times\mathbb F_t$ for another prime $t$.
[Lift.lean](Lift.lean) uses $d$ disjoint blocks with labels $(b_i,v_i)$
and distinct addresses $z_i\in\mathbb F_t$. The color is

$$
\left(\sum_i w_i(b_i),\quad
\left(\sum_i v_i z_i^j\right)_{0\le j<r}\right).
$$

Select $r$ blocks and their directions to reach the first component.
Solve for the $r$ scalar changes using the Vandermonde matrix on their
addresses. One symbol change in each selected block sets both parts
of its label, giving the requested color at distance exactly $r$.

[Scales.lean](Scales.lean) fits the blocks to the available length.
Choose $|B|>m$ before fixing the finite template. Keep $p$ large but
bounded as the length increases and let $k$ increase. The prime number
theorem supplies $p$ and $t$ with small rounding losses. The resulting
$|G|t^r$ colors satisfy

$$
V_q(n,r)\le (1+5/m)^{7r}|G|t^r.
$$

Choosing $m$ first for a given accuracy gives the result through every
sufficiently large length.
