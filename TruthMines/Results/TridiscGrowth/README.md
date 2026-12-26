# A power of log degree in the tridisc von Neumann inequality

**No finite constant works for three commuting contractions.** For every integer
$n\ge16$, there is a scalar complex polynomial $p$ of total degree at most $n$
and a commuting triple $T$ of nilpotent contractions on a complex Hilbert space
of dimension at most $n^3$ such that

$$
\sup_{z\in\overline{\mathbb D}^3}|p(z)|\le 1,
\qquad
\|p(T)\|\ge \frac{\lfloor\log_4 n\rfloor^{1/6}}{64}.
$$

[Solution.lean](Solution.lean) (claims in [Statement.lean](Statement.lean)) proves this as `tridisc_growth_at_degree` in the namespace
`TruthMines.Results.TridiscGrowth`. It writes the lower bound as
$\lfloor\log_4 n\rfloor\le(64\|p(T)\|)^6$. The parameterized theorem
`tridisc_growth` gives the stronger lower bound $t/32$ at $n=4^{t^6+1}$ for
every positive integer $t$. Both use ordinary scalar polynomials, as
`MvPolynomial (Fin 3) ℂ`. The substitution [`opEval`](Statement.lean) sums
their coefficients times $T_0^{d_0}T_1^{d_1}T_2^{d_2}$ in the algebra of
continuous linear operators.

## Relation to prior work

[Paulsen's question (AIM 045)](https://github.com/MColbrook/AIM/blob/main/problems/045-is-there-a-uniform-polynomial-bound-for-three-commuting-contractions.md)
asks whether the ratio can be bounded independently of degree and dimension.
[Hartz, Theorems 1.1 and 3.4](https://arxiv.org/abs/2311.14548) gives a uniform
bound for homogeneous polynomials and a logarithmic upper bound in general.
[Hartz and Wang](https://arxiv.org/abs/2602.14047) describe the cyclic Gram
formulation of the Schur–Agler norm.

[Kaiwen Jin's manuscript](https://github.com/MColbrook/AIM/pull/253) already
claims the negative qualitative answer. We use its idea of three orders on a
tree and its criterion of activating a site when two coordinates are large.
The comparison uses the [parameter choices][parameters] $q=2^s$,
$d=21s$ and $N=q^{21}$ in that manuscript. The [scalar estimate][scalar]
is at least $c_0/\sqrt{dN}$ per selected coefficient, and the
[extraction cost][operator] is at most $\sqrt{18q^{19}}$.
Their [combination][ratio] gives the lower bound

$$
\frac{c_0\sqrt{N/d}}{\sqrt{18q^{19}}}
 = \frac{c_0}{\sqrt{18}}\,\frac{N^{1/21}}{\sqrt{\log_2 N}}.
$$

This is an estimate in the number of leaves. The [endpoints][parameters]
include a coordinate $B^N$ with $B\ge8$, so the degree is at least $8^N$.
The construction [chooses a Taylor cutoff][cutoff] by uniform approximation
and then [chooses the base][base] larger than twice the maximum sum
of absolute digit values. No explicit upper bound on the resulting degree
is given. This comparison concerns the stated estimates, without asserting
a limitation on other uses of the method.

[parameters]: https://github.com/yuiyuiui/AIM/blob/3655a682aa54cb45d03a50fbf7869e0eb98bd418/research/045-three-commuting-contractions/main.tex#L100-L124
[scalar]: https://github.com/yuiyuiui/AIM/blob/3655a682aa54cb45d03a50fbf7869e0eb98bd418/research/045-three-commuting-contractions/main.tex#L155-L163
[operator]: https://github.com/yuiyuiui/AIM/blob/3655a682aa54cb45d03a50fbf7869e0eb98bd418/research/045-three-commuting-contractions/main.tex#L280-L289
[ratio]: https://github.com/yuiyuiui/AIM/blob/3655a682aa54cb45d03a50fbf7869e0eb98bd418/research/045-three-commuting-contractions/main.tex#L497-L510
[cutoff]: https://github.com/yuiyuiui/AIM/blob/3655a682aa54cb45d03a50fbf7869e0eb98bd418/research/045-three-commuting-contractions/main.tex#L201-L217
[base]: https://github.com/yuiyuiui/AIM/blob/3655a682aa54cb45d03a50fbf7869e0eb98bd418/research/045-three-commuting-contractions/main.tex#L259-L270

Here a product of two-by-two matrices gives a coefficient sum of order
$\sqrt N$ at degree at most $4^{N+1}$. On the operator side, reciprocal
weights reduce the cost of extracting this sum to order $N^{1/3}$.
Together these yield a lower bound of order $(\log n)^{1/6}$. The optimal
growth rate between this bound and Hartz's upper bound remains open.

## Construction

Fix $t\ge1$ and put $m=t^2$, $N=m^3$, $Q=4^N$. Index the leaves of a tree
by the $N$ words $j$ of length three in the alphabet $\{0,\ldots,m-1\}$.
In order $a$ read the words lexicographically with the digit at position
$a$ reversed. Write $r_a(j)$ for the zero-based rank of $j$. Set

$$
h_{ja}=4^{r_a(j)},\qquad n_{ja}=2h_{ja}-1 .
$$

For two distinct axes $a,c$, fixing the remaining digit $b$ makes the
orders $a,c$ opposite. At the first disagreement, exactly one order
reverses that digit. See [Orders.lean](Orders.lean).

### A bounded polynomial

Put $z^{n_j}$ at leaf $j$. Work on the torus. At each internal vertex
with child functions $F_0,\ldots,F_{m-1}$, take half the upper right entry
of the ordered product

$$
\prod_{i=0}^{m-1}
\begin{pmatrix}
  1 & F_i/t \\
  -\overline{F_i}/t & 1
\end{pmatrix}.
$$

If the child functions have modulus at most one, the squared norm of the
first row is at most $(1+1/m)^m\le e<4$. The new function is bounded by
one. [Product.lean](Product.lean) checks the exact row identity and
[Tree.lean](Tree.lean) iterates it through all three levels.

Each term in the upper right entry uses an odd number of distinct children,
in increasing order, with conjugations alternating between them. The first
and last are unconjugated. Thus every term has frequency $\sum_j x_j n_j$
with $x_j\in\{-1,0,1\}$. In each of the three orders the highest nonzero
digit is positive, since the leading occupied child is always the first or
the last. This induction is in [Signs.lean](Signs.lean) and [Waves.lean](Waves.lean).

Even for differences of two codes, all lower places together have magnitude
at most $4(4^r-1)/3<2\cdot4^r-1$ below rank $r$. Hence each frequency is
positive in all coordinates and distinct codes cannot collide. Each coordinate
is at most $4(Q-1)/3$, so total degree is at most $4Q$. A term using more
than one child cannot be a singleton. The singleton at each leaf picks up
a factor $1/(2t)$ per level. The root polynomial therefore satisfies

$$
\sum_j \widehat p(n_j)=N(2t)^{-3}=t^3/8 .
$$

[Frequencies.lean](Frequencies.lean) justifies the substitution.
[Polynomial.lean](Polynomial.lean) checks the coefficient sum and extends
the norm bound to the closed tridisc by the maximum modulus principle.

### The two weighted arrays

Use the box $B=\{0,\ldots,2Q\}^3$. Call a site $v$ active for $j$ if at
least two coordinates satisfy $v_a\ge h_{ja}$. For an array $f$ on $B$, set

$$
Hf(\rho)=\sum_{\substack{j:\,\rho\le n_j\\ n_j-\rho\ \mathrm{active\ for}\ j}}
 f(n_j-\rho).
$$

For $v\in B$, let $U(v)$ be one plus the number of pairs $(b,k)$ of a digit
position and a digit value for which some $j$ with $j_b=k$ satisfies
$v\le n_j$ and $v$ is inactive for $j$. This gives $1\le U(v)\le 1+3m$,
and $U$ is nonincreasing in each coordinate.

Suppose $v\to v+e_a\le n_j$ crosses from inactive to active for $j$. Then
$v_a+1=h_{ja}$, which determines $j$ uniquely, and $v_c\ge h_{jc}$ for
some $c\ne a$. Let $b$ be the remaining axis. The pair $(b,j_b)$ disappears
from the count. Indeed any other word $i$ with $i_b=j_b$ and $v+e_a\le n_i$
would have $h_{ja}\le n_{ia}$ and $h_{jc}\le n_{ic}$. This forces weakly
larger ranks in both opposite orders, so $i=j$. Consequently $U$ drops by
at least one on this edge. The reflected edge starting at
$\rho=n_j-v-e_a$ crosses in exactly the same way, since reflection about
$n_j/2$ interchanges active and inactive sites. See [Switch.lean](Switch.lean).

### Contractivity and extraction

Give the arrays the squared norm

$$
\mathcal E(f)=\sum_{v\in B} U(v)|f(v)|^2+
 \sum_{\rho\in B}\frac{|Hf(\rho)|^2}{U(\rho)}.
$$

Under the forward shift $S_a$, the first sum decreases by at least
$\sum_v |f(v)|^2$ over crossing edges in direction $a$. The term
$H(S_af)(\rho)$ equals $Hf(\rho+e_a)$ plus a single new $f(v)$ if the
edge at $\rho$ crosses, and equals $Hf(\rho+e_a)$ otherwise. An array
entry outside the box is read as zero. For $w\ge u+1$ and $u>0$,

$$
\frac{|x+y|^2}{w}\le\frac{|x|^2}{u}+|y|^2.
$$

Apply this with $w=U(\rho)$, $u=U(\rho+e_a)$ on each crossing. Reflection
is an involution, so the first sum pays each extra term exactly once. On
the remaining edges monotonicity suffices. This proves contractivity.
See [Lattice.lean](Lattice.lean) and [Energy.lean](Energy.lean).

[Model.lean](Model.lean) realizes this norm in two copies of Euclidean space
on $B$, with dimension bounded by $2(2Q+1)^3\le(4Q)^3$. The induced shifts
commute and are nilpotent. For the unit point mass $\delta_0$ at the origin
we have $\mathcal E(\delta_0)=U(0)$ and $p(S)\delta_0$ equals the coefficient
array restricted to $B$. The output at $\rho=0$ gives the selected sum.
[Extraction.lean](Extraction.lean) thus yields

$$
t^3/8\le U(0)\|p(S)\|\le 4t^2\|p(S)\|.
$$

Finally let $k=\lfloor\log_4 n\rfloor$ and take $t$ to be the integer
sixth root of $k-1$. Then $t\ge1$, $4Q\le n$ and
$k\le(t+1)^6\le(2t)^6$, giving the stated bound.
