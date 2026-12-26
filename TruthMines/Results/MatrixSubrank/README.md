# Ordinary subrank of square matrix multiplication

For every field and every positive integer $n$, the ordinary subrank of
$n$-by-$n$ matrix multiplication satisfies

$$
 Q(\langle n,n,n\rangle)
 \le \frac{n(n+1)}2 - \mathbf{1}_{2\mid n}.
$$

The bound is attained for $n=4$, where the subrank is **9**.

[Kopparty, Moshkovitz and Zuiddam, §9](https://arxiv.org/pdf/2002.09472v3#page=21)
ask for the ordinary subrank. Their [Theorem 6.1 and Remark 6.2](https://arxiv.org/pdf/2002.09472v3#page=16)
give the upper bound $\lceil 3n^2/4\rceil$ via geometric rank and show it
is exact for **border** subrank. They also report the earlier bound $n^2-n$.
The bound above improves the smaller of those two for every $n\ge4$.
In particular, ordinary subrank divided by border subrank has limsup at most
$2/3$ over the complex numbers. Determining the growth of the ordinary
subrank more precisely remains open.

## Statement and model

`Table.lean` proves `subrank_multiplication`, using `PartitionSubrank.subrank`.
The coefficient tensor is the multiplication table in elementary matrix bases.
`contract_mul` checks the formula $(XY)_{ab}=\sum_j X_{aj}Y_{jb}$.
A restriction to a diagonal of size $r$ uses arbitrary linear maps in all
three legs. Equivalently, choose matrices $A_i,B_i$ and linear functionals
$c_t$ such that

$$
 c_t(A_i^{\mathsf T}B_j)=[i=t][j=t] .
$$

Transposing the first matrices puts the contracted index first on both
sides. `Four.lean` proves `subrank_four` with nine explicit triples
$(a_i,b_i,c_i)$. It uses the elementary matrices at $(a_i,b_i)$ and
$(b_i,c_i)$ and reads the entries at $(a_i,c_i)$. A kernel computation
checks the matching condition on all triples of labels. The general upper
bound applies even when the restriction mixes entries.

## Opposite flags

Extend scalars to the rational function field in the entries of a generic
matrix $G$. Replace the families by $G A_i$ and $G^{-\mathsf T}B_i$.
The observed products stay unchanged. Write $A(x)$ and $B(y)$ for
the resulting linear combinations.

Let $D_k$ be the space of $x$ for which the first $k$ rows of $A(x)$ vanish.
Write $d_k=\dim D_k$ and let $S_k$ be the union of the coordinate supports
of its vectors. Define $E_k,e_k,T_k$ for $B$ using the **last** $k$ rows.
For $x\in D_k$ and $y\in E_{n-k}$ the product $A(x)^{\mathsf T} B(y)$
vanishes, hence $x_i y_i=0$ for every $i$. Thus $S_k$ and $T_{n-k}$
are disjoint. Also $d_0=e_0=r$ and $d_n=e_n=0$.

The crucial estimate for $k<n$ is

$$
 |S_k| \ge d_k + k(d_k-d_{k+1}).
$$

Indeed the possible values of row $k+1$ on $D_k$ form a space $W$ of
dimension $d_k-d_{k+1}$. Restrict the coefficient domain to vectors
supported in $S_k$ and map a combination to its first $k$ rows. The kernel
still has dimension $d_k$. Its image contains $W^k$ by the following argument.

Fix $x\in D_k$ and $u\le k$ with rows numbered from one. Use the derivation
$\partial$ sending row $u$ of $G$ to row $k+1$ and all other rows to zero.
Differentiating the first $k$ zero rows gives that the first $k$ rows of
$A(-\partial x)$ are zero except at $u$, where we obtain row $k+1$ of $A(x)$.
The vector $-\partial x$ is supported in $S_k$. This supplies independent
copies of $W$ in all $k$ positions. The same argument works for the opposite
flag because $G^{-\mathsf T}$ also admits arbitrary infinitesimal variations.

`Motion.lean` lifts substitutions into dual numbers to the rational function
field and proves the inverse-transpose rule. `Rows.lean` and `Variation.lean`
prove the dimension estimate. `Transport.lean` checks the change of scalars
and the disjointness criterion.

## Summation

Summing the estimate telescopes to
$\sum_{k=0}^n |S_k|\ge 2\sum_{k=0}^n d_k-r$. Add its counterpart for $T$,
use disjointness, and use $d_k,e_k\ge r-kn$ up to any $m\le n$. This gives

$$
 4(m+1)r \le (n+3)r+2m(m+1)n.
$$

Taking $m=\lfloor n/2\rfloor$ yields the claimed bound for $n\ge2$,
including the strict inequality $2r<n(n+1)$ for even $n$.
`Profile.lean` and `Flags.lean` handle the summation and all end cases.
The border subrank formula used in the comparison is from the cited paper.
