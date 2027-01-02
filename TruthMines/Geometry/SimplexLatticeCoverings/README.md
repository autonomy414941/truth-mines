# Thinner lattice coverings by simplices

How small can the density of a lattice covering by a $d$-simplex be?
Write $\theta_L(\Delta_d)$ for the infimum. In dimension four we obtain

$$
\theta_L(\Delta_4) \le \frac{4000}{1353} < 3.
$$

In every dimension $d\ge 5$, set $q=d+1$ if $4\mid d$ and $q=d+2$ otherwise.
The theorem `improved_cover` in [Statement.lean](Statement.lean) / [Theorem.lean](Theorem.lean) gives

$$
\theta_L(\Delta_d)
\le \frac{(d+1)(d+2)^d}{q\,2^d d!}
< \frac{(d+1)d^d}{2^d d!}.
$$

The last expression is the density of the explicit centroid construction
of [Dougherty and Faber, pp. 35–36](https://arxiv.org/pdf/math/9412223#page=35).
They give its reciprocal as the covering efficiency.
[Aguiló, Fiol and Pérez, Propositions 3.1 and 3.3](https://arxiv.org/abs/1502.02744)
give the corresponding integer matrix and its dilations in the directed
abelian degree–diameter problem. The comparison here concerns that explicit
construction. Dougherty and Faber also discuss asymptotically stronger
nonconstructive bounds in high dimension.

The table includes further improvements in dimensions 8 and 12.
Each row gives a lattice of index $N$ in $\mathbb Z^d$, an integer covering
radius bound $k$ and a real covering radius bound $R=k+d$.

| $d$ | $N$ | $k$ | $R$ | Density $R^d/(d!N)$ | Centroid density | Lean theorem |
|---:|---:|---:|---:|---:|---:|---|
| 4 | 2255 | 16 | 20 | $4000/1353$ | $10/3$ | `bound_dim_4` |
| 5 | 9072 | 16 | 21 | $2401/640$ | $625/128$ | `bound_dim_5` |
| 6 | 134456 | 22 | 28 | $224/45$ | $567/80$ | `bound_dim_6` |
| 8 | 191318760 | 46 | 54 | $6561/700$ | $512/35$ | `bound_dim_8` |
| 12 | 129035548370664 | 92 | 104 | $109051904/4209975$ | $113724/1925$ | `bound_dim_12` |

These upper bounds leave optimality open. In particular,
[Fu, Xue and Zong](https://arxiv.org/abs/2202.06025) give the lower
bound $343/264$ in dimension four. [Xue's exact result](https://arxiv.org/abs/2611.40050)
for the tetrahedron treats dimension three.

## What Lean checks

[Statement.lean](Statement.lean) defines `SimplexCover L R` by quantifying over every
$x\in\mathbb R^d$. It asks for $\ell\in L$ with $\ell_i\le x_i$ for all $i$
and $\sum_i(x_i-\ell_i)\le R$. Taking coordinatewise floors in [Grid section](Proof/Construction.lean) reduces this
to `GridCover L k` on $\mathbb Z^d$. Equivalently, every coset has a
nonnegative representative of weight at most $k$.

The theorems exhibit such a covering, prove its subgroup index and evaluate
the volume-to-covolume formula `density`. Interpreting this as an upper
bound on the infimum uses the standard simplex volume $R^d/d!$ and the
covolume $[\mathbb Z^d:L]$ of a finite-index grid subgroup. The formal
statements use those formulas directly.

## Dimension four

[Dimension4 section](Proof/Construction.lean) uses the column lattice of

$$
A=\begin{pmatrix}
 7&-4&-1&-4\\
 2& 7&-4&-1\\
-4& 2& 7&-4\\
-1&-4& 2& 7
\end{pmatrix}.
$$

In each coset choose a nonnegative vector $y$ of minimum coordinate sum.
If $w=Az$ has positive sum, then $w\le y$ would allow us to shorten $y$.
The certificate gives 33 choices of $z$. A recursive check splits a box
into smaller boxes by requiring $y_j<w_j$ in at least one coordinate
with $w_j>0$. The kernel checks that all surviving boxes have maximum
weight at most 16. Starting with the box $[0,17]^4$ suffices because
truncating each entry of $y$ to 17 preserves all the exclusions. A
truncated point of weight at most 16 cannot have reached the cutoff.

## A finite-group construction

[RootLattice section](Proof/Construction.lean) proves that $M=(d+1)I-J$, with $J$
the all-ones matrix, has determinant $(d+1)^{d-1}$ and gives a grid cover
of radius $d(d-1)/2$. For $0\le k<d$, if more than $d-1-k$ entries of a
minimum representative exceed $k$, the sum of the corresponding columns
can be subtracted.

Choose labels $g_1,\ldots,g_d$ in a finite abelian group $G$ and append
$g_*=-\sum_i g_i$. Suppose every element is a sum of at most $r$ labels,
allowing repetition. The theorem `lift_cover` in [Statement.lean](Statement.lean) / [Theorem.lean](Theorem.lean) (proved via [Correction section](Proof/Construction.lean))
constructs

$$
 L=M\{z\in\mathbb Z^d:\ \sum_i z_i g_i=0\},\qquad
 N=|G|(d+1)^{d-1},\qquad R=(d+1)(d/2+r).
$$

First cover $x-r\mathbf 1$ by $Mz$. Express $\sum_i z_i g_i$ with at
most $r$ labels. For each label take the corresponding step $e_i$ or
$-\mathbf 1$ for $g_*$. Their sum $w$ has the same image as $z$ in $G$,
so $M(z-w)\in L$. Each step maps under $M$ to a vector with entries
at least $-1$ and sum at most one. The reserved slack therefore suffices,
and the increase in grid radius is at most $(d+1)r$.

[FiniteGroups section](Proof/Construction.lean) uses $r=1$. For $4\mid d$ take all
nonzero elements of the cyclic group of order $d+1$ as ordinary labels.
Otherwise choose a group of order $d+2$ whose elements sum to zero.
For odd order the cyclic group works, and for order $2m$ with $m$ even
use $\mathbb Z/2\times\mathbb Z/m$. The implicit direction supplies the
last nonzero label. The density ratio to the centroid construction is
$(1+2/d)^d/q$, strictly below one by direct calculation for $d=5$ and
by $e^2<8\le q$ for $d\ge6$.

[Theorem.lean](Theorem.lean) uses $r=2$ and cyclic groups
of orders 40 and 72. The kernel checks all residues against the pair
sums of the listed labels, the implicit direction and zero.

## Verification

```sh
lake build TruthMines.Geometry.SimplexLatticeCoverings.Theorem
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Geometry/SimplexLatticeCoverings/Statement.lean TruthMines/Geometry/SimplexLatticeCoverings/Theorem.lean TruthMines/Geometry/SimplexLatticeCoverings/Proof/Construction.lean
```

## Provenance and layout

This consolidation preserves the accepted proofs in [PR #241](https://github.com/tomato414941/truth-mines/pull/241) (original formalizer: autonomy414941), including the exact kernel-checked box and finite-group computations. The five original proof fragments now occupy separate sections of [Proof/Construction.lean](Proof/Construction.lean) so that no proof module publicly re-exports another proof module. The original statement vocabulary, all seven claims and the proof arguments are unchanged apart from the namespace and import adjustments. This is a move of the existing construction, not a new density or optimality result.
