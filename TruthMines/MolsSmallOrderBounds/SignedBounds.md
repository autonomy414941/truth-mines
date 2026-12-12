# Sixteen mutually orthogonal Latin squares at twenty-one orders

[SignedBounds.lean](SignedBounds.lean) proves $N(n) \ge 16$ at the following
orders $n = 16q+1$. Here $N$ is [`maxMOLS`](Defs.lean), the maximum size of a
family of pairwise orthogonal Latin squares. Each order has its own theorem
in `TruthMines.MolsSmallOrderBounds.Signed`, for example
`sixteen_le_maxMOLS_1137 : 16 ≤ maxMOLS 1137`.

| $q$ | $n$ | $q$ | $n$ | $q$ | $n$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 59 | 945 | 179 | 2865 | 311 | 4977 |
| 71 | 1137 | 199 | 3185 | 347 | 5553 |
| 79 | 1265 | 211 | 3377 | 359 | 5745 |
| 83 | 1329 | 227 | 3633 | 367 | 5873 |
| 107 | 1713 | 239 | 3825 | 431 | 6897 |
| 131 | 2097 | 263 | 4209 | 587 | 9393 |
| 167 | 2673 | 283 | 4529 | 599 | 9585 |

## Comparison

The *Handbook of Combinatorial Designs*, second edition, Table III.3.87,
gives **15** throughout this list, as transcribed in
[SageMath 10.7](https://github.com/sagemath/sage/blob/10.7/src/sage/combinat/designs/MOLS_handbook_data.py).
The following reproduces the comparison in SageMath.

```python
from sage.combinat.designs.MOLS_handbook_data import lower_bound
primes = [59, 71, 79, 83, 107, 131, 167, 179, 199, 211, 227,
          239, 263, 283, 311, 347, 359, 367, 431, 587, 599]
assert [lower_bound(16*q + 1) for q in primes] == [15]*21
```

The improvements in [Miller et al. (2024)](https://doi.org/10.3390/sym16121678)
and [Rosin (2026)](https://arxiv.org/abs/2611.16299) do not include any of these orders.
[Rosin's construction for 78 and 92](https://github.com/Constructive-Codes/MOLS/blob/8fd0ea0f22c29b60b9c7c7a694bc9ae594e0af05/constructions/mols_base/constructions/relative_difference.py)
also develops seed rows by squares and fills holes. Here we obtain 18 columns
by assigning each pair of columns to one endpoint. A single bit at that
endpoint resolves every collision of the pair's four-bit differences.
The comparison with the table is bibliographic. Lean proves the lower
bounds independently of the table and leaves the exact maxima open.

## Why one bit suffices

Let $q$ be prime with $q \equiv 3 \pmod 4$, and put $m=(q-1)/2$.
For each column $i$, choose a coarse coordinate $H_i(r) \in K=\mathbb F_2^4$,
a bit $s_i(r)$ on the 32 rows $r\in\mathbb F_2^5$, and a fixed label
$a_i\in\mathbb F_q$. For each pair, choose an ordering $(i,j)$ such that

1. $(a_i^2-a_j^2)^m=1$ in $\mathbb F_q$, and
2. $r\mapsto(H_i(r)-H_j(r),s_i(r))$ is injective.

The first test implies $(a_i+a_j)^m=(a_i-a_j)^m\ne 0$, since the two
powers have product one and each squares to one. As $m$ is odd, for either
value of the second bit $c$ we have

$$
\big((-1)^b a_i-(-1)^c a_j\big)^m = (-1)^b(a_i-a_j)^m.
$$

[SignedDevelopment.lean](SignedDevelopment.lean) uses the rows

$$
D_{(r,t),i}=\big(H_i(r),t^2(-1)^{s_i(r)}a_i\big),\qquad 1\le t\le m.
$$

Raising the second coordinate of a column difference to the power $m$
removes $t^2$ and recovers $s_i(r)$. The second test now recovers $r$.
The signed difference is nonzero and the scales $t^2$ are distinct, so
the difference also determines $t$. Thus the $32m=16(q-1)$ differences
cover $K\times\mathbb F_q^\times$ exactly once for each pair.

[`rdmPuncturedHoleOA`](RelativeDifferenceDevelopment.lean) translates the
rows by all elements of $K\times\mathbb F_q$. For each $v\in\mathbb F_q$
it fills $(K\times\{v\})\cup\{\infty\}$ with the field array of order 17,
retaining the common all-infinity row once. The result is a strength-two
orthogonal array of order $16q+1$ with 18 columns. Using two columns to
index the cells gives 16 mutually orthogonal Latin squares.

## Finding and checking certificates

[BinaryProjection.lean](BinaryProjection.lean) encodes five bits as polynomial
coefficients starting with the constant term. Products use reduction modulo
$X^5+X^2+1$. Write $\operatorname{hi}$ for the top four bits and
$\operatorname{lo}$ for the constant term. Choose distinct slopes $x_i$ and
separately chosen masks $b_i$, and set

$$
H_i(r)=\operatorname{hi}(x_i r),\qquad s_i(r)=\operatorname{lo}(b_i r).
$$

For $u=x_i-x_j\ne 0$, the kernel checks a table giving the only possible
nonzero row difference $d$ with $\operatorname{hi}(ud)=0$. By linearity,
$\operatorname{lo}(b_i d)=1$ suffices for the second test above.

The search sampled slopes and assigned masks by backtracking. Whenever one
endpoint failed the bit test, the other endpoint had to pass. Favoring
pairs that passed at both ends left more freedom to assign labels.
For each projection the label search used distinct representatives in
$\{1,\ldots,m\}$, fixing one to 1 by common rescaling and choice of sign.
It intersected the remaining domains with the allowed quadratic characters
and branched on a smallest domain. The projection for $q=79$ works for
18 orders, with separate projections for $q=71$ and $q=83$.

For $q=59$ (order 945), [LinearProjection.lean](LinearProjection.lean)
allows $H_i$ to be an arbitrary four-by-five binary matrix and $s_i$ an
arbitrary linear form. Each tuple of four integers encodes the four rows,
with the least significant bit giving the first coefficient. The mask
encodes the sign form the same way. The search grew a set of columns while
keeping only matrices whose differences from all chosen matrices had rank
four. It then searched for mutually compatible remaining columns, intersecting
the allowed sets of masks as each pair's orientation became fixed.

Lean checks linearity and tests each required direction on all 31 nonzero
row differences for this more general projection. In both constructions
`checkPairs` tests all 153 unordered pairs, and `lower_bound_of_pairs` turns
success into the bound. The proof uses only the explicit certificates.
Recheck them with

```sh
lake build TruthMines.MolsSmallOrderBounds.SignedBounds
```
