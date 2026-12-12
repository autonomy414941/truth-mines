# Sixteen mutually orthogonal Latin squares from paired labels

[PairedLabels.lean](PairedLabels.lean) raises two lower bounds from 15 to 16.
Here $N(n)$ is the [maximum size](Defs.lean) of a pairwise orthogonal family
of Latin squares of order $n$.

| $q$ | $n=16q+1$ | Handbook | Here | Theorem in `TruthMines.MolsSmallOrderBounds.Paired` |
| ---: | ---: | ---: | ---: | --- |
| 461 | 7377 | 15 | 16 | `sixteen_le_maxMOLS_7377` |
| 521 | 8337 | 15 | 16 | `sixteen_le_maxMOLS_8337` |

The baseline is Table III.3.87 in the second edition of the *Handbook of
Combinatorial Designs*, as transcribed in
[SageMath 10.7](https://github.com/sagemath/sage/blob/10.7/src/sage/combinat/designs/MOLS_handbook_data.py).
Check the two entries with `lower_bound(7377)` and `lower_bound(8337)` in
[`sage.combinat.designs.MOLS_handbook_data`](https://doc.sagemath.org/html/en/reference/combinat/sage/combinat/designs/MOLS_handbook_data.html).
The improved orders in [Miller et al. (2024)](https://doi.org/10.3390/sym16121678)
and [Rosin (2026)](https://arxiv.org/abs/2611.16299) are at most 500.
The comparison is bibliographic. Lean proves both lower bounds independently
of these tables. The exact maxima remain open.

## Why two labels help

The [signed construction](SignedBounds.md) uses labels $x_i,-x_i$ and an
odd exponent $m=(q-1)/2$. For $q\equiv1\pmod4$ this exponent is even.
Changing both signs leaves the character of a difference unchanged, so it
cannot read just one sign as required by that construction.

Choose two arbitrary labels $a_i(0),a_i(1)$ in $\mathbb F_q$.
Write $\chi(z)=z^m$. For a pair of columns consider the two-by-two table

$$
C_{ij}(b,c)=\chi(a_i(b)-a_j(c)).
$$

We looked for tables with two entries of each sign. Up to an overall sign,
such a table reads the first bit, the second bit, or their XOR. For example,
a checkerboard of signs reads the XOR.

We grouped nonzero labels other than $1,-1$ into reciprocal pairs
$\{x,1/x\}$. For distinct pairs represented by $x,y$ the two diagonal
products in the table are both $\chi(xy)$. Indeed,

$$
(x-y)(1/x-1/y)=-\frac{(x-y)^2}{xy},\qquad
(x-1/y)(1/x-y)=-\frac{(xy-1)^2}{xy},
$$

and $\chi(-1)=1$. Thus if $x$ and $y$ have opposite quadratic characters,
the table reads one endpoint's bit. Within one character class the table
reads the XOR exactly when $\chi(x-y)\ne\chi(x-1/y)$. This gives a graph
on reciprocal pairs in each class. For $q=461$ we found a clique of size
nine in each graph. The 81 pairs between the two cliques then prescribed
which endpoint had to distinguish a collision.

For $q=521$ we used cliques of sizes nine and eight. We enumerated label
pairs outside these cliques, requiring all 17 new tables to have two
entries of each sign. The last column uses $(293,71)$, whose product is
$484$ modulo $521$. This column goes beyond the reciprocal pairing.

## Certificate and proof

Each column has a linear map $H_i$ from five bits to four and a linear
bit $s_i$. In [the certificate format](LinearProjection.lean) a tuple
of four integers gives the rows of the binary matrix of $H_i$ and a
fifth integer gives the coefficients of $s_i$, least significant bit first.
For each unordered pair of columns, Lean checks all four choices of $(b,c)$.
It requires the label difference to be nonzero and, for every nonzero
$d$ with $H_i(d)=H_j(d)$,

$$
C_{ij}(b,c)\ne C_{ij}(b\oplus s_i(d),c\oplus s_j(d)).
$$

For the reciprocal columns we used $H_i(r)$ equal to the four high bits
of $u_i r$ in [binary polynomial coordinates](BinaryProjection.lean)
over $\mathbb F_{32}$. Distinct slopes $u_i,u_j$ give exactly one nonzero
kernel vector $d$ for $H_i-H_j$. We sampled slopes in the first clique
and solved linear equations $s_i(d)\oplus s_j(d)=1$ for its bit masks. We extended this to
the second clique by backtracking, requiring at least one successful
endpoint across cliques. Preferring many pairs with both endpoints
available made it easier to match the prescribed orientations by
permuting the columns inside the cliques. For the last column at $q=521$,
we searched arbitrary four-by-five binary matrices, retaining those whose
differences from the first 17 matrices had rank four. Each retained
matrix gave 17 collision vectors to test against the 32 possible bit masks.

Develop each seed row $r$ using $1\le t\le m$ to give entries

$$
D_{(r,t),i}=\big(H_i(r),t^2a_i(s_i(r))\big).
$$

If two rows give the same column difference, their seed rows coincide
or differ by one of the tested vectors $d$. Raising the fine difference
to the power $m$ removes the square factor, so the certificate excludes
the second possibility.
Now the label difference is nonzero and the scales are distinct, which
recovers $t$. There are $32m=16(q-1)$ rows, hence every difference with
nonzero fine coordinate occurs once.

[`rdmPuncturedHoleOA`](RelativeDifferenceDevelopment.lean) translates these
rows and fills the holes with the order-17 field array, sharing one
all-infinity row. Two of the resulting 18 columns index cells. The other
16 give the Latin squares. The proof uses the explicit certificates and
does not depend on the search code. Recheck it with

```sh
lake build TruthMines.MolsSmallOrderBounds.PairedLabels
```
