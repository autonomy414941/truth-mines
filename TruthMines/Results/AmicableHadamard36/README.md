# An amicable Hadamard pair of order 36

[Statement.lean](Statement.lean) states `Claim.exists_amicable_hadamard_order_36` and [Solution.lean](Solution.lean) proves
`TruthMines.Results.AmicableHadamard36.exists_amicable_hadamard_order_36`.
It gives two sign matrices $M,N$ of order 36 satisfying

$$
MM^T=NN^T=36I,\qquad M+M^T=2I,\qquad N=N^T,\qquad MN^T=NM^T.
$$

[Đoković, Kotsireas, Kumar, Ó Catháin and Seberry, Table 3 and Problem 5](https://arxiv.org/pdf/2612.12658v1#page=8)
list 36 as the smallest open order for amicable pairs and ask about all multiples
of four. The result settles the order 36 case. Proposition 19 of the same census
rules out the stronger symmetric orthogonal design $OD(36;1,35)$ since
$35=5\cdot7$. [Verma, Theorem 1.1](https://arxiv.org/pdf/2612.27940v1#page=2)
gives amicable pairs of order $2^t v$ for odd $v$ and sufficiently large $t$.
At $v=9$ that bound starts at $t=8$, whereas $36=2^2\cdot9$.

## Reading the witness

Each hexadecimal integer in `skewRows` or `symRows` encodes one row, starting with
column zero at the least significant bit. A one bit denotes $-1$. In each matrix
the next group of twelve rows is obtained by rotating the preceding group by
twelve columns. All 36 rows are supplied explicitly.

The proof uses the [existing Hadamard definitions](../SkewAndSymmetricHadamardOpenOrders/Statement.lean).
The dot product of two rows with encodings $x,y$ is $36-2d$, where $d$ counts
the set bits in the low 36 bits of $x\mathbin{\mathrm{xor}}y$. Lean proves this
formula by induction and checks all ordered pairs of indices by kernel reduction.
For the mixed product it compares the distance from row $i$ of $M$ to row $j$ of
$N$ with the distance from row $i$ of $N$ to row $j$ of $M$.

## How the partner was found

The skew matrix comes from entry 150102 (one-based) of
[Araya, Harada, Kharaghani, Mohammadian and Tayfeh-Rezaie’s collection](https://www.math.is.tohoku.ac.jp/~mharada/F3-H36/)
for [their classification study](https://arxiv.org/abs/2402.11074). To reproduce
$M$ from that entry, take the following signed row indices and apply the same
signed permutation to the columns.

```text
 13  17  -2 -16 -12  14  -5   1  -8   3  24   4
-33  29 -30  34  15 -22  -7 -10 -35 -20  31   9
-21 -36 -18  19  23  32   6  27 -25  11 -28  26
```

Write $S=M-I$. Seek a symmetric $N$ with $SN+NS=0$ and $N^2=36I$
that shares the order-three symmetry of $S$. Index the rows and columns by
$(a,i)$ in the order $12a+i$. The block in position $(a,b)$ then depends
only on $b-a$ modulo three. Write the three blocks as coefficients of
$S(z),N(z)$ in $\mathbb Z[z]/(z^3-1)$, with the coefficient of $z^r$ taken
from block $(0,r)$.

1. At $z=1$ the smaller matrices $A=S(1)$ and $D=N(1)$ satisfy
   $AD+DA=0$ and $D^2=36I$. Every row of $D$ has three entries of magnitude
   three and nine of magnitude one. A successful search restricted $D$ modulo
   three to matrices $U X U^T$ where the columns of $U$ span a three-dimensional
   subspace of $\ker(A+I)$ and $X$ is symmetric and invertible. Nonzero residues
   determine the signs of the unit entries. For zero residues try both signs
   of three, pruning by the two integer equations as rows are completed.
2. Set $z=1+u$ over $\mathbb F_3[u]/(u^2)$ and write
   $S(z)=A+uB$ and $N(z)=D+uY$. The remaining unknowns satisfy

   $$
   Y^T=-Y,\quad AY+YA=-BD-DB,\quad DY+YD=0.
   $$

   Where $D_{ij}=\pm3$, all three signs agree and $Y_{ij}=0$. Where
   $D_{ij}=d=\pm1$, exactly one coefficient has sign $-d$. If its position
   is $r\in\{0,1,2\}$, then $Y_{ij}=-2dr=dr$ modulo three. Thus the linear
   system determines a short list of full lifts. For the successful $D$ the
   solution space was affine of dimension three, leaving 27 integer candidates.

The search explains the discovery. Only the displayed witness and its direct
verification enter the existence proof.
