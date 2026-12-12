# A real integer matrix of order 272 with decreasing $q$-permanent near 1

For an ordered matrix $A$ define

$$
 P_q(A)=\sum_{\sigma\in S_n}q^{\operatorname{inv}(\sigma)}
                 \prod_{i=0}^{n-1} A_{\sigma(i),i},
 \qquad
 \operatorname{inv}(\sigma)=\#\{(i,j):i<j,\ \sigma(i)>\sigma(j)\}.
$$

**Result.** The real symmetric positive-definite integer matrix below has order
$272$ and strictly decreasing $P_q(A)$ throughout $[24999999/25000000,1]$.
In particular $P_{24999999/25000000}(A)>P_{49999999/50000000}(A)>P_1(A)$.
Padding with an identity matrix gives the same polynomial at every order $N\ge272$.

## Matrix

Read the 68 lines of [rows.txt](rows.txt) in order, with four integers
$(\Re a_r,\Im a_r,\Re b_r,\Im b_r)$ per line, starting at $r=0$.
Each line gives four consecutive rows of the integer matrix $R$ with four columns.
Let $i$ denote the imaginary unit in the row construction. For
$s=1,1+i,i,-1+i$, in that order, append

$$
 (\Re(sa_r),\,\Im(sa_r),\,\Re(sb_r),\,\Im(sb_r)).
$$

Set $B=128RR^{\mathsf T}$ and $A=B+I$. For instance the first two rows
of $R$ are $(15,48,-46,-155)$ and $(-33,63,109,-201)$. Their inner product is
positive, so $A$ is non-diagonal. The order matters even if one permutes rows
and columns together.

## Which bound changes

[Bapat](https://doi.org/10.1080/03081089208818174) and
[Bapat and Lal](https://doi.org/10.1016/0024-3795(94)90497-9) studied increasing
$q$-permanents on $[-1,1]$. Counterexamples are known. The question here is how
small an **explicit real symmetric positive-definite** counterexample can be.

- [Kitamura](https://github.com/KitaKen1/bapat-lal-q-permanent-lean) gives a
  complex Hermitian example of order 144. That example has non-real entries.
- [Zhang](https://doi.org/10.5281/zenodo.23252928) gives a complex example of
  order 200 and proves real integer existence. See also
  [Zhang's later explicit construction](https://github.com/mxym/math/pull/45)
  and the [real existence argument of He](https://doi.org/10.5281/zenodo.24797683).
- [Goyal, Theorems 1 and 2](https://github.com/dvgyl/math-and-theory/tree/35f81bf23648b1b12fc9388e0b2c177c7f443298/papers/mathematics/q-permanent-finite)
  give an order-896 real example from a rank-three Gram matrix with a diagonal
  perturbation and explicitly ask for the minimum order. See also an
  [order-8192 construction](https://github.com/Leo66Gao/solved-conjectures/tree/654a6cd3a1ce8e6059fe299bef135239c1c1d6dd/19-bapat-q-permanent).

This improves the smallest explicit real order found in the
[search](prior-work.md) and in the linked sources from 896 to 272. The minimum
order remains open. The Gram part here uses four real coordinates. The improvement
concerns order, with no claim on minimum rank or the optimal interval.

The [smaller examples at $q>1$](https://arxiv.org/abs/2611.14694) of da Fonseca
and Goyal address an extension beyond the original interval.

The endpoint method and ordered determinants have precedents in the work of
Kitamura and Goyal. The construction below keeps two conjugate binary parts of
the signed norm, cancels mixed terms within each four-row product, and controls
the entire interval by positivity of a transformed polynomial.

## From two coefficients to an interval

Write $C=\binom n2$ and

$$
 S(A)=\sum_{\sigma\in S_n}(2C-4\operatorname{inv}(\sigma))\prod_i A_{\sigma(i),i}.
$$

Then $4P'_1(A)=2C P_1(A)-S(A)$. We need a quantitative comparison away
from the endpoint. For real positive semidefinite $A$, put
$t=(1-q)/(1+q)$ and $a=(1+t)^{-1}$. We have

$$
 P_q(A)=a^C\left(P_1(A)+\tfrac12 S(A)t+\sum_{k=2}^C c_k t^k\right),
 \qquad c_k\ge0. \tag{1}
$$

Indeed, the matrix $K_{\pi,\tau}=\prod_i A_{\pi(i),\tau(i)}$ on permutations
is positive semidefinite by the Schur product theorem. For each edge
$e=(i,j)$ with $i<j$ let $z_e(\pi)=\operatorname{sgn}(\pi(j)-\pi(i))$.
For fixed $\tau$ and $\pi=\sigma\tau$ the number of disagreements of the
two sign lists is $\operatorname{inv}(\sigma)$. Hence

$$
 \prod_e a\bigl(1+t z_e(\pi)z_e(\tau)\bigr)=q^{\operatorname{inv}(\sigma)}.
$$

Multiply by $K_{\pi,\tau}$, sum over both permutations and divide by $n!$.
An edge subset $E$ contributes the nonnegative quadratic form
$x_E^{\mathsf T}K x_E/n!$, where $x_E=\prod_{e\in E}z_e$.
The coefficient of $t$ follows from the sum $C-2\operatorname{inv}(\sigma)$
of the pairwise sign products. This proves (1).

**Interval test.** Let $0\le\ell<1$, $T=(1-\ell)/(1+\ell)$.
If $p=P_1(A)\ge0$, $S(A)\ge0$ and

$$
 2 C p < (1-C T)S(A), \tag{2}
$$

then $P_q(A)$ is strictly decreasing on $[\ell,1]$.
To see this, take $0\le u<t\le T\le1$, $b=(1+u)^{-1}$ and
$d=(t-u)b^C>0$. Since $a/b\ge1-(t-u)$, Bernoulli's inequality gives

$$
 b^C-a^C\le Cd,\qquad
 a^C t-b^C u\ge d(1-Ct)>0.
$$

Thus $a^C t^k\ge b^C u^k$ for $k\ge2$. The first two terms in (1)
increase by at least $d((1-Ct)S(A)/2-Cp)>0$ as the transformed parameter
goes from $u$ to $t$, while the tail cannot decrease. This reverses the
order in $q$. The Lean proof implements the tail comparison by induction
on the edge set.

## Compressing the two statistics

For complex rows $w_i$ put $L_{w_i}(X)=\sum_k w_{ik} X_k$. Use the
Fischer inner product, conjugate-linear in the first argument, with
$\lVert\sum_\alpha f_\alpha X^\alpha\rVert^2=\sum_\alpha\alpha!\,|f_\alpha|^2$
and $\alpha!=\prod_j\alpha_j!$. For the Gram matrix
$H_{ij}=\langle w_i,w_j\rangle$ we have

$$
 P_1(H)=\left\lVert\prod_i L_{w_i}(X)\right\rVert^2,
 \qquad S(H)=\left\lVert
 \sum_{i\ne j}\operatorname{sgn}(j-i)
 L_{w_i}(Z)L_{w_j}(Z')\prod_{k\ne i,j}L_{w_k}(X)
 \right\rVert^2. \tag{3}
$$

In the first equality a monomial of multiplicities $\alpha$ has $\alpha!$
matchings of its coordinates. In the second equality $Z,Z'$ are two
separate copies of the alphabet. A matching must respect both marks.
Summing their sign products at fixed permutation gives $2C-4\operatorname{inv}(\sigma)$.
These arguments also work for the inner product of two different lists.

For row number $j$ take $v_j=8(sa_r,sb_r)$ in the specified order and
$w_j=(v_j,\overline{v_j})$. Then $H=B$. Set

$$
 \begin{aligned}
 P &= \left\lVert\prod_i L_{w_i}\right\rVert^2,\\
 G &= \sum_{i<j}\det(v_i,v_j)\prod_{k\ne i,j} L_{v_k}(X,Y),
 \qquad W=\lVert G\rVert^2,\\
 D &= \prod_i (1+1/B_{ii}).
 \end{aligned}
$$

Project the signed form in (3) onto the variables belonging to the first two
coordinates in **all three** alphabets. The result factors as
$(Z_1 Z'_2-Z_2 Z'_1)G$, of squared norm $2W$. The projection onto the
last two coordinates has the same squared norm, and these projections
are orthogonal. Thus $S(B)\ge4W$.

Appending a private unit coordinate to each $w_i$ changes $B$ to $A$.
Setting those coordinates to zero projects the signed form back, so
$S(A)\ge S(B)$. To bound the cost for $P_1$, multiplication by a linear
form has adjoint $\partial_w=\sum_k\overline{w_k}\partial_{X_k}$. The product rule gives

$$
 \lVert L_w f\rVert^2=\lVert w\rVert^2\lVert f\rVert^2+\lVert\partial_w f\rVert^2.
$$

At the step for row $i$, the product $f$ of all other rows is independent
of its private coordinate. The increment is exactly $\lVert f\rVert^2$,
at most $1/B_{ii}$ times the previous squared norm. Iterating yields

$$
 P\le P_1(A)\le D P,\qquad S(A)\ge4W. \tag{4}
$$

Finally a leading identity block only permits permutations fixing each new
index. These add no inversions, so the whole polynomial is unchanged.

## Exact checks on the listed rows

The [Lean theorem](../../TruthMines/BapatQPermanent/Certificate.lean)
`TruthMines.BapatQPermanent.certificate` accepts the expanded Gaussian pairs
$z_i=(sa_r,sb_r)$ with coordinates in the order `false`, `true`. Its three
numerical hypotheses are

$$
 (\forall i,\ B_{ii}>0),\qquad P>0,\qquad
 1001\cdot36856\cdot P D \le 2000 W. \tag{5}
$$

Here $C=36856$, $\ell=24999999/25000000$, $T=1/49999999$ and
$M=1001/1000$. By (4) and (5), $S(A)\ge 2 C M P_1(A)$.
Since $M(1-CT)>1$, condition (2) follows. This proves the claimed strict
decrease. In fact (1) gives a separate lower bound for the change in value.
Putting $\delta=1/50000000$ we have

$$
 \frac{P_\ell(A)}{P_1(A)}
 \ge (1-\delta)^{C-1}(1-\delta+\delta C M)
 > \frac{10000001}{10000000}.
$$

The last comparison already follows on replacing the power by
$1-(C-1)\delta$.

### Python evaluation

[verify.py](verify.py) uses Gaussian integer arithmetic. Put
$L_r=a_r X+b_r Y$, $M_r=\overline{a_r} U+\overline{b_r} V$ and $m=68$.
The four phases give the exact cancellation

$$
 \prod_s (sL_r+\bar s M_r)=-2i(L_r^4-M_r^4).
$$

With $\lambda=8^n(-2i)^m$ this gives
$P=|\lambda|^2\lVert\prod_r(L_r^4-M_r^4)\rVert^2$.
At step $h$ the plane of degree $4k$ in $(U,V)$ has degree $4(h-k)$
in $(X,Y)$. Conjugation and interchange of the two alphabets multiply
the product by $(-1)^h$. We can keep only $k\le h/2$ and use the symmetry
to complete the middle plane at even steps.

For $W$, set $h_r=4(2r+1-m)$. The weighted product is

$$
 XY G = \lambda \sum_r h_r\,(Y\partial_Y L_r^4)\prod_{d\ne r} L_d^4.
$$

Indeed, in a choice of $Y$ at rows $J$ and $X$ elsewhere, the determinant
sum weights the term by
$\sum_{i\notin J,j\in J}\operatorname{sgn}(j-i)=\sum_{j\in J}(2j+1-n)$.
The terms with both indices in $J$ cancel. Within a block all choices of
the same size have the same product, and the four weights average to $h_r$.
After dividing by $XY$, the factorial weight for the coefficient with
original $Y$-exponent $j$ is $(j-1)!(n-1-j)!$.

### Independent GMP evaluation

[independent.cpp](independent.cpp) expands the actual four linear forms
in each block, including the factors of 8, and checks that every mixed
term cancels. It retains both halves of the four-variable coefficient
array. For the second norm it processes the binary rows **one at a time**.
Start with $(f,u,v,g)=(1,0,0,0)$. For the next row $(x,y)$ and
$L=xX+yY$, replace this tuple by

$$
 \bigl(fL,\ uL+xf,\ vL+yf,\ gL+yu-xv\bigr).
$$

Here $u$ and $v$ are sums over a single omitted factor weighted by its
first and second coordinates. The update for $g$ adds the determinant terms
whose later index is the new row, so the final $g$ is exactly $G$.
The recurrence is proved in
[Scan.lean](../../TruthMines/BapatQPermanent/Scan.lean) as `scan_polynomials`.
The GMP code performs the multiplications without the weighted product identity
or the conjugation shortcut. It compares the endpoint powers as integers.

Both programs compute $D=D_1/D_0$ from $D_0=\prod_i B_{ii}$ and
$D_1=\prod_i(B_{ii}+1)$. Here $B_{ii}=128|s|^2(|a_r|^2+|b_r|^2)$.
Their four output integers $P,W,D_0,D_1$ agree byte for byte and have
$2019,2023,1664,1664$ decimal digits, respectively. Some short checks are

| Quantity $x$ | $\lfloor 10^9 x\rfloor$ |
| --- | ---: |
| $2W/(CP)$ | 1001593880 |
| $D$ | 1000300857 |
| $2W/(CPD)$ | 1001292633 |

## Reproduction and proof boundary

Lean proves the reduction from (5), including positive definiteness,
non-diagonality, strict decrease and the endpoint ratio bound for the permutation sum itself.
The listing, its expansion and the large integer evaluations in (5) are
external to the Lean kernel. The two programs above check the same
certificate independently. [test_small.py](test_small.py) also checks the
identities and bounds against direct permutation sums at orders 4 and 8.
At order 12 it checks two arrangements of the same three blocks. The
unmarked norms agree, while only one order has zero signed binary projection.

From this directory, use Python 3, a C++17 compiler and GMP with its C++ bindings.

```sh
python3 -E -B test_small.py
python3 -E -B -O verify.py --masses > python.out
g++ -O3 -std=c++17 -Wall -Wextra -pedantic independent.cpp -lgmpxx -lgmp -o independent
./independent rows.txt --masses > gmp.out
cmp python.out gmp.out
```

Omit `--masses` to print a short result instead. The
[Lean module guide](../../TruthMines/BapatQPermanent/README.md) gives the
build and audit commands.

For discovery, we optimized complex ratios $b_r/a_r$ and phases of $a_r$
numerically. We started with an ordering by the real part of the ratio and
optimized the binary expression. We then included the mixed terms in $P$
and varied the phases to reduce their contribution. We also updated the block
ordering by sorting the gradient of $W$ with respect to the block weights $h_r$.
Finally we approximated the ratios and phases by Gaussian integers.
Only the listed integers enter the proof.
