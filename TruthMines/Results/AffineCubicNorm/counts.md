# Exact scalar norm counts for all cubic lengths

Use the rings and notation of [the cubic affine theorem](README.md). Let $\mathcal N_{p,\lambda}$ be the image of $N(S)$ modulo $(p^3,T^\lambda)$. Its cardinality is the size of the scalar image with the linear determinants fixed, by the factor $p^3 z_*$ in (1). Put $D=\lceil\lambda/3\rceil$. The following count covers all lengths, including lengths at which the matrix image can be larger.

## Formula

For each $0\le d<D$, put $h=\lambda-3d$ and
$$
 n_d(k)=
 \begin{cases}
 (p-1)p^{d-k-1}&0\le k<d,\\
 1&k=d.
 \end{cases}
$$
Define $I_p(d,h)$ as follows.

* If $p\equiv1\bmod3$, it is $p^{2d}$.
* If $p=3$, it is
$$
 \sum_{k=0}^d n_d(k)\,3^{d-k}
   \left(1+\sum_{\substack{0\le i<k\\i\ {\rm even}}}3^{k-i-1}\right).
$$
* If $p\equiv2\bmod3$, it is
$$
 \sum_{k=0}^d n_d(k)
 \left(p^d-\sum_{\substack{0\le i<\min(d,h+2k)\\i\ {\rm odd}}}(p-1)p^{d-i-1}\right).
$$

Let $Z_p(\lambda)$ be $p^{\lambda-D+\max(0,\lambda-2D)}$, with $(p-1)^2p^{2\lambda-3D-4}$ subtracted precisely when $p\equiv2\bmod3$ and $2D+1<\lambda$. Then
$$
 \boxed{|\mathcal N_{p,\lambda}|= Z_p(\lambda)
     +\sum_{d=0}^{D-1}(p-1)p^{3\lambda-8d-1} I_p(d,\lambda-3d).}
$$

## Proof

If a norm is nonzero modulo $p$, its reduction has order $3d$ with $3d<\lambda$. Conversely every such norm can be written as in [equation (3)](reduction.md) with $t=d$. Write $V$ for the norm of the unit factor. Its reduction is observed through degree $h-1$ in the digit modulo $p$, giving $(p-1)p^{h-1}$ choices.

Fix those $h$ coefficients, and divide by a fixed lift of the observed unit, which preserves the norm image. The first digit above the reduction between exponents $2d$ and $3d-1$, and the next digit between $d$ and $2d-1$, are exactly
$$
 (A,E)=v(\operatorname{Tr} b,e_2(b))\bmod T^d,\qquad
 b\in\mathbb F_{p^3}[T]/T^d,\quad v\in1+T^h\mathbb F_p[[T]].
 \tag{12}
$$
For $d=0$ this is a single empty pair. In (12) the digits are obtained by dividing the corresponding coefficients by $p$ and $p^2$ respectively before reduction. The first digit from $3d$ onwards is arbitrary by multiplying the unit factor by $1+pZ$. The next digit from $2d$ onwards is then arbitrary by the last term of (3). This gives factors $p^{\lambda-3d}$ and $p^{\lambda-2d}$. Their product with the count of the observed unit gives $(p-1)p^{3\lambda-8d-1}$. There is no further multiplicity because we count the output coefficients, not their preimages.

We count the pairs (12). The trace coordinate $A$ is arbitrary. Let $k$ be its order, taken to be $d$ at zero. There are $n_d(k)$ choices of this order. In the split case every pair occurs by §1 of [the reduction proof](reduction.md).

At $p=3$ choose $y^3-y=1$ and $\alpha$ of trace 1. For any given trace $a$, the general element is $a\alpha+c+zy$ with $c,z$ over the base. Its $e_2$ is $-z^2$ modulo $a$, and varying $c$ adds $2ca$. Hence for $v=1$ the sole condition is that $E\bmod T^k$ be a negative square. It is unchanged by allowing $v$ since $1+T^h\mathbb F_3[[T]]$ consists of squares. A nonzero negative square modulo $T^k$ has even order $i$ and leading coefficient $-1$, with arbitrary remaining digits by successive square-root lifting. This proves the second formula, including the zero possibility and free higher digits.

For $p\equiv2\bmod3$ the anisotropic binary norm on the trace-zero plane represents the zero series and exactly the series of even order up to truncation. Indeed multiply a unit norm by a power of $T^2$, using surjectivity of the quadratic unramified norm on unit series by trace lifting, also at 2. Thus for fixed $v$ it suffices and is necessary that
$$
 E-A^2/(3v)
$$
be zero or of even order. As $v$ varies the expression takes precisely the coset of $E-A^2/3$ modulo $T^{\min(d,h+2k)}$ in the length-$d$ ring. This excludes exactly the odd leading orders in the third formula. In particular ignoring the unobserved coefficients of the unit when $h<d$ can give an incorrect count.

For norms vanishing modulo $p$, [§4 of the reduction proof](reduction.md) solves the scalar problem throughout the region (9) except possibly (11). The region has $p^{\lambda-D+\max(0,\lambda-2D)}$ elements by independent choice of the two digits. In the exceptional case a scalar preimage of a tuple in (11) would have reduction of order exactly $D$, since $3t\ge\lambda$ and $2t\le2D+1$. Thus (3) forces the constant term of $\bar B$ to have zero trace and zero $e_2$. Anisotropy forces that constant to vanish, contradicting the nonzero term of degree 1 in $e_2(\bar B)$. The missing digit pairs with the two exact orders in (11) number $(p-1)^2p^{2\lambda-3D-4}$. This proves the formula for $Z_p(\lambda)$ and the total.

## Characteristic-three correction

The trace and $e_2$ pair $(0,1)$ is missing in $\mathbb F_{27}$. In particular
$$
 T^3+9T\notin \mathcal N_{3,\lambda}\quad(\lambda\ge4).
$$
Indeed the order of the reduction forces $d=1$, with $\bar V(0)=1$. The coefficient of $T^2$ gives trace zero and that of $T$ requires $e_2=1$, contradicting the trace-zero formula $-z^2$. All other constant pairs occur. Thus the $d=1$ stratum at $p=3$ has size $16\cdot3^{3\lambda-9}$ instead of the ambient $2\cdot3^{3\lambda-7}$. Any use of the full ambient count for this stratum requires this correction, including the length-eight calculation in Part III, Theorem 44(1b). The scalar reduction statement at length eight survives by the independent proof.

| $p$ | $\lambda$ | Visible strata in order of $d$ | $Z_p(\lambda)$ | Total |
|---|---|---|---|---|
| 2 | 8 | 8,388,608 • 131,072 • 1,536 | 120 | 8,521,336 |
| 3 | 8 | 188,286,357,654 • 229,582,512 • 306,180 | 2,187 | 188,516,248,533 |
| 2 | 9 | 67,108,864 • 1,048,576 • 12,288 | 480 | 68,170,208 |
| 3 | 9 | 5,083,731,656,658 • 6,198,727,824 • 8,266,860 | 19,683 | 5,089,938,671,025 |
| 3 | 10 | 137,260,754,729,766 • 167,365,651,248 • 223,205,220 • 305,694 | 6,561 | 137,428,343,898,489 |
| 2 | 13 | 274,877,906,944 • 4,294,967,296 • 50,331,648 • 786,432 • 14,080 | 1,920 | 279,224,008,320 |

The [enumeration](checks/counts.py) computes the finite-field image by scanning all residue series through lengths 5, 4, 2, 2 for $p=2,3,5,7$ respectively, including all unobserved units in (12). It also takes the union over the possible orders in the zero-reduction case through lengths 11, 9, 6, 6 respectively. The large totals use the formula proved above.
