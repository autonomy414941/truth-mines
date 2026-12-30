# The exact cutoff for scalar reduction on a cubic affine orbit

## Main result

Let $p$ be prime, $q=p^3$, $G=\mathrm{Aff}_1(\mathbb F_q)=\mathbb F_q\rtimes\mathbb F_q^\times$, $R=\mathbb Z_p[[T]]$, $S=W(\mathbb F_q)[[T]]$. Let $F$ be the unramified Frobenius of $S/R$ fixing $T$. Use all the linear characters of the complement, indexed by $i\bmod q-1$, with $\chi_i(b)=\omega(b)^{-i}$ for the Teichmüller lift $\omega$. Let $\rho$ be the deleted permutation representation on the affine line, of degree $q-1$. It is the nonlinear irreducible representation, by double transitivity and the sum of squares of degrees.

Fix linear determinant data $z_i\in S$ satisfying $z_{pi}=F(z_i)$. On a single orbit $O=\{i,pi,p^2i\}$ of size three suppose
$$
 z=z_i=T^\lambda u+p^3 c,\qquad u\in S^\times,\quad c\in S,\quad\lambda\ge1.
$$
All other $z_j$ are units. Put $z_*=\prod_{j\notin O} z_j\in R^\times$. Write $N$ for the norm $S/R$ and define
$$
 \mathcal J_m(z_\bullet)=
 \{\det(\rho(A)): A\in M_m(R[G]),\ \det(\chi_j(A))=z_j\text{ for all }j\}.
$$
Apply the representations entry by entry, then take ordinary determinants of the resulting block matrices. The matrices need not be invertible. Compare the images in $R/(p^6,T^\lambda)$. This is the two-layer question for a single cubic orbit of the affine group. It is a local question in the integral Iwasawa order.

**Theorem.** Universal equality of the matrix and scalar images holds exactly in the following ranges.

| Prime | All data and all $m\ge1$ give the scalar image | For some data every $m\ge2$ gives a strictly larger image |
|---|---|---|
| $p\equiv1\bmod3$ | every $\lambda$ | none |
| $p=3$ | $1\le\lambda\le9$ | every $\lambda\ge10$ |
| $p\equiv2\bmod3$ | $1\le\lambda\le12$ | every $\lambda\ge13$ |

The scalar image is always
$$
 z_* N(z)+p^3 z_*\,N(S)\pmod{(p^6,T^\lambda)}.
$$
Here $N(z)$ itself vanishes modulo this ideal. The strict inclusions hold already for a two by two matrix. They also imply strict inclusions over the complete ring for the same data. Equality of the truncated images in the other ranges does not assert equality in the complete ring.

### Explicit dyadic witness

Take $p=2$, choose $\eta$ of order seven with $\bar\eta^3=\bar\eta+1$, put $i=1$, and choose the orientation $\sigma=F$ so that $\sigma\eta=\eta^2$. For any $\lambda\ge13$ put
$$
 h=T^3+2\eta,\qquad r=\eta T^2,\qquad s=-\eta T-\eta^4 T^2,
 \qquad k=4rs/T^3-T^{\lambda-3}+2\eta T^{\lambda-6}-4\eta^2 T^{\lambda-9},
$$
$$
 W=\begin{pmatrix} hT+2r& h\\2sT+k&2s\end{pmatrix},\qquad
 D=\operatorname{adj}(W).
$$
Take the prescribed coordinate $z=\det D$, the other two in the orbit by conjugation, and the remaining four equal to 1. In the nonlinear representation the matrix is the identity away from this orbit and has block
$$
 \begin{pmatrix}D&2I&0\\0&\sigma D&2I\\2I&0&\sigma^2D\end{pmatrix}.
$$
It is realized over $R[G]$ by the integral construction below. For $\lambda=13$ its determinant modulo $(64,T^{13})$ is
$$
 \boxed{32T^7+32T^{11}+40T^{12}}.
$$
No scalar element of $R[G]$ with the prescribed linear coordinates gives this determinant, even modulo the displayed ideal.

The proof below gives the reduction from the actual affine group ring and all strict inclusions. [The scalar reduction proof](reduction.md) treats every matrix size and establishes the positive ranges in the table. [Finite arithmetic](checks/affine.py) checks the two boundary witnesses directly.

## 1. The integral affine block

Let $d=q-1$. In the augmentation submodule with basis $e_x-e_0$, $x\ne0$, use
$$
 f_i=\sum_{x\ne0}\omega(x)^i(e_x-e_0).
$$
This change of basis is integral and invertible over $S$ since $d$ is a unit. The complement acts with characters $\chi_i$. Its idempotents $e(i)$ project onto these basis vectors. They lie in $S[G]$ and are permuted by $F$ as $i\mapsto pi$.

Write $C_{ij}$ for the matrix entry of translation by $1$ from $f_j$ to $f_i$. Translation by any nonzero $a$ differs there by a Teichmüller unit by conjugation. The diagonal entries are $-1/d$ since translation takes $e_x-e_0$ to $e_{x+1}-e_1$. For $i\ne0$ the diagonal sum uses the bijection $x\mapsto x/(x+1)$ onto the nonzero elements other than 1. For $i=0$ the subtraction contributes $-d$ before dividing by $d$. Thus the diagonal entry of every element of the group ring agrees modulo $q$ with its linear coordinate. For $i\ne j$ the possible entries are multiples of $C_{ij}$. The element $e(i)[1]e(j)$, with $[1]$ the translation by 1, realizes this single entry with zero linear coordinates. These assertions over $S$ descend whenever we take a Frobenius-stable sum with conjugate coefficients, by coefficientwise invariance.

We establish the divisibilities needed for arbitrary matrices. For $i,j\ne0$, $i\ne j$,
$$
 d C_{ij}=\sum_{x\ne0,-1}\omega(x)^j\omega(x+1)^{-i}
          =\omega(-1)^j\,G_j G_{-i}/G_{j-i},\qquad
 G_n=\sum_{x\ne0}\omega(x)^n\zeta_p^{\operatorname{Tr}(x)}.
$$
Here $\operatorname{Tr}(x)$ is the finite-field trace. Splitting the double sum for two Gauss sums by the sum of the variables gives the displayed Jacobi identity. For opposite nontrivial exponents it gives $G_n G_{-n}=\omega(-1)^n q$, by summing the additive character over each ratio of the two variables. Consequently $v_p(C_{ij}C_{ji})=3$. For $i\ne0$ one has $C_{i0}=-q/d$ and $C_{0i}=-\omega(-1)^i/d$, giving the same valuation. All entries in these formulas are nonzero.

Put $w_{ij}=v_p(C_{ij})$ for $i\ne j$ and $w_{ii}=0$. For distinct indices $i,j,k$ the product $e(i)[1]e(j)[1]e(k)$ shows $w_{ik}\le w_{ij}+w_{jk}$ by the entry divisibility just proved. Hence every closed path of positive length using only off-diagonal steps has weight at least 3, and every path between distinct endpoints has weight at least that of the direct step.

On the chosen three-element orbit the $G_i$ have the same valuation by finite-field Frobenius. Thus
$$
 w_{ij}=v_p(G_{i-j}) \qquad (i,j\in O,\ i\ne j).
$$
The character of exponent $i-j$ is nontrivial and trivial on $\mathbb F_p^\times$. Its Gauss sum equals
$$
 \frac{p}{p-1}\sum_{\substack{x\ne0\\\operatorname{Tr}(x)=0}}\omega(x)^{i-j},
$$
by grouping the trace fibres, so $w_{ij}\ge1$. The two opposite weights sum to 3. Choose $\sigma=F$ or $F^2$ so that the forward direction $i\to\sigma i\to\sigma^2 i\to i$ in **row-to-column** order has weight 1. The reverse direction has weight 2. For $i=1$ the forward generator is $F$. Indeed the sum at exponent $1-p$ reduces to
$$
 \sum_{x\ne0}x^{-(p-1)}\left(1-(x+x^p+x^{p^2})^{p-1}\right)=1
 \quad\text{in }\mathbb F_q.
$$
Only the term of degree $p-1$ before division survives, because the largest degree is less than $q-1$.

## 2. Reduction for any matrix size

Write $X_j=\chi_j(A)$. The diagonal blocks of $\rho(A)$ are $X_j$ modulo $p^3$, and the off-diagonal blocks are divisible entrywise by $p^{w_{ij}}$. The part on the complementary indices is invertible. Indeed, after factoring out its invertible block diagonal, the remaining off-diagonal matrix is topologically nilpotent as long paths contain arbitrarily many closed subpaths. The determinant of this complementary part is $z_*$ modulo $p^3$. In its permutation expansion any terms moving between blocks use a balanced family of edges, hence contain a closed path. Eliminate this part by a Schur complement. The inverse series just described expresses its corrections by paths. Thus the new diagonal blocks still agree with $X_j$ modulo $p^3$, and the new off-diagonal blocks have the same lower bounds on divisibility. Frobenius covariance is preserved.

In orbit order the remaining matrix has conjugate diagonal blocks $D,\sigma D,\sigma^2D$, forward blocks $pU,p\sigma U,p\sigma^2U$, and reverse blocks divisible by $p^2$. One has $\det D\equiv z\bmod p^3$. A balanced family of moving edges has total weight divisible by three. At weight three there are only a two-cycle, leaving the opposite determinant as a factor, and a forward three-cycle. The former vanishes modulo $(p^6,T^\lambda)$ since $\det D\in(p^3,T^\lambda)$. The term with no movement vanishes there as well. The forward three-cycle contributes
$$
 p^3 Q(W),\qquad Q(W)=\operatorname{tr}(W\sigma W\sigma^2 W),\qquad
 W=\operatorname{adj}(D)U .
$$
Indeed one cofactor in each diagonal block remains when a single forward entry is used in each block. Alternatively for invertible formal diagonal matrices factor them out and use $\det(I+x^3 D^{-1}U\,\sigma(D^{-1}U)\,\sigma^2(D^{-1}U))$ for the forward-only determinant after factoring. Its coefficient of $x^3$ gives the same identity, which is polynomial. This proves
$$
 \det(\rho(A))\equiv p^3 z_* Q(W)\pmod{(p^6,T^\lambda)}. \tag{1}
$$
Every two by two minor of $W$ belongs to $(p^3,T^\lambda)$ by the complementary minor identity for adjugates and Cauchy–Binet. For $m=1$ the correction is $N(U)$.

Conversely we can impose any $D$ with $\det D=z$ and any $U$, with no other moving blocks. Use the complement idempotents for the diagonal blocks, putting $\operatorname{diag}(z_j,1,\ldots,1)$ on complementary indices. For each forward edge use $e(i)[1]e(\sigma i)$ multiplied by the matrix $pU/C_{i,\sigma i}$ and use the two conjugates for its orbit. These coefficients are integral. The sum descends to $R[G]$ and has precisely the required linear determinants. This proves the scalar image formula and the realization used below.

## 3. Two explicit families outside the scalar image

Use $i=1$, so $\sigma=F$. Put $a=2$ when $p=3$, $a=3$ when $p\equiv2\bmod3$, and $b=a+1$. Suppose $\lambda\ge3b+1$. Choose $\theta,\gamma$ in the unramified cubic integers with
$$
 \operatorname{Tr}((\sigma\theta-\theta)\gamma)\equiv1\bmod p.
$$
Here and below the trace on coefficients is the cubic trace. Choose $\bar\theta$ outside the prime field and use nondegeneracy of the finite-field trace pairing. For $p=2$ the example above uses $\theta=\gamma=\eta$ since $\operatorname{Tr}(\bar\eta^3-\bar\eta^2)=1$.

Put
$$
 H=T^a+p\theta,\quad r=\gamma T^{a-1},\quad
 s=-\theta T-\sigma^{-1}(r),\quad
 K=p^2rs/T^a-T^{\lambda-a}+p\theta T^{\lambda-2a}-p^2\theta^2 T^{\lambda-3a}.
$$
These are integral polynomials since $T^a\mid rs$. Use
$$
 W=\begin{pmatrix} HT+pr & H\\ psT+K & ps\end{pmatrix},\qquad
 D=\operatorname{adj}(W),\qquad U=I_2.
$$
Then $\operatorname{adj}(D)=W$ and
$$
 \det D=p^2rs-HK=T^\lambda+p^3(\theta^3 T^{\lambda-3a}-\theta rs/T^a).
$$
Thus the matrix has admissible linear data exactly, before any truncation.

We compute $Q(W)$ modulo $p^3$. Work temporarily in Laurent series with finite negative part over the coefficient ring modulo $p^3$. Replace $K$ by $p^2rs/H$. The matrix becomes the outer product
$$
 W'=\binom{H}{ps}(T+pr/H,\ 1).
$$
The difference between $W$ and $W'$ has its only possibly nonzero entry in
$$
 (T^{\lambda-a},pT^{\lambda-2a},p^2T^{\lambda-3a}).
$$
Multiplying by two entries of $W$ or $W'$, each in $(T^a,p)$, shows that the corresponding traces agree modulo $(p^3,p^2T^{\lambda-a},T^\lambda)$. The trace of the product of the conjugate outer products is the norm of the contraction
$$
 (T+pr/H)\sigma H+p\sigma s
 =T^b+p^2 T^{-1}(\sigma\theta-\theta)\gamma\bmod p^3 .
$$
The order-$p$ term vanishes by the choice of $s$. Therefore
$$
 Q(W)\equiv T^{3b}+p^2 T^{2b-1}
 \pmod{(p^3,p^2T^{\lambda-a},T^\lambda)}. \tag{2}
$$
In particular $\lambda-a>2b$.

Suppose this were $N(u)$ modulo $(p^3,T^\lambda)$. Reduction modulo $p$ forces $\operatorname{ord}_T\bar u=b$. Thus $u=C(T)(T^b+pB(T))$ with $C$ a unit. Write $V=N(C)$ and $e_2(B)=B\sigma B+B\sigma^2B+\sigma B\,\sigma^2B$. Then
$$
 N(u)=V(T^{3b}+pT^{2b}\operatorname{Tr} B+p^2T^b e_2(B))\pmod{p^3}.
$$
The constant coefficient of $\bar V$ is 1 and $\operatorname{Tr}\bar B=0\bmod T^b$ by (2). We would need $e_2(\bar B)\equiv T^{b-1}\bmod T^b$. For $p\equiv2\bmod3$ the trace-zero plane has anisotropic $e_2$. If both trace and $e_2$ vanish, $x^3$ is in the prime field, forcing $x$ into the prime field since $3\nmid p^2+p+1$. Then its trace forces $x=0$. A nonzero value on a trace-zero series must therefore have even leading degree, excluding $b-1=3$. For $p=3$ take $y\in\mathbb F_{27}$ with $y^3-y=1$. The cubic has no root in $\mathbb F_3$. The trace-zero plane has basis $1,y$, and $e_2(x+zy)=-z^2$ on it. The coefficient $+1$ at degree $b-1=2$ is impossible. These arguments apply to the first $b$ trace-zero digits, which are all that are used.

This proves strict inclusion at size two. Adjoining identity blocks proves it at every larger size. The positive direction of the theorem is proved in [the next note](reduction.md).
