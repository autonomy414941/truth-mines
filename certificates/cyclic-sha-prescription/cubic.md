# Certifying the two-prime tests and the obstruction to one

This proves the explicit assertions in (2) and (3) of [the theorem](recovery.md). The residual space for silent twists is $S=\mathrm{Sel}_7(E/\mathbf Q)$, of dimension three. For a silent prime $q$, use the symmetric form $B_q=b_{\nu_q}$ with $\nu_q$ the indicated discrete logarithm modulo 7, as in [the cochain calculation](forms.md). No splitting conditions are imposed in this part.

## 1. See the forms through the determinant

For any finite list $U$ of silent primes, use (1) of the theorem with $\chi=1,n=1$. Take its cubic modulo 7 and divide by $\prod_{q\in U}(a_q-2)$ in $k=\mathbf F_7$. Denote the resulting homogeneous polynomial by $Q_U$. There are no terms of lower degree modulo 7. Indeed (9) of [the determinant argument](presentation.md) at $\chi=1$ gives a minimal three-by-three presentation with zero augmentation, since $M_1=\mathbf Z_7^3$. In fact
$$
                    Q_U(\mathbf x)=c\det\left(\sum_{q\in U}x_q B_q\right)
                                                       \tag{14}
$$
for some $c\in k^\times$. The linear parts of the minimal matrix represent the forms after identifying the residual cokernel by duality, and all changes of bases and the unit multiplier affect the cubic only by a common scalar. The group relations modulo 7 begin in degree seven. On enlarging $U$, the new cubic restricts to the old one by setting extra variables to zero. Indeed by the Hecke relation each omitted prime $q$ contributes $a_q-[q]-[q]^{-1}$ whose constant $a_q-2$ was divided out. We may therefore work with a common scalar by using (14) on the union of all primes in a calculation. Every monomial can be computed at a conductor with at most three primes.

Use as reference list
$$
                   A=(29,43,71,127,197,239).
$$
Let $e_i$ denote the coordinate vectors, indexed by the primes in the list. Write $Q=Q_A$ and $dQ_v(w)=[t]Q(v+tw)$. The verifier obtains
$$
 \big(dQ_{e_i}(e_j)\big)_{i,j\in A}=
 \begin{pmatrix}
 0&3&0&0&3&3\\
 4&5&3&2&0&5\\
 0&4&0&2&6&5\\
 2&1&4&4&3&2\\
 1&4&4&0&2&4\\
 4&0&1&5&5&4
 \end{pmatrix}.
$$
It is invertible over $k$. By (14), any linear relation among these $B_i$ would give the same relation on columns. Thus they form a basis of the symmetric forms on $S$.

For another prime $q$ we recover the coordinates of $B_q$ in this basis by solving with the displayed matrix against the six values $dQ_{A\cup\{q\},e_i}(e_q)$, using just the conductors $iq$. In particular the coordinates for 281 are $(5,5,5,5,6,2)$, all nonzero. So even after excluding any one prime, the remaining primes of $A\cup\{281\}$ span all symmetric forms. No discrete-log generator has to be matched across different primes. We fix one generator at each prime throughout.

## 2. A test for two individual restrictions

Let $v,w$ be the coordinates for two new primes (or use the coordinate vector for a reference prime). Put $B=B(v)$, $C=B(w)$ for the corresponding forms. The verifier checks the following.
* $Q(v)=0$ and $f=dQ_v(w)\ne0$.
* In $\ker(dQ_v)$ there is a two-plane on which $u\mapsto dQ_u(v)$ is anisotropic.
* $g=Q(w)$ has $fg$ a nonzero square.

The first test implies $B$ has rank two and $C$ is nonzero on its radical line $R_0$. In coordinates adapted to that line write
$$
 B=\begin{pmatrix}D&0\\0&0\end{pmatrix},\qquad
 C=\begin{pmatrix}H&b\\ b^t&z\end{pmatrix}.
$$
In the middle test $B(u)$ has bottom right entry zero. If its off-diagonal column is $h$, the quantity $dQ_u(v)=[t^2]Q(v+tu)$ is $-c h^t\mathrm{adj}(D)h$. Thus on a successful two-plane the map to $h$ must be an isomorphism and $D$ is anisotropic. Finally
$$
                  \frac{g}{f}=\frac{\det(H-bb^t/z)}{\det D}.
$$
By the square test the Schur complement is also anisotropic, since anisotropy of a binary form is detected by the negative of its determinant. On any subspace disjoint from $R_0$ the first form is nonsingular. On any subspace containing $R_0$ the second is nonsingular by splitting off that line. These are exactly the separate tests needed in [the weighted minimum proof](forms.md).

For the middle test project each coordinate vector to $\ker(dQ_v)$ along $w$ and try every pair of projected vectors. For a binary homogeneous quadratic it suffices to test $(0,1)$ and $(1,t)$ for $t\in k$. The following rows pass all three tests. The first-order forms stay the same at every auxiliary exponent available at the primes since the directions reduce modulo 7.

| $q,r$ | $v$ | $w$ | $f,g$ |
|:--|:--|:--|:--|
| 337, 43 | $(4,1,1,3,0,1)$ | $(0,1,0,0,0,0)$ | $1,4$ |
| 16073, 491 | $(4,2,5,4,6,4)$ | $(6,4,0,1,5,6)$ | $4,1$ |
| 63799, 30871 | $(0,4,1,5,5,4)$ | $(6,2,4,2,6,2)$ | $5,3$ |

This is also a terminating search criterion at arbitrarily high precision. The forms $\mathrm{diag}(1,1,0)$ and $I_3$ from the simultaneous construction pass all three tests up to arbitrary nonzero scalings. For the second test the projected coordinate vectors span the tangent hyperplane, where the map to $h$ is onto. Thus some pair maps to a basis. The Chebotarev argument gives infinitely many choices and the required mixed coefficients are finite sums.

## 3. Why a single auxiliary prime must fail somewhere

Fix any proposed silent prime $q$. A symmetric form on the three-dimensional $S$ has a nonzero isotropic vector $u$ over $k$ by Chevalley–Warning. Apply this to $B_q$. Choose a symmetric form of rank two with radical $\langle u\rangle$ and express it in the verified spanning list away from $q$. Use the coefficients as exponents of a common primitive seventh root on the chosen generators. This defines an order-seven character $\chi$ on the other primes.

At this twist, the first-order presentation in the $\pi=\zeta_7-1$ direction is that rank-two form. Indeed project the simultaneous presentation to the twist. The constant matrix at the identity is exactly zero, and $\zeta_7^a-1\equiv a\pi\bmod\pi^2$. The residual identifications in (7) are the ones for $S$ since these primes are silent. It follows that the elementary exponents are $1,1,\lambda$ with $\lambda\ge2$, and the subspace lifting modulo $\pi^2$ is exactly $\langle u\rangle$.

In fact $\lambda\ge3$ allowing infinity. If finite, the determinant valuation $2+\lambda$ equals that of the primitive Fourier value by (9) with no auxiliary factors (the same argument takes $\Delta=1$). This valuation is odd. To see this, put $m=\mathrm{cond}(\chi)$ and for a unit $a$ choose $b,c$ with $bm-5077ac=1$. Fricke followed by the matrix with rows $(b,a),(5077c,m)$ takes the path $\infty\to c/m$ to $a/m\to\infty$. The Fricke eigenvalue is $+1$, so $s(a/m)=-s(c/m)$ with $c\equiv-(5077a)^{-1}\bmod m$. Thus the primitive sum is minus its conjugate times a seventh root of unity. Conjugation fixes residues and sends $\pi$ to $-\pi$ modulo $\pi^2$, proving the parity.

Now use just $q$ at $j=2$. In the divided matrix of [the weighted calculation](forms.md) the surviving one-dimensional block has zero constant term since $\lambda>2$ and zero linear term since $B_q(u,u)=0$. Hence the determinant has an extra factor of $\pi$. The precision inequality holds even for $n=1$ since $e=6$. This proves (3) for every such $n$ and any generator choice.

## 4. Finite verification

[The Python verifier](two_primes.py) rechecks the symbol rank, counts the relevant reductions, checks the pure cyclotomic cubic and drives [the exact summation routine](cubic.cpp). There are 20 triple projections for the reference primes and 36 pair projections. Discrete log tables are proved complete by direct cycling. The routine evaluates every unit path and returns all coefficients through degree three as integer binomial moments. The caller checks the residue counts, the lower vanishing modulo 7, consistency on overlaps, the invertible matrix, all tangent coordinates, reverse mixed and pure coefficients, and the three binary tests. The derivative uses
$dQ_v(w)=(Q(v+w)-Q(v-w))/2-Q(w)$.

For arithmetic bounds, the modulus never exceeds 16000000, Euclidean steps are fewer than 64 by the Fibonacci bound, symbol entries have absolute value at most 7, and each binomial weight is at most $20^3$. Thus even sums of absolute values fit signed 64 bits. Denominators and intermediate continued fraction denominators are bounded by the modulus and the reduced index multiplications by $5077^2$. The two negative controls change a recovered coordinate and replace the first pair with $(29,43)$, which passes the rank and radical check but has a split tangent plane.
