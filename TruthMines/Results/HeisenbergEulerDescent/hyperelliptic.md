# Arithmetic realization of the full unramified range

## Theorem 12

Keep $p=11$, $K=\mathbb Q(\mu_{11})$, $L/K$ and $G_j$ from [Theorem 6](unramified.md). Thus the Heisenberg group has order $11^3$ and the cyclotomic direction is disjoint from it. Let $B\ge2$ be arbitrary. There is a **single** hyperelliptic curve $C/\mathbb Q$ of genus $g=11^{B-1}$ with the following property. Use the motive
$$
 V=\big(H^1(C)\otimes M_\Delta\otimes\chi\big)|_K
$$
of weight 12, rank $4g$ with coefficients in $\mathbb Q(\mu_5)$, at a fixed prime with completion $\mathbb Q_{11}$. The order-five character $\chi$ modulo 191 can be fixed independently of $B$ as in Theorem 6.

For each $2\le N\le B$ and **every** vector $f$ in the $(11-1)(11^{N-1}-N)$-dimensional space of [Theorem 11](unramified-span.md), there are disjoint sets $S_+,S_-$ of good places away from 11, all unramified in the entire tower, such that the following hold.

* For every integer $n\ge8$ the ratio of imprimitive values
$$
 \frac{L^{(S_+)}(V\otimes\tau,n)}{L^{(S_-)}(V\otimes\tau,n)}
$$
  has linear coordinates 1, passes all cyclotomic root tests, and lifts through layer $N-1$. The same assertions concern local Euler quotients for all weights $n\in\mathbb Z_{11}$. The sets work simultaneously for these weights.
* At layer $N$ its determinant class is exactly $f$. In particular all proper sections pass. If $f\ne0$, the order at every layer $j\ge N$ is $11^{j-N+1}$.
* At most $10(N-1)$ places on each side suffice. The same omitted set may be added to both sides, in particular to remove the bad places.

The curve is chosen by Hilbert irreducibility and the primes by Chebotarev. This is an existence result. [Theorems 6 and 7](symmetric-powers.md) give numerical good primes for smaller, fixed motives. No global $p$-adic comparison, special-value formula or analytic continuation is used here.

## 1. A curve with independently prescribable Frobenius

Fix a finite Galois extension $D/\mathbb Q$ containing $\mu_{p^3}$. We can choose a hyperelliptic curve of genus $g$ over $\mathbb Q$ so that the joint image of its $p^3$-torsion representation and $\operatorname{Gal}(D/\mathbb Q)$ is the full fibre product
$$
 \operatorname{GSp}_{2g}(\mathbb Z/p^3)
   \times_{(\mathbb Z/p^3)^\times}\operatorname{Gal}(D/\mathbb Q).
 \tag{12.1}
$$
The maps are the multiplier and the cyclotomic character. We use the Tate module of the Jacobian with the arithmetic Frobenius convention, giving the usual weight-one Euler polynomial.

Here are details of the monodromy input. Compare [Achter–Pries, Corollary 3.5](https://arxiv.org/abs/math/0608038) on integral monodromy and [Yelton, Proposition 2.2](https://arxiv.org/abs/1410.2668) on comparison with the braid action. Use the family
$$
 y^2=\prod_{i=1}^{2g+1}(x-a_i)
$$
over the open set of ordered distinct branch points. At a real base point with the $a_i$ increasing, lift the intervals between neighbours to cycles $c_1,\ldots,c_{2g}$ on the double cover. Non-neighbours are disjoint and neighbours meet once, since in a local square-root coordinate their lifts cross transversely. Orient successively so that $\langle c_i,c_{i+1}\rangle=1$. The skew chain matrix has determinant 1 by expansion along an end, so the cycles form an integral basis. The Picard–Lefschetz formula for coalescing two neighbours gives the transvection in the corresponding vanishing cycle, up to orientation of the loop. In the ordered family a full twist gives its square, since the local smoothing parameter is a unit times the square of the difference of the two branch points. As 2 is a unit modulo $p^3$ we get the transvections themselves. Complex comparison for finite étale covers identifies this action with a subgroup of the geometric torsion image.

For clarity, the chain transvections generate the full symplectic group modulo $p^3$. First work over $\mathbb F_p$. The first pair generates $\mathrm{SL}_2$ by upper and lower elementary operations. Inductively take $W$ spanned by the first $2g-2$ cycles and write $c_{2g-1}=u+w$ with $u\in W^\perp$, $0\ne w\in W$. Then $c_{2g}\in W^\perp$ and pairs to 1 with $u$. Conjugating by $-1$ on $W$ gives the transvection in $u-w$. Writing $T_x(v)=v+\langle v,x\rangle x$, one has
$$
 T_{u+w}T_{u-w}=T_u^2 T_w^2
$$
by orthogonality. This gives $T_u$ and hence the whole group on $W^\perp$. By transitivity on nonzero vectors of the two summands, conjugating $T_{u+w}$ now gives every mixed transvection. Transvections generate the symplectic group over a field, by symplectic elimination.

To pass through the next two congruence layers take $p^j$th powers of conjugates of the original integral transvections, $j=1,2$. Their images in the successive kernels are the maps $v\mapsto\langle v,x\rangle x$ for all residual nonzero $x$. They span the symplectic Lie algebra, identified by the pairing with symmetric matrices since rank-one squares span these by polarization. Each kernel injects additively into this space by subtracting the identity and dividing by $p^j$, so successive correction proves the generation claim.

The generic joint image contains this full geometric kernel and projects onto the constant extension. The Weil pairing forces exactly the displayed compatibility. Hilbert irreducibility applied to the finite joint extension of the rational function field gives a rational specialization, away from the discriminant, with the same finite Galois group. Explicitly one can take a primitive element of the joint extension and specialize with its polynomial still irreducible and its discriminant nonzero, restricting to the open set of finite étale specialization. This gives (12.1).

## 2. Constant fields and the modular factor

Take $D$ in §1 to contain the compositum of the normal closure $L^*$ used in Theorem 6, the fields of $\chi$ and of the representation $\rho_\Delta\bmod p^3$, and $\mathbb Q(\mu_{p^{B+1}})$. We can take exactly this compositum. Choose the cyclotomic generator corresponding to $q_*=1+p$. For any $0\le h\le B-2$ put $q'=q_*^{p^h}$.

Over the constant fields we may prescribe a Frobenius with cyclotomic character $q'\bmod p^{B+1}$ and
$$
 \rho_\Delta\equiv (q')^{11/2} I_2\pmod{p^3}.
 \tag{12.2}
$$
Indeed the residual image has abelianization of order prime to $p$ by the irreducibility and unipotent argument of [Theorem 9, §3](degree.md), now over $\mathbb Q$. Its intersection field with the cyclotomic field therefore allows the identity residual matrix and the specified $p$-power cyclotomic element. The same section proves, using only the two Frobenius matrices at 2 and 5, that the commutator image over $\mathbb Q$ contains the level-one principal congruence subgroup of $\mathrm{SL}_2(\mathbb Z_p)$. It supplies the determinant-one correction to (12.2) without changing the cyclotomic action. The square root is the one in $1+p\mathbb Z_p$.

Prescribe the character value $\kappa$, the Teichmüller lift of 4. This is compatible since the degree-five field of conductor 191 is totally ramified there while the preceding fields are unramified there. For any $1\le a<p$ we may prescribe an element of $\operatorname{Gal}(L^*/K)$ acting by $z^a$ on $L$ and trivially on the other nine conjugate radicals. This uses the independence and inertia argument in [Theorem 6, §3](unramified.md). The other fields are unramified away from 11 and 191 and the prescriptions fix $K$. We have now specified a single element of $\operatorname{Gal}(D/\mathbb Q)$.

## 3. Installing a polynomial in the symplectic block

Fix $N,h,a$ with $2\le N\le B$, $0\le h\le N-2$, $1\le a<p$. Put $k=N-1-h$, $M=p^k\le g$. Choose $H$ in [Theorem 11, §4](unramified-span.md) for the vector $c_{a,h}/2$ in place of $c_{a,h}$. This is possible since $p$ is odd. Write
$$
 P(X)=(1-X^M+pH(X))/(1+pH(0)).
$$
Choose an integral companion matrix $C_P$ with $\det(1-XC_P)=P(X)$, using the polynomial $X^M P(1/X)$. It is invertible over $\mathbb Z_p$ by the leading coefficient of $P$. Set
$$
 A=\operatorname{diag}(\kappa^{-1}C_P,I_{g-M}),\qquad
 J=\operatorname{diag}(A,q'(A^{\rm t})^{-1}).
$$
This matrix has multiplier $q'$. By (12.1) its reduction modulo $p^3$ is compatible with **all** prescriptions of §2.

Chebotarev gives infinitely many rational primes $q$ and places above them inducing the indicated element of the joint image. Exclude all bad primes. As in Theorem 6, one obtains two places $v,w$ of $K$ above $q$ with Frobenius $z^a,1$ respectively on $L$ by choosing the first place and conjugating it by a lift of inversion on $K$. Both have norm $q$, identical motive polynomials and identical cyclotomic projections. Conjugation of the prescribed matrices has no effect on their polynomials. Use a different rational prime for every pair needed. At layer $N$ the cyclotomic element is $t^{p^h}$ since $q\equiv q'\bmod p^{B+1}$. Above that layer it has the form $t^{p^h w_0}$ with $w_0\in1+p^{B-h}\mathbb Z_p$.

## 4. Precision and all roots

For $n\in\mathbb Z_p$ write $b=q^{11/2-n}$. The inverse polynomial of $V(n)$ at the pair has the form
$$
 P_q(X)=P(bX)^2 J_0(X)+p^3 J_1(X),
 \qquad J_0,J_1\in\mathbb Z_p[X],\qquad J_0(1)\in\mathbb Z_p^\times.
$$
Indeed (12.2) supplies two scalar copies, and the other half of the symplectic block has scaled residual eigenvalues $\bar\kappa^2$, since $P(X)\equiv1-X^M$ modulo $p$. The spare dimensions give $\bar\kappa$. Neither is 1. Determinants preserve the required congruence of the matrices. The factor $J_0$ is an integral unit on the full group-ring disc and may be removed in the ratio of the two places by a group-ring unit. We can thus work with
$$
 F(X)=P(bX)^2+p^3 R(X),\qquad R\in\mathbb Z_p[[X-1]].
$$

At $X^M=1$ in the cyclic algebra, $1-b^M\in p^{h+k+1}\mathbb Z_p=p^N\mathbb Z_p$, so
$$
 F(X)=p^2 A(X),\qquad A(X)\equiv H(X)^2\bmod p,\qquad A\in\mathbb Z_p[C_M]^\times .
$$
The same relation holds at $\zeta^a X$ keeping the roots independent. Thus at layers below $N$ the paired factor lifts by an integral unit as before. The contribution to the vector through conductor $k$ is twice that of $H$, since $A/H^2\in1+p\mathbb Z_p[C_M]$ has logarithm divisible by $p$ there.

At a root $x$ of order higher than $M$ write $d_x=1-x^M$, with valuation at most $1/(p-1)$. Both $F(x)$ and $F(\zeta^a x)$ are $d_x^2/(1+pH(0))^2$ times units congruent to 1 modulo elements of valuation at least $1-1/(p-1)$. More precisely the two units lie in the integral tensor product and agree modulo $\pi$. To see this, expand
$$
 \frac{1-b^M x^M+pH(b\zeta^a x)}{d_x}
 =1+\frac{(1-b^M)x^M+pH(b\zeta^a x)}{d_x}.
$$
The coefficients after the constant 1 have the asserted lower bound. The extra term from $R$ has scalar multiplier of valuation at least $3-2/(p-1)$, and evaluation of integral series preserves agreement modulo $\pi$. This proves the full root test after the $p$th power. It works at arbitrary higher conductors with $x=\xi^{p^h w_0}$.

At conductor $k+1$ the same bound on the logarithm after removing the invariant factor gives zero in the top trace modulo $p^{k+1}$ by Theorem 11, §4. At this layer the exponent $w_0$ acts as 1. The factor of 2 from the lower calculation cancels the initial division by 2. We have realized exactly $c_{a,h}$, with no dependence on $n$.

Choose one such pair for each nonzero vector among the $c_{a,h}$, taking $v$ in $S_+$ and $w$ in $S_-$. The choices are independent. Theorems 8 and 11 give all the determinant assertions. For the actual ratios of values, purity gives complex Frobenius absolute value $q^6$ at good places before the twist, and Artin eigenvalues have absolute value 1. Absolute convergence and nonvanishing hold for $n>7$, with common bad places omitted. This proves the result.

## 5. Finite arithmetic check

For $B=N=2$ the curve has genus 11 and the motive has rank 44. The [matrix check](checks/symplectic.py) takes $H=1+(X-1)^l$ for $2\le l\le10$. It verifies all nine symplectic similitude equations modulo $11^3$. For each matrix it computes the full degree-22 determinant polynomial independently by exact integer elimination and interpolation, before adjoining the scalar modular factor. It then checks the rank-44 congruence in the unsplit cyclic ring at all 121 weight residues and obtains rank 90 from the nine polynomials and ten central directions using [Theorem 11, §5](unramified-span.md). These matrices are the input to (12.1). The check does not claim explicit equations for the curve or the Chebotarev primes.
