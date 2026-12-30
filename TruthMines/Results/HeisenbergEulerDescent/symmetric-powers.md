# A fixed untwisted modular form, its symmetric powers and all cyclotomic weights

## Theorem 7

Keep $p=11$, the base $K$, the explicit field $L$ and the layers $G_j$ of [Theorem 6](unramified.md). For every $N\ge2$ one can choose **one pair of two-element sets of unramified places** $S_+,S_-$ giving the following conclusions. For $N=2$ the rational primes can be taken to be $127601$ and $1163119$. Write $V_d=\operatorname{Sym}^d M_\Delta$ for $d\ge1$, with rational coefficients. There is no auxiliary finite character on the modular motive.

For each of $d=1,3,5,7,9$ the inverse Euler quotient for $V_d(n)$ passes every torsion-character test in the whole cyclotomic direction, retaining the full integral Heisenberg ring at each character. This holds for **every** $n\in\mathbb Z_{11}$, interpreting a local weight factor by $q^{-n}$ in $1+11\mathbb Z_{11}$. Its class at layer $j$ has exact order
$$
 \boxed{11^{\max(0,j-N+1)}} .
$$
Every proper section also passes at layer $N$. At higher layers a maximal abelian subgroup detects the discrepancy. For integer $n>11d/2+1$ these Euler quotients are genuine ratios of nonzero imprimitive values. In particular this applies to the symmetric cube at $n\ge18$.

More generally for **every** $d\ge1$ and every $n\in\mathbb Z_{11}^\times$ all the root tests still pass. Section 2 gives an exact criterion for failure at layer $N$. For each fixed residue of $n$ it gives failure in precisely **110 of 121** consecutive symmetric degrees, with the displayed exact order for every such failure. Here the quantifier over all degrees concerns local Euler quotients, with the same absolute-convergence qualification for values. The criterion also identifies genuine cancellations. It makes no assertion concerning analytic continuation in $n$ of the global $L$-functions.

## 1. Frobenius data sufficient for the calculation

Use a cyclotomic generator corresponding to $q_*\in1+11\mathbb Z_{11}$ with $b=(q_*-1)/11\bmod11\ne0$. Require that the two rational primes $q_1,q_2$ be congruent to $q_*$ modulo $11^{N+1}$. As in Theorem 6 let $e_i=\log(q_i)/\log(q_*)\in1+11^N\mathbb Z_{11}$. Above each $q_i$ choose places $v_i,w_i$ of norm $q_i$ with Frobenius $z,1$ on $L$ and use
$$
 S_+=\{v_1,w_2\},\qquad S_-=\{w_1,v_2\}.
$$

Write $\sigma$ for the involution of the unramified quadratic extension of $\mathbb Q_{11}$, also for Frobenius on its residue field $\mathbb F_{121}$. The Frobenius eigenvalues of $\Delta$ at $q_i$ are required to be $\lambda_i,\lambda_i^\sigma$ in this field, with
$$
 \lambda_1\equiv\lambda_2\equiv1+11a\bmod 11^2,\quad
 (\lambda_2-\lambda_1)/11^N\equiv\delta\bmod11,
 \qquad a^\sigma=-a\ne0,\quad\delta^\sigma=-\delta\ne0. \tag{4}
$$
Residues in this display may be lifted arbitrarily when used in a congruence. The conditions are checked arithmetically in §§3–4.

For $0\le r\le d$ put $m=d-2r$. After removal of unit factors as in [Theorem 6, §6](unramified.md), the paired linear eigenvalue factors are
$$
 U_r(t)=\frac{1-A_rt}{1-B_rt},\qquad
 A_r=(\lambda_1^{d-r}(\lambda_1^\sigma)^r q_1^{-n})^{1/e_1},\quad
 B_r=(\lambda_2^{d-r}(\lambda_2^\sigma)^r q_2^{-n})^{1/e_2}.
$$
These unit removals descend over $\mathbb Z_{11}$ after multiplying the conjugate factors. Binomial expansion gives
$$
 (A_r-1)/11\equiv (B_r-1)/11\equiv ma-nb,\qquad
 (B_r-A_r)/11^N\equiv m\delta\pmod{11}. \tag{5}
$$
The first residue is nonzero when $n$ is a unit or $m\not\equiv0\bmod11$, since $a$ is not in the prime field. This covers every $r$ for the stated odd degrees, even when $11\mid n$. In the cases of the theorem use $U=\prod_r U_r$. The normalized nonlinear coordinate is $(U(\zeta t)/U(t))^{11}$ as before. At a root of order $11^h$ with $h>N$ the tensor-product argument in Theorem 6 applies to each factor over the unramified extension. The product is invariant and the divisibility descends by faithful flatness, or by applying the integral projection given by half the trace.

## 2. Criterion and growth

Take $\iota^2=-1$ in $\mathbb F_{121}$ and write $a=\eta\iota$ with $\eta\in\mathbb F_{11}^\times$. Put $u=nb/\eta$ in $\mathbb F_{11}$ and set
$$
 H_d(u)=\sum_{\substack{m=d,d-2,\ldots>0\\11\nmid m}}
               \frac{2m^2}{m^2+u^2}\ \in\mathbb F_{11}.
$$
The denominators are nonzero since $-1$ is nonsquare. In the ranges of Theorem 7 the first failing layer is $N$ **if and only if $H_d(u)\ne0$**, and the quotient lifts at layer $N$ otherwise.

Indeed in the cyclic algebra at $M=11^N$ write $W=\sum_{i=0}^{M-1}t^i$. For each $U_r$ the computation in [Theorem 6, §1](unramified.md) over the unramified coefficient ring replaces it, up to an integral unit, by
$$
 1+\lambda'_r W/11,\qquad
 \lambda'_r=\frac{11(B_r-A_r)}{1-B_r^M}\equiv-\frac{m\delta}{ma-nb}\pmod{11}.
$$
That computation also works if the numerator has higher valuation or is zero. The replacements and the integral factors are compatible with conjugation. As $W^2=MW$ the product of the replacements is $1+\lambda'W/11$ with $\lambda'\in\mathbb Z_{11}$ and
$$
 \lambda'\equiv-\sum_{r=0}^d\frac{m\delta}{ma-nb}
           =-\frac{\delta}{a}H_d(u)\pmod{11}. \tag{6}
$$
The equality pairs $m$ and $-m$. Thus $\lambda'\equiv0$ yields an integral unit already before applying the normalized determinant ratio. A nonzero residue gives exactly the obstruction (2) of Theorem 6. In both cases all lower layers, all proper sections at layer $N$, and all root tests at levels up to $N$ pass.

For higher layers the Fourier estimate of Theorem 6 holds on summing its leading terms over $r$. More explicitly, for the $11^k$th power at layer $j\ge N$ the linear coefficient at $t^i$, $11\nmid i$, is
$$
 11^{k+1}(\zeta^i-1)\sum_r
        \frac{(B_r-A_r)B_r^{i-1}}{1-B_r^{11^j}} .
$$
After division by $11^{N+k-j}(\zeta^i-1)$ this has residue (6) since $B_r\equiv1$ and $(1-B_r^{11^j})/11^{j+1}\equiv-(ma-nb)$. All terms of higher degree in the errors $U_r-1$ have coefficient valuation at least $N+k+1-j$, by first multiplying the split-coordinate expansions of Theorem 6 and then Fourier inverting. The minimum coefficient valuation and the exact order thus persist whenever (6) is nonzero.

For $d=1,3,5,7,9$ the values of $H_d$ at $u=0,1,\ldots,5$ are as follows. The other arguments give the same values by evenness.

| $d$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| 1 | 2 | 1 | 7 | 9 | 4 | 6 |
| 3 | 4 | 5 | 5 | 10 | 10 | 2 |
| 5 | 6 | 1 | 9 | 5 | 8 | 3 |
| 7 | 8 | 10 | 4 | 1 | 9 | 7 |
| 9 | 10 | 5 | 5 | 5 | 5 | 5 |

For $u\ne0$, $H_d(u)$ can be summed over all $m=d,d-2,\ldots,-d$ with numerator $m^2$ instead of $2m^2$, including the zero residue. Increasing $d$ by 11 adds each residue exactly once, so
$$
 H_{d+11}(u)-H_d(u)=\sum_{m\in\mathbb F_{11}}\frac{m^2}{m^2+u^2}=5.
$$
Scale by $u$ and use the last row of the table. There is precisely one zero per 11 successive increments by 11. Thus the criterion is periodic of period dividing 121 with the claimed count. For example $H_4(3)=0$.

## 3. Frobenius elements at every prescribed depth

Here is a construction independent of any big-image theorem. Work with actual lifts of arithmetic Frobenius in the 11-adic representation of $\Delta$ as in Theorem 6. Use $h$ at 2 and $x_0$ at 5. Their traces are $-24$ and $4830$, respectively. Modulo 11 the polynomial of $h$ has discriminant 7 (nonsquare), whereas that of $x_0$ has discriminant 3 (nonzero square). Set $g=h^{120}$. By Cayley–Hamilton,
$$
 g\equiv78 I+77h=I+11\cdot7(I+h)\pmod{121}.
$$
As $(I+h)^2=-I\bmod 11$, the residue $a$ on the first eigenline is $7\iota$ after choosing $\iota$. The diagonalization of $h$ is integral over the unramified quadratic ring by its distinct residual eigenvalues. Neither off-diagonal entry of $x_0$ in this basis vanishes modulo 11. Otherwise $x_0$ would preserve an eigenline of $h$ defined only over the quadratic field, impossible for a split matrix with distinct eigenvalues.

Set $\kappa=x_0g x_0^{-1}g^{-1}=I+11D$. In the diagonal basis of $h$ the first diagonal entry of $D$ reduces to
$$
 \delta=2a\,(x_0)_{12}(x_0)_{21}/\det x_0\ne0 .
$$
The other is its conjugate and the trace is zero modulo 11 since the determinant of a commutator is 1. Prescribe $g$ and $\kappa^{11^{N-1}}g$ modulo $11^{N+1}$ at the two primes. Their cyclotomic action is the same, $q_*=2^{120}\equiv56\bmod121$. Their eigenvalues satisfy (4). Indeed subtract the identity and divide by 11. The second matrix then differs from the diagonal first one by $11^{N-1}D\bmod11^N$. The product of the off-diagonal entries vanishes modulo $11^N$ since $2(N-1)\ge N$. The two diagonal residues are distinct, so the perturbed roots agree with the diagonal entries to this precision. This gives exactly (4) upon multiplying back by 11. Matching only the Frobenius conjugacy classes suffices.

The disjointness and Chebotarev argument in [Theorem 6, §3](unramified.md) produces infinitely many such pairs of split rational primes, with the prescribed places. This proves existence for every $N$ and keeps the tower fixed.

## 4. Exact witness at the second layer

For this witness take $q_*=127601$, so $q_1=127601$, $q_2=1163119$ both equal $1156\bmod 1331$. Their 11th powers are both $3389\bmod14641$. Put $D_i=\tau(q_i)^2-4q_i^{11}$. The data are

| $q_i$ | $\tau(q_i)$ | $\tau(q_i)\bmod14641$ | $D_i\bmod14641$ |
|---|---|---|---|
| 127601 | $3537507424097822678729947602$ | 7262 | 847 |
| 1163119 | $-1808957821715535033766095605170480$ | 1938 | 8833 |

Both traces are 2 modulo 121 and the difference has valuation 3. Both $D_i/121$ are 7 modulo 11, and their difference has valuation 1. Choose square roots of these two units congruent modulo 11 in the unramified quadratic extension. Their difference has valuation 1 because the sum is a unit. The roots
$$
 \lambda_i=(\tau(q_i)+11\sqrt{D_i/121})/2
$$
give (4) at $N=2$. More explicitly $a^2=7/4=-1\bmod11$, and $\delta$ is nonzero with trace zero. In the common field from Theorem 6 take the primes for $\zeta\mapsto25482,656221$ respectively and their inverses. Those are the required places since the residue generators are 6 and 3.

The [exact verification](checks/symmetric.py) uses a second method for $\tau$, also cross-checking the two smaller primes of Theorem 6. With $\sigma_k(n)=\sum_{d\mid n}d^k$, comparison of the constant and first Fourier coefficients of $E_{12}-E_6^2$ in the one-dimensional space of weight-12 cusp forms gives, for prime $q$,
$$
 756\tau(q)=65(1+q^{11})+691\sigma_5(q)
 -691\cdot252\sum_{i=1}^{q-1}\sigma_5(i)\sigma_5(q-i).
$$
The program evaluates this identity with integers. The local residue, all weight cases, a cancellation and the cyclic determinant computations are checked separately. None of these finite calculations replaces the proof across all layers.
