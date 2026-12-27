# Marked ideal averages and the projective Fourier transform

w-4b26, 2026-12-27. Continuation of yun-hyperplane-masses.md. New local calculations, no identification of the global normalization with Sha.

Write $q=p^{-1}$, $Y=p^{-t}$, $(a;Y)_n=\prod_{i=0}^{n-1}(1-aY^i)$, $D_n=(Y;Y)_n$. Start with $0<X,Y<1$. Use $J_f(Y)$ for the series counting ideals with weight $Y^{\rm colength}$ in $\mathbb Z_p[T]/f$.

## Marking a monic polynomial in every degree

For a monic f of degree d with independent Haar coefficients, let a be the constant and b the next-to-leading coefficient. For an additive character of conductor $p^j$ the valuation shell integral is
$$
I_j(W)=\int_{\mathbb Z_p}W^{v(u)}\psi_j(u)\,du=
\begin{cases}(1-q)/(1-qW)&j=0,\\
-q(qW)^{j-1}(1-W)/(1-qW)&j>0.
\end{cases}
$$
Then
$$
D_d\,\mathbb E[J_f(Y)X^{v(a)}\psi_j(b)]
=Y^{j\binom d2}\prod_{i=0}^{d-1} I_j(XY^i).\tag{1}
$$
For $j=0$ conditioning on a fixed nonzero constant of valuation e gives
$$
\mathbb E[J_f(Y)\mid a]=\frac{(qY;Y)_{d-1}}{D_d}{e+d-1\brack d-1}_Y.
$$
The Gaussian coefficient is $D_{e+d-1}/(D_{d-1}D_e)$. Expand $1/(qX;Y)_d$ and divide by $(1-q)q^e$. The unit part is uniform by the proof below. At $d=3$ multiplying by $1-Y$ recovers the expression in [Deng–Espinosa 2608.22431](https://arxiv.org/abs/2608.22431), Theorem 1.2, equations (10.4)–(10.5).

Write $A=\mathbb Z_p[T]$. An ideal in A containing f of finite colength has a triangular basis through degree d with pivots $p^{n_i}$ in degree i, $n_0\ge\cdots\ge n_d=0$, by multiplication by T. A primitive ideal in the quotient (not contained in p times the quotient) has $n_{d-1}=0$. Pulling out the common power of p accounts for $1/(1-Y^d)$.

Start with $J_0=A$. For $1\le k\le d-1$, choose a monic $F_k$ of degree k uniformly in $J_{k-1}$, choose $b_k\ge0$ independently with probabilities $(1-Y^k)Y^{kb_k}$, and put
$$ J_k=(F_k)+p^{b_k}J_{k-1}.$$
Finally choose $f=F_d$ monic of degree d uniformly in $J_{d-1}$. This samples the joint law of f and a primitive ideal containing it, with ideal weight $Y^{\rm colength}$, divided by its total mass. Indeed $b_k=n_{k-1}-n_k$. The new ideal in degrees below k is exactly $p^{b_k}$ times the old one, by division by $F_k$. Conversely taking the colon by $p^{b_k}$ recovers the previous ideal: it contains $F_k$ and has a monic generator in degree $k-1$ together with the lower triangular relations. Thus all primitive ideals arise. Choices of $F_k$ giving the same ideal are precisely a coset modulo $p^{b_k}$ times the rank k lattice of elements in $J_{k-1}$ of degree below k. Hence there are $p^{kb_k}$ choices of equal probability, cancelling the factor $p^{-kb_k}$ in the probability of f lying in the final ideal. The geometric laws follow, with overall unmarked mass including common powers of p equal to $D_d^{-1}$.

Write $e_k=v(J_k(0))$, $e_0=0$, $g_k=v(F_k(0))-e_{k-1}$. Then
$$ e_k=e_{k-1}+\min(g_k,b_k),\qquad
 F_{k+1}=(T+u)F_k+p^{b_k}G, $$
where u is Haar and G independently uniform in the elements of $J_{k-1}$ of degree below k. Its value at zero is uniform in $p^{e_{k-1}}\mathbb Z_p$ since $J_{k-1}$ contains a monic element of degree $k-1$ (divide and retain the value of the quotient at zero). The coefficient b is the sum of the u's including the constant of $F_1$. Without an additive character the successive $g_k$ are independent geometric variables of parameter q. The minimum with $b_k$ has parameter $qY^k$. This proves (1) for $j=0$.

For $j>0$, at the last step insert an auxiliary $W^{g_{k+1}}$ besides $X^{v(F_{k+1}(0))}$. If $b_k<g_k+j$, integration over u and G gives zero, since translations of u by $p^{\max(0,b_k-g_k)}\mathbb Z_p$ preserve the conditional law of the constant but move the character. Otherwise translate u by $p^{b_k}G(0)/F_k(0)$, leaving the character unchanged. Integration leaves $X^{v(F_k(0))} I_j(XW)$. Averaging the cutoff on $b_k$ gives $Y^{kj}(Y^k)^{g_k}$. Start at $F_d=f$ with $W=1$ and repeat, each time replacing W by $Y^k$. This proves (1).

## Application to the elliptic linear system

Take $p>d+1$ good. Let L have degree d and let $P\in E(\mathbb Q_p)$. Use primitive coordinates on the sections in L and evaluate y at P in an integral trivialization. Write
$$
M_T(X,Y)=\frac{1-q^d}{1-q}\mathbb E_{\rm prim}\left[J_y(Y)X^{v(y(P))}\right],
\qquad T=L(-d[P])\in E(\mathbb Q_p).
$$
Here T is a point via the Picard group. Let e be the greatest depth with $T=0\bmod p^e$, allowing $\infty$ at the identity. Write $h=\#E(\mathbb F_p)$, $c=h/p$ and use $N_k$ from yun-hyperplane-masses.md. Define
$$
A_0=1,\quad A_k=\frac{c N_k}{(1-q)D_k}\ (k>0),\qquad
B_i=\frac{(-q)^i Y^{\binom i2}(X;Y)_i}{D_i(qX;Y)_i},\qquad
R=q^d X^d Y^{d(d-1)}.
$$
Then
$$
c M_T(X,Y)=\sum_{i=0}^{d-1} A_{d-i} B_i+
 B_d h(1-R)\sum_{l=0}^{e-1}(pR)^l .\tag{2}
$$
In particular at $X=Y^{-k}$ for $0\le k<d$ the continued value is independent of the class T and of P, and the sum terminates at $i=k$.

Integrate first on $\mathrm{Sym}^d E(\mathbb Z_p)$ with its smooth gauge. The Abel map has smooth projective-space fibers, so the unmarked integral is $A_d$ by (1) in the previous note. Use the generating variable z for d and take characters of the Abel sum relative to P. The unmarked series is $\sum A_k z^k$ for the trivial character and 1 for every nontrivial character, by the uniform fiber average. Restrict all series to degrees through d. They factor by support on the residue curve: the lift spaces of disjoint divisors multiply, as do the orders and the characters. Marking P changes only the factor at the reduction of P.

That change is the same as at 0 on the affine line, with an additive character on the sum of the roots trivial on $p\mathbb Z_p$ for conductor 0 or 1, and of conductor $p^j$ for character depth $j\ge2$. Indeed the formal logarithm on the marked disc takes the sum to addition. For a cluster of size $k\le d$ the roots have valuations at least $1/k>1/(p-1)$. The logarithm and its inverse preserve the integral order generated by the parameter: in the monogenic algebra, the kth power of the parameter belongs to p times the algebra, so the log and exponential coefficients (denominators bounded by those of n and $n!$, respectively, using the invariant differential or its iterated derivation) give convergent integral series. The roots transform by an isometry. In symmetric coordinates the absolute Jacobian is 1 by the Vandermonde ratio and the individual derivatives, away from the null locus of collisions. The valuation of evaluation at P is the valuation of the constant term in this disc.

Use the full affine-line series to compute this ratio of disc factors since the other factors cancel. For the trivial additive character, (1) divided by its unmarked generating series gives $\sum B_i z^i$: the coefficient identity is
$$
\frac{(q;Y)_d}{(qX;Y)_d}=\sum_{i=0}^d {d\brack i}_Y (-q)^i Y^{\binom i2}\frac{(X;Y)_i}{(qX;Y)_i}
$$
by terminating q-Chu–Vandermonde. For a nontrivial additive character the unmarked series is 1, and (1) gives the degree d coefficient $B_d R^{j-1}$. This agrees with $B_d$ at $j=1$ as required on the marked disc. Fourier inversion on $E(\mathbb Q_p)$ with volume c now gives (2): the sum of characters of depth at most j is $hp^{j-1}$ on the jth kernel and zero elsewhere for $j\ge1$. The geometric series converges absolutely in the starting range for $d\ge2$. The formula at a point follows by continuity from finite congruence averages (first truncate all ideal indices for large t and then continue).

## Cubic directions outside the curve

Fix the reduction of the divisor $\bar y=\sum n_Q Q$, with $Q$ closed points of residue degrees $f_Q$. The conditional mean over lifts is
$$
\mathbb E[J_y(Y)\mid \bar y]=\prod_Q \prod_{j=1}^{n_Q}(1-Y^{j f_Q})^{-1} .
$$
Indeed the divisor flags in the previous note must start inside $\bar y$ and each fixed chain contributes weight 1 apart from $Y^{\rm length}$: lift counts cancel the probability for the new linear conditions after reduction. Initial copies of the entire divisor give the geometric factor for pulling out p. Equivalently these are independent partitions at each Q. For $d=3$ the mean times $D_3$ becomes
$$ 1+(\#\bar y(\mathbb F_p)-1)(Y+Y^2)+\epsilon(\bar y)Y^3,$$
where $\epsilon$ is the sign of Frobenius on distinct roots and zero for a collision. Sum this over the $p+1$ lines through x. The coefficient of $Y+Y^2$ is $h-1$ for x on the cubic and $-a_p$ otherwise, by counting incident pairs. The sum of signs for x on the cubic equals $-a_p$ less a further 1 if x is not a flex, using the degree-two residual map from x and removing the tangent line. Away from the curve the sum is $O(\sqrt p)$ when the cubic has $j(E)\ne0$ and $p>3$: projection from x has transitive geometric group in $S_3$ and cannot be cyclic, since an order-three automorphism then has to be a translation with genus-one quotient. Apply the curve bound to the sign double cover of the line pencil, of genus at most two, omitting at most six branch or collision parameters. For $j(E)=0$ the cyclic exception is real.

Checks: radon15.py compares 747 conditional coefficients and 27,225 line pencils, with additional cyclic negative controls. mark15.py directly tests the marked monic and elliptic averages. stair15.py independently checks (1) by triangular lattices, including a nonzero depth-two cubic coefficient at degree 9 in Y. Marked.lean checks the clipping ideal identity, the character multiplier algebra and the vanishing factor at $X=Y^{-k}$. No summation of an infinite-level Fourier section outside a proved convergence region is implicit here.
