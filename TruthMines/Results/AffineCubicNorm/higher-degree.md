# A uniform scalar reduction criterion for affine Iwasawa orders

## Results

Use the affine group, representations and notation of the [cubic case](README.md), now with $q=p^f$, $f\ge3$, and the unramified coefficient extension $S/R$ of degree $f$. Put $R=\mathbb Z_p[[T]]$ and take a **full** orbit $O$ of $f$ indices under multiplication by $p$ modulo $q-1$. Let $z_\bullet$ be Frobenius-compatible, taking unit values off $O$ and
$$
 z_i=T^\lambda u+p^f c,\qquad i\in O,\quad
 u\in S^\times,\quad c\in S,\quad \lambda\ge1.
$$
Write $\mathcal J_m$ for the nonlinear determinant image of matrices of size $m$ with those linear determinants fixed exactly. All image comparisons below are modulo $(p^{2f},T^\lambda)$.

**Theorem A.** Suppose every monic polynomial of degree $f$ over $\mathbb F_p$ has an irreducible translate by a constant in $\mathbb F_p$. Then
$$
 \mathcal J_m=\mathcal J_1 \quad\text{for every }m\ge1
$$
for every $\lambda$ and every choice of data above. Here is an explicit sufficient arithmetic condition. Write $H=f!$. It suffices that
$$
 \begin{gathered}
 \text{every prime divisor of }f\text{ divides }p-1,\qquad
 4\mid f\ \Longrightarrow\ 4\mid p-1,\\
 \sqrt p>2+(f-2)H+fH .
 \end{gathered} \tag{A}
$$
This gives infinitely many primes for each fixed degree. The size bound is deliberately coarse. The [quartic theorem](quartic.md) proves equality for $f=4$ at **every** prime and length, including primes at which the translate hypothesis fails. In degree three the exact answer is the [cutoff theorem](README.md).

The proof gives a test for the entire image and its cardinality. Some orbits have zero image, as explained in §1. Otherwise divide the nonlinear determinant by $(-1)^{f-1}p^f z_*$ where $z_*=\prod_{j\notin O}z_j$ is a unit. The resulting $Q$ is taken modulo $(p^f,T^\lambda)$. Let $D=\lceil\lambda/f\rceil$. Under the translate hypothesis the common image after this division consists exactly of the following disjoint sets.

* For $0\le d<D$ take those $Q$ with $\operatorname{ord}_T\bar Q=fd$ and $Q\in(p,T^d)^f$ in the truncated ring.
* For $d=D$ take all $Q\in(p,T^D)^f$. These have $\bar Q=0$.

For example, put
$$
 B_d=\sum_{j=0}^{f-1}\max(0,\lambda-(f-j)d).
$$
The number of values is
$$
 p^{B_D}+\sum_{d=0}^{D-1}(p-1)p^{B_d-1}.
 \tag{B}
$$
Indeed the $j$th digit at $p$ may have arbitrary coefficients starting at degree $(f-j)d$ and below $\lambda$. For $d<D$ one leading coefficient must be nonzero.

## 1. Reduction to the trace of a semilinear power

The affine block proof of [the cubic case, §§1–2](README.md) applies with $f$ in place of 3. We include the points that change. For two different indices the translation weights $w_{ij}$ satisfy
$$
 w_{ij}+w_{ji}=f,\qquad w_{ij}+w_{jk}\ge w_{ik},
$$
with $w_{ii}=0$. Indeed the opposite Gauss sums multiply to a unit times $p^f$, and multiplication of isolated entries gives the triangle inequality. Thus each closed path of off-diagonal steps has weight at least $f$. Diagonal entries agree with the corresponding linear coordinate modulo $p^f$. Eliminating the complementary unit blocks by a Schur complement preserves these bounds and supplies the determinant factor $z_*$ modulo $p^f$.

Within $O$ the weights are invariant by Frobenius and at least 1. As in the cubic case, the Gauss sum for the difference character is $p/(p-1)$ times the sum on the nonzero trace-zero elements. If there is a step of weight 1 it generates the orbit, since otherwise there is a closed path of weight below $f$. Write $\sigma$ for its Frobenius power, in row-to-column order. A forward distance $j$ then has weight exactly $j$ for $1\le j<f$. The forward path gives the upper bound and using the complementary path gives the lower bound. In particular this step is unique. The orbit of 1 has such a step, since the sum on the trace-zero elements at exponent $1-p$ reduces to 1 by the same power sum as in degree three, using $p^{f-1}(p-1)<p^f-1$.

In the determinant expansion a family of moving edges is balanced. If an orbit vertex is unused by a nonempty family, its full diagonal determinant is a factor and belongs to $(p^f,T^\lambda)$. Decompose by exact moving entries before summing over the within-block permutations to see this divisibility. The product with the moving entries therefore vanishes. The term without movement vanishes as well. If all weights within $O$ are at least 2, any family using every vertex has weight at least $2f$ and the whole image is zero.

Otherwise a closed path has weight divisible by $f$. To contribute, a moving family must have weight $f$ and use every vertex, so consists precisely of the forward cycle with one entry per block. With effective diagonal block $D_0$ and forward block $pU$ at $i$, put $W=\operatorname{adj}(D_0)U$. The cofactor expansion for this cycle gives
$$
 \det\rho(A)\equiv(-1)^{f-1}p^f z_* Q_f(W),\qquad
 Q_f(W)=\operatorname{tr}(W\sigma W\cdots \sigma^{f-1}W).
 \tag{1}
$$
The sign is the sign of the block cycle, as one sees by factoring invertible formal diagonal blocks before comparing the coefficient of the moving term. Every two by two minor of $W$ lies in $(p^f,T^\lambda)$ by the adjugate identity. For scalars $W=U$ and $Q_f$ is the norm. Conversely every scalar norm occurs by taking the complement idempotents with the desired linear coordinates and the forward entries $pU$ and their conjugates using isolated translation entries. Their coefficients are integral by the weight-one calculation. These arguments work for either choice of generator whenever applicable. The identity blocks put the scalar image in every matrix image.

## 2. An all-degree estimate for nearly rank-one matrices

Let $W$ be any square matrix over $S$ with its two by two minors in $(p^f,T^\lambda)$. Put $Q=Q_f(W)$. Let $a$ be the least order of a residue entry modulo $p$, with infinite order allowed. If $a\ge D$, every entry belongs to $(p,T^D)$, giving the last stratum immediately.

Otherwise choose a pivot of order $a$. Multiplying $W$ by a scalar unit and hence $Q$ by its norm, normalize this entry to $A=T^a+p h$. Denote its column by $U$, its row by $V$, and put $\widehat W=UV/A$. We use the Laurent ring over the integers of the unramified extension modulo $p^f$. There
$$
 W-\widehat W\ \in\ \sum_{j=0}^{f-1}p^j T^{\lambda-(j+1)a}S
$$
entrywise, by the minor condition and the geometric expansion of $1/A$. Both $W$ and $\widehat W$ have lower bounds $(1-j)a$ on their exponents at digit $j$, since the column and row belong to $(T^a,p)$ entrywise. In a product of $f$ entries with at least one difference, the lower bound at digit $j$ is therefore $\lambda+(f-2-j)a$. In particular
$$
 Q\equiv Q_f(\widehat W)=N(V\sigma U/A)
     \pmod{(p^f,T^\lambda,p^{f-1}T^{\lambda-a})}.
 \tag{2}
$$
The equality follows by multiplying the outer products and taking the trace. Congruences with the displayed positive powers of $T$ mean membership in the indicated submodules of series with those **lower bounds** on the exponents. They are not ideals of the full Laurent ring.

Let $d$ be the lesser of $D$ and the order of the reduction of the contraction $V\sigma U/A$. Then $d\ge a$. The contraction has lower bound $(1-j)a\ge (1-j)d$ at every digit $j\ge1$ and order at least $d$ at digit zero. In its norm the $j$th digit thus starts at $(f-j)d$. The error in (2) respects these bounds since $\lambda-a\ge D$. If $d<D$, the first nonzero exponent modulo $p$ is exactly $fd$ by the norm of the leading coefficient. This proves the upper bound on the image in Theorem A, without any hypothesis on $p$.

## 3. When scalar norms fill the estimate

Write $k=\mathbb F_{p^f}$. Let $e_i(x)$ be the elementary symmetric functions of the conjugates of $x$. The translate hypothesis says exactly that each choice of $e_1,\ldots,e_{f-1}$ in $\mathbb F_p$ occurs at an $x\in k$ of degree $f$. At any such $x$ the differential onto these $f-1$ coordinates is surjective. Indeed over a splitting field the full Jacobian in the $f$ conjugate variables has Vandermonde determinant, nonzero because the conjugates are distinct. These variables are independent after extending scalars by separability. Thus every prescribed list of $f-1$ series in $R$ is realized by the $e_i(B)$ of one $B\in S$, by lifting successively modulo powers of $(p,T)$. At each step the induced map on homogeneous terms is the same surjective linear map on every monomial.

Every unit of $R$ is a norm of an $S$-unit by the finite-field norm and trace, as in [the cubic argument](reduction.md). For $d=0$ this suffices. Otherwise write a target in one of the stated strata as
$$
 Q\equiv V\left(T^{fd}+\sum_{j=1}^{f-1}p^j T^{(f-j)d} A_j\right)
   \pmod{(p^f,T^\lambda)},\qquad V\in R^\times,\quad A_j\in R .
$$
For $d<D$ first choose $\bar V$ from the leading digit. For $d=D$ take $V=1$. All other coefficients can be chosen in increasing order of the digit using the support bounds. Realize the $A_j$ as $e_j(B)$. The right side is $V N(T^d+pB)$, since the last term of the norm is zero modulo $p^f$. This proves equality and (B).

## 4. Why condition (A) suffices

This is an application of the Frobenius-cycle method for prime polynomials in very short intervals. Compare [Kurlberg–Rosenzweig, §2.3](https://arxiv.org/abs/1802.01215) and [Entin, Theorem 1](https://arxiv.org/abs/1810.07512). We give the argument with an explicit coarse constant since the polynomial need not have distinct critical values.

Let $P$ be monic of degree $f$ over $\mathbb F_p$. Under (A) one has $p>f$. Remove from the projective $t$-line infinity and the critical values of $P$, at most $f$ points geometrically. Over the remaining open set use the finite étale cover ordering all the roots of $P(X)=t$. It has degree $f!$. Choose a geometric connected component by taking $t=\tau^{-f}$ and labeling the Laurent expansions $X_i$ by $\tau X_i\equiv\eta^i\bmod\tau$, where $\eta$ is a primitive $f$th root and $i\bmod f$. These expansions exist and are unique by simple-root lifting for $\tau^fP(Y/\tau)=1$.

The change $\tau\mapsto\eta^{-1}\tau$ permutes this labeling by $i\mapsto i+1$ within the same component, since it is an automorphism over the geometric base. The coefficient Frobenius fixing $\tau$ sends it to the labeling $i\mapsto pi$. Thus the Frobenius translate of the chosen component is also its translate by the labeling permutation $i\mapsto pi+1$. This permutation is an $f$-cycle under (A). Indeed the $n$th iterate at 0 is $(p^n-1)/(p-1)$. At each odd prime $l\mid f$ its valuation is $v_l(n)$ by successive binomial expansions. At 2 the same holds if $4\mid f$, and parity suffices when $2$ divides $f$ exactly once. Thus the first return is at $f$.

Twist the chosen component by the inverse labeling permutation composed with Frobenius. This gives descent to $\mathbb F_p$, since on a finite field of definition enlarged by a multiple of the permutation order the iterated descent map is ordinary Frobenius of that field. Equivalently one descends the finite cover by this cyclic descent datum and takes its smooth projective completion. A rational point away from the removed values now gives roots permuted in one cycle, hence an irreducible polynomial $P(X)-t$.

The resulting curve is geometrically connected and has degree at most $H$ over the line. The geometric component cover is Galois with group a subgroup of the symmetric group, by ordering all roots, so the ramification is tame. Riemann–Hurwitz gives $2g\le 2+(f-2)H$. At most $fH$ geometric points lie over the removed values. By the Hasse–Weil bound the number of rational points is at least $p+1-2g\sqrt p>fH$. This proves existence for every $P$.

The congruence restrictions in (A) are necessary for the **translate hypothesis**. Apply it to $X^f$, which immediately excludes $p\mid f$. Frobenius on roots of a nonzero constant translate has the form $i\mapsto pi+c$ modulo $f$. Transitivity forces $p\equiv1$ modulo each prime divisor $l$ of $f$, since otherwise there would be a fixed point modulo $l$. Modulo 4 a multiplier congruent to $-1$ makes the square of the permutation trivial, impossible when $4\mid f$. Failure of the translate hypothesis alone does not decide scalar reduction.

## 5. Small fields

The [coefficient check](checks/translates.py) removes the next-to-leading coefficient by translation when $p\nmid f$, then uses scaling of the variable and polynomial. Both operations preserve the completion question. For every remaining list it tests the nonzero constants by taking gcds with the polynomials $X^{p^i}-X$ for $1\le i\le\lfloor f/2\rfloor$. This excludes every possible degree of a proper irreducible factor needed to detect reducibility.

In degree five it finds **all** lists completable at $p=31,41,61$, so Theorem A and the count (B) apply at every length for these primes as well. At $p=11$ exactly 715 of the 14641 lists fail. In degree four at $p=11$ there are 11 missing lists among 1331. The absence of a degree-four preimage is different from the absence of a preimage anywhere in $\mathbb F_{p^4}$, since elements in proper subfields can have the same first three symmetric functions. Theorem B does not rely on any of these searches.
