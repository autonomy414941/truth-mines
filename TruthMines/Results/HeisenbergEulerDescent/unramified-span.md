# Which hidden determinant classes can be unramified Euler quotients?

## Theorem 11

Use the notation of [Theorems 1](determinants.md) and [8](propagation.md), with $p$ odd, $E$ extraspecial of exponent $p$, $|E|=p^{1+2r}$, $Z=\langle z\rangle$, $G_j=E\times C_{p^j}$. Write $t$ for a generator of the cyclotomic direction, $T=t-1$, $A=E/Z$, $O=\mathbb Z_p[\zeta]$, $\pi=\zeta-1$.

Consider finite products of local inverse Euler determinants and their inverses
$$
 \mathcal F(\tau,\xi)=
 \prod_v \det P_v\big(\tau(g_v)\xi^{e_v}\big)^{m_v},
 \qquad g_v\in E,\quad e_v\in\mathbb Z_p\setminus\{0\},\quad
 m_v\in\mathbb Z,\quad P_v\in\mathbb Q_p[X].
 \tag{11.1}
$$
Here $\tau$ runs over the irreducibles of $E$ and $\xi$ over all $p$-power roots. Assume the determinants are defined and nonzero. For a good unramified place of a pure motive one uses the inverse local polynomial in the chosen twist with coefficients in $\mathbb Q_p$ and the two projections of Frobenius. There are **no inertia projections** in (11.1).

Assume two tests.

1. On the linear characters a single unit in $\mathbb Z_p[[T]][A]$ realizes all values. Equivalently the integral abelian quotient test passes at every finite layer, by injectivity of rational evaluation and passage to the limit.
2. At every $\xi$ a single unit in $\mathbb Z_p[\xi][E]$ realizes all the values there.

Lift the abelian unit integrally and divide by its determinants. This normalizes the tuple to have linear coordinates 1. By [Theorem 8](propagation.md) its class has a well-defined obstruction function $D:\mathbb Z_p\to O$, independent of the lift. Fix $N\ge1$ and suppose the tuple lifts at every $j<N$. Then $D$ is divisible pointwise by $p^{N-1}$ and
$$
 f(x)=D(x)/p^{N-1}\bmod pO
$$
is a function on $\mathbb Z/p^{N-1}$ with values in $O/pO$. It gives precisely the class at layer $N$. For arbitrary normalized families passing the root tests, **all** such functions are possible by Theorem 8. All proper sections also pass at $N$.

For the Euler products (11.1) the **exact** range of $f$ is as follows.

* One has $f(0)=0$.
* For each $0\le h\le N-2$ put $k=N-1-h$ and write, uniquely, for $u\in(\mathbb Z/p^k)^\times$,
$$
 f(p^h u)=\sum_{a=1}^{p-1} g_{a,u}\,c_{a,h}(u),\qquad
 g_{a,u}=\frac{\zeta^{au}-1}{\pi}\bmod pO,\quad c_{a,h}(u)\in\mathbb F_p.
$$
  The division is made before reduction. For each $a,h$ there is exactly one condition
$$
 \sum_{u\in(\mathbb Z/p^k)^\times} u\,c_{a,h}(u)=0
                      \quad\text{in }\mathbb F_p. \tag{11.2}
$$

In particular a first failure is impossible at $N=1$. The range at $N$ is an $\mathbb F_p$-space of dimension
$$
 \boxed{(p-1)(p^{N-1}-N)} .
$$
The full joint kernel has dimension $(p-1)p^{N-1}$. At $p=11,N=2$ the two dimensions are 90 and 110. At every nonzero class the order grows by $p$ per layer thereafter.

The range statement here first concerns local polynomials. The [arithmetic realization](hyperelliptic.md) attains it by actual unramified places and **one weight-12 motive** at $p=11,r=1$ through any fixed finite depth, simultaneously for every integer twist $n\ge8$. This result concerns the error in dropping a relative Euler correction. It is consistent with ETNC accounting for the corresponding local cohomological terms.

## 1. What the linear quotient removes

Lift the abelian unit $b(t)$ as follows. Lift $b(1)$ arbitrarily to a unit of $\mathbb Z_p[E]$ by locality. The remaining unit belongs to $1+T\mathbb Z_p[[T]][A]$ and is a convergent product of factors $1+c T^l g$ with $l\ge1$, $c\in\mathbb Z_p$, $g\in A$. To see this, match the coefficient of $T^l$ by such factors in increasing order of $l$. Lift each $g\ne1$ by a noncentral element of $E$ and lift 1 by 1. This gives a lift over the full Iwasawa ring. Specialization at torsion characters preserves convergence.

Use the additive $p$-adic logarithm with $\log p=0$ and all roots of unity killed. It is defined on each finite extension by removing valuations and the torsion in the units, or by using powers to make a unit close to 1. It commutes with automorphisms. For a tuple $B$ consider its nonlinear logarithm at $\rho_1$, divided by $p^r$, minus the **average** of its linear logarithms. The nonlinear representation of a noncentral element has every $p$th root as eigenvalue equally often. The linear characters have the same uniform distribution. Hence this difference is zero for every factor in (11.1) at a noncentral $g_v$. It is also zero for every lifted factor of $b(t)/b(1)$ by the same argument. The lift of $b(1)$ contributes a constant independent of the cyclotomic variable.

For $g_v=z^{a_0}$ write $e_v=p^h w$, $w\in\mathbb Z_p^\times$, and combine the data at fixed $h$ and $a\equiv a_0/w\bmod p$ into a function $U_{a,h}(X)$ by multiplying $P_v(X^w)^{m_v}$. These functions need only be evaluated on $p$-power roots. They take values in the respective cyclotomic fields and commute with Galois action. The $a=0$ factors cancel. The normalized logarithms $y_j$ of Theorem 8 at primitive $\xi_j$ thus satisfy
$$
 y_j=c+\sum_{a,h}
 \frac{\log U_{a,h}(\zeta^a \xi_j^{p^h})
          -\log U_{a,h}(\xi_j^{p^h})}{\pi}, \tag{11.3}
$$
where $c\in\mathbb Q_p(\zeta)$ is constant. This is an identity in the rational tensor product with $\zeta$ and $\xi_j$ independent. It can be checked under every embedding. The left side is integral in $O\otimes O_j$ by the root tests. We do not assume integrality term by term. If there are no central terms then $D=0$ by the trace formula.

## 2. The integral logarithm in one conductor

Put $K_s=\mathbb Q_p(\xi_s)$, $O_s=\mathbb Z_p[\xi_s]$, choosing a compatible system. For $s\ge2$ write
$$
 O_s=O_{s-1}\ \oplus\ V_s,\qquad
 V_s=\bigoplus_{i=1}^{p-1} \xi_s^i O_{s-1}.
$$
This follows from the monic relation $\xi_s^p=\xi_{s-1}$ and the degree. Let $\operatorname{pr}_s$ discard the first summand, also over the fields. For any $a,h$ and $s\ge2$ we claim
$$
 \operatorname{pr}_s\log U_{a,h}(\xi_s)\in V_s . \tag{11.4}
$$
Indeed consider $j=h+s$ in (11.3). A term with $j-h'=s'\ge2$ lies in $O[1/p]\otimes V_{s'}[1/p]$, since the shift by $\zeta^a$ acts trivially on the preceding field and diagonally on the basis powers. A term with $s'\le1$ involves only the first cyclotomic field and the independent central root. The direct sum decomposition down to $O_1$ is integral. For exponent $1\le i<p$ in $V_s$, the coefficient at $\xi_s^i$ is the sum of the corresponding coefficients of the logarithms multiplied by $(\zeta^{ai}-1)/\pi$. These multipliers form a $\mathbb Z_p$-basis of $O$. For $i=1$ they are the successive partial sums $1,1+\zeta,\ldots,1+\cdots+\zeta^{p-2}$, and varying $i$ permutes them. This proves (11.4) and the uniqueness used in the theorem.

Define the first derivative modulo $p$ on $O_s$ by representing an element as $Y(\xi_s)$ and taking $Y'(1)\bmod p$. It is well defined for $s\ge1$ since the cyclotomic polynomial at $1+T$ reduces to $T^{\varphi(p^s)}$ and $\varphi(p^s)\ge2$. The following elementary property is important:
$$
 \begin{array}{ll}
 s=1:& \log u\in O_1\text{ and has derivative zero for all }u\in K_1^\times,\\
 s\ge2:& \operatorname{pr}_s\log u\text{ integral implies it has derivative zero}
 \quad(u\in K_s^\times).
 \end{array} \tag{11.5}
$$

For a unit write $u=H(\xi_s)$, with $H(X)\in\mathbb Z_p[X]$ and $H(1)$ a unit. The integral series in $X-1$
$$
 \mathcal L H=\frac1p\log\frac{H(X)^p}{H(X^p)}
$$
has derivative zero at 1. Indeed the ratio lies in $1+p\mathbb Z_p[[X-1]]$ by Frobenius, and direct differentiation gives zero. For $s\ge2$ the difference between $\log u$ and $(\mathcal L H)(\xi_s)$ lies in $K_{s-1}$, and discarding integral powers of $\xi_s^p$ does not change the derivative. This proves the unit case there. At $s=1$, a unit is a product of a Teichmüller unit, a power of $\xi_1$, and an element of $1+(\xi_1-1)^2 O_1$. This last group has logarithm in $(\xi_1-1)^2O_1$ by the convergent series. For arbitrary $u\in K_1^\times$ apply this to $u^{p-1}$ divided by a power of $p$.

For the remaining valuation issue at $s\ge2$, write $u=(1-\xi_s)^n H(\xi_s)$ with a unit factor. If $\operatorname{pr}_s\log u$ is integral, then $p\mid n$. To prove it let $\tau$ send $\xi_s$ to $\xi_1\xi_s$ over $K_{s-1}$. On integral projected elements $\tau-1$ has image in $(\xi_1-1)O_s$. But
$$
 \frac{1-\xi_1\xi_s}{1-\xi_s}=1+x,\qquad
 v_p(x)=b=\frac1{p-1}-\frac1{\varphi(p^s)}.
$$
The logarithm of this ratio has valuation $pb-1<1/(p-1)$. Indeed the term of degree $p$ has uniquely least valuation. Among terms with a given $p$-part of the degree, the corresponding power of $p$ is least, and the successive differences for degrees $p^l,p^{l+1}$ are $(p-1)p^l b-1$, negative at $l=0$ and positive thereafter. This proves the divisibility. Now replace $u$ by the unit obtained on dividing by $(1-\xi_{s-1})^{n/p}$. The projected logarithm is unchanged. This finishes (11.5).

## 3. The moment and the zero class at the origin

Let $D_N$ denote the finite trace sum in Theorem 8. It agrees with $D$ modulo $p^N O$. For nonzero $i=p^h u\bmod p^N$, $p\nmid u$, finite Fourier summation in (11.3) gives
$$
 D_N(i)=p^h\sum_{a=1}^{p-1}
     \frac{\zeta^{au}-1}{\pi} C_{a,h,N-h}(u),\qquad
 C_{a,h,e}(u)=\sum_{s=0}^e
      \operatorname{Tr}_{K_s/\mathbb Q_p}
       \big(\xi_s^{-u}\log U_{a,h}(\xi_s)\big). \tag{11.6}
$$
Indeed terms factoring through $p^{h'}$ with $h'>h$ sum to zero, and for $h'<h$ the change of variable at the shifted root gives multiplier zero. For $h'=h$ there are $p^h$ preimages of each root. At the origin, for every sufficiently large layer all the shifts permute the roots and cancel in the sum. The remaining constant contributes $p^j c$ at layer $j$, so $D(0)=0$.

Fix $h\le N-2$, put $e=N-h=k+1$, and suppress $a,h$. The basis property and divisibility of $D$ imply $C_e(u)\in p^{e-1}\mathbb Z_p$. The last trace uses only the projected logarithm since $p\nmid u$. By (11.4) it is divisible by $p^{e-1}$, so $C_{e-1}(u)$ has that divisibility too. For $Y(\xi_e)=\operatorname{pr}_e\log U(\xi_e)$ with $Y$ integral, the contribution of the last trace to $C_e(u)/p^{e-1}\bmod p$ is
$$
 -\sum_{i\equiv u\bmod p^{e-1}}[X^i]Y(X)
$$
by the primitive-root trace formula. Its moment (11.2) is zero by (11.5).

For the remaining part use rational Fourier inversion at layer $e-1$. The polynomial with coefficients $C_{e-1}(i)/p^{e-1}$ at $X^i$, $0\le i<p^{e-1}$, has value $\log U(\xi_{e-1})$ there. Keep only indices prime to $p$. Their coefficients are integral as just proved. At $e-1\ge2$ their value is the projected logarithm, so the derivative vanishes by (11.5). At $e-1=1$ the discarded term is a constant and is integral since the full logarithm and the retained sum are integral. The derivative again vanishes. This proves (11.2). The number of free coefficients is
$$
 (p-1)\sum_{k=1}^{N-1}(\varphi(p^k)-1)=(p-1)(p^{N-1}-N).
$$

## 4. Realizing all allowed vectors by local polynomials

Fix one $a,h$ and put $M=p^k$ with $k=N-1-h\ge1$. For a prescribed vector $c(u)$ satisfying (11.2) we can choose an integral polynomial $H(X)$ of degree less than $M$ with $H(1)$ a unit such that the coefficients of $\mathcal L H$ at the indices prime to $p$ in $\mathbb F_p[C_M]$ equal $c(u)$. Here $\mathcal L$ is evaluated as a series at the cyclic generator. To prove this, start with $\sum c(u)X^u$ and adjust its constant coefficient to make its value at 1 zero. Its derivative there is zero, so it belongs to $(X-1)^2$ modulo $p$. For every $2\le l<M$ the series
$$
 \mathcal L(1+(X-1)^l)
$$
starts with $(1-p^{l-1})(X-1)^l$. Thus these series span that whole ideal modulo $(p,(X-1)^M)$. Take products of the corresponding units to realize the desired sum. Reduce the product modulo $X^M-1$ to obtain $H$. This last step preserves the cyclic logarithm since the two evaluations at $X$ and $X^p$ are unchanged. For indices prime to $p$, the coefficients of $\mathcal L H$ equal those of the rational group-algebra logarithm of $H$, since the subtracted term uses only powers of $X^p$.

Take
$$
 P(X)=\frac{1-X^M+pH(X)}{1+pH(0)}.
$$
This has constant 1, degree $M$, and unit leading coefficient. Use the quotient of the factors at $z^a t^{p^h}$ and $t^{p^h}$. On linear characters the factors cancel. At a root $x$ of order dividing $M$, the polynomial specializes to $pH(x)/(1+pH(0))$. The ratio before raising to $p^r$ is $H(\zeta^a x)/H(x)$ in $1+\pi(O\otimes\mathbb Z_p[x])$. At higher roots one can divide numerator and denominator by the common invariant $1-x^M$. The remaining terms are units since $v_p(1-x^M)\le1/(p-1)$ and $p/(1-x^M)$ has positive valuation. Again their ratio is in $1+\pi(O\otimes\mathbb Z_p[x])$. The $p^r$th power passes every integral root test. At all layers below $N$ the ratio comes from the unit $H(z^a t^{p^h})/H(t^{p^h})$.

In (11.6) the contribution through conductor $k$ to $C_{k+1}(u)/p^k$ at unit indices is exactly the cyclic coefficient of $\log H$ by Fourier inversion. The top trace of $\log P(\xi_{k+1})$ vanishes modulo $p^{k+1}$. Indeed discard the invariant scalar and $1-\xi_{k+1}^M$ in the logarithm since $p\nmid u$. The remaining logarithm is divisible by $1-\xi_{k+1}^M$, as
$$
 v_p\big(p/(1-\xi_{k+1}^M)\big)=1-1/(p-1)\ge1/(p-1).
$$
The logarithm preserves this lower bound by its series. The trace formula on powers shows $\operatorname{Tr}_{K_{k+1}/\mathbb Q_p}((1-\xi_{k+1}^M)O_{k+1})\subset p^{k+1}\mathbb Z_p$, since shifting the exponent by $M$ cancels the $p^k$ term. This proves that the class is exactly the desired vector. Multiplying the independently chosen factors gives every function asserted.

The [finite checks](checks/moments.py) test the spanning calculation and, at $p=3$, also compute the actual rational quotient in the cyclic algebra with its central root before reduction.

## 5. Reading the obstruction on the unsplit cyclic ring

For the closed polynomial statement in [the formal definitions](Statement.lean), one can read $f$ without a logarithm. At the first possible failure write the nonlinear coordinate at layer $N$ as $s=1+p^{r-1}\pi b$. The proper-section and root results in Theorems 1 and 8 imply $b^2\in pB_N$ because its reduction lies in the square-zero joint ideal. It follows that
$$
 \log(s)/(p^{r-1}\pi)\equiv b\bmod pB_N .
$$
Indeed for every power $l\ge2$ the factor $(p^{r-1}\pi)^{l-1}/l$ is integral, and the series converges. In the cyclic basis the coefficient on the left is $D_N(i)/p^{N-1}$ by Fourier inversion. Thus $f(i)$ is the coefficient of $\bar b$ at $t^i$. For $h=0$, $a=1$, $r=1$ this is precisely
$$
 s\equiv1+\sum_{i=0}^{p^{k+1}-1}(\zeta^i-1)c(i\bmod p^k)t^i
          \pmod{p\pi B_{k+1}},
$$
with arbitrary lifts of the coefficients and $c$ set to zero at nonunits. Conversely (11.2) is necessary for such a polynomial since §4 gives the lower layers and all the root tests for **every** $H$ with $H(1)$ a unit. The basis decomposition in §2 isolates this single central direction.

A second verification for $k=1$ uses $H(t)^p$ modulo $(p^2,t^p-1)$. Its coefficient at each nonconstant $t^i$ is divisible by $p$ and $H(t)^p\equiv H(1)\bmod p$. The corresponding coefficient of $\mathcal L H$ modulo $p$ is therefore the coefficient of $H(t)^p$ divided by $pH(1)$ modulo $p$. This follows directly from the logarithm on $1+p\mathbb Z_p[C_p]$ and $t^p=1$.
