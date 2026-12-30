# How large must an individual Euler polynomial be?

## Theorem 15

Use the unramified quotients and two tests of [Theorem 11](unramified-span.md), with individual degrees bounded by $R$ as in [Theorem 14](bounded-rank.md). The number of factors and all multiplicities are unrestricted. For every $N\ge2$ the **least** bound giving the entire first-failure space at layer $N$ is
$$
 \boxed{R_N=\max\{1,\varphi(p^{N-1})-2\}.}
$$
This is also the least bound giving the entire image $\mathcal E_N$ of [Theorem 13](all-layers.md), including classes visible at earlier layers. The result is exact for the local polynomial problem. For arithmetic motives we give a lower bound on the rank and a construction within a factor of four at 11.

Here is a more detailed statement. In a single direction $a,h$, put $k=N-1-h$, $M=p^k$, $m=M/p$, $e=\varphi(M)$, $d=\min(R,e-2)$. For $R\ge m$, the dimension of the possible vectors $c_{a,h}$ is
$$
 \boxed{\varphi(m)+d-\lfloor d/p\rfloor.} \tag{15.1}
$$
This includes $k=1$ with $\varphi(1)=1$. All the directions can be prescribed independently in this range. Thus if $R\ge p^{N-2}$, sum (15.1) over $1\le k<N$ and multiply by $p-1$ to obtain $\dim X_N(R)$. At $p=11,N=3$ the dimensions for $R=11,99,107,108$ are respectively $290,1090,1170,1180$. For $R<108$ a missing vector has $c(1)=2,c(2)=-1$ in one direction with $h=0$, all other coefficients zero.

For $p=11$ and the fixed tower of [Theorem 6](unramified.md), a **single weight-12 motive of rank $4R_B$** realizes the full image at each $N\le B$ by disjoint unramified omissions, for each fixed integer twist $n\ge8$. As in Theorem 13 the sets may depend on $n$. The simultaneous construction in [Theorem 12](hyperelliptic.md) uses the larger rank $4p^{B-1}$.

## 1. The primitive projection

Throughout write $T=X-1$. Retain the notation $K_s,O_s,V_s,\operatorname{pr}_s$ of Theorem 11, with $\pi_s=\xi_s-1$ and $e_s=\varphi(p^s)$. View a vector in a direction as a polynomial
$$
 C(X)=\sum_{\substack{1\le u<M\\p\nmid u}} c(u)X^u
        \ \in\ \mathbb F_p[X]/(X^M-1).
$$
It must have $C'(1)=0$. Write $\operatorname{ev}$ for reduction to $O_k/pO_k=\mathbb F_p[T]/T^e$ by $X\mapsto\xi_k$.

For $k\ge2$ and $m\le R\le e-2$ we claim that the exact additional condition is
$$
 \operatorname{ev}(C)\ \in\
     \operatorname{pr}_k\big(T^{e-R}\mathbb F_p[T]/T^e\big).
 \tag{15.2}
$$
Here the projection is taken **after** forming the ideal. In the power basis in $X$, the projection just discards exponents divisible by $p$. Its kernel is the subspace of polynomials in $T^p$. Thus the right side of (15.2) has dimension $R-\lfloor R/p\rfloor$. Its elements have derivative zero since $e-R\ge2$ and the discarded terms have derivative zero.

On polynomials supported at unit indices the kernel of $\operatorname{ev}$ consists of repeated vectors
$$
 C(X)=(1+X^m+\cdots+X^{(p-1)m})\,B(X),\qquad
 B(X)=\sum_{\substack{1\le u<m\\p\nmid u}} b(u)X^u .
 \tag{15.3}
$$
Indeed the first factor is the cyclotomic polynomial, equal to $T^e$ in characteristic $p$. Every such vector has derivative zero. This accounts for the other $\varphi(m)$ dimensions in (15.1).

### Necessity

Recall the function $F=F_{a,h}$ of Theorem 13. We compute it at positive unit indices by (11.6). For each factor $P(X^w)$, remove a scalar and an integral power series unit as in Theorem 14, §1. This preserves $F$. What remains has the form $T^b+pB(T)$ with $b\le R$, $B(T)$ integral. For $s\ge k$ its logarithm at $\xi_s$ is
$$
 b\log \pi_s+\log(1+p B(\pi_s)/\pi_s^b).
 \tag{15.4}
$$
For $s\ge k+1$ the second logarithm has valuation at least $1-1/p$. Its trace against $\xi_s^{-u}$ vanishes modulo $p^s$ because it belongs to $\pi_1O_s$, by the trace calculation of Theorem 11, §4.

The total coefficient $b_*$ of $\log\pi_s$ in this direction is divisible by $p$ by (11.4) and the valuation argument proving (11.5) at high conductors. For $s\ge2$ its contribution modulo the preceding field is
$$
 -\frac{b_*}{p}\log(1+pB_0(\pi_s)/\pi_s^{p-1}),
 \qquad (1+T)^p-1=T^p+pTB_0(T).
$$
This also contributes zero modulo $p^s$ to the trace. At $s=k\ge2$ its unprojected order in $\pi_k$ is at least $e-(p-1)\ge e-R$.

At $s=k$ the second argument of (15.4) belongs to $1+\pi_k^{e-R}O_k$. Represent it by $H(\xi_k)$ with $H\in1+T^{e-R}\mathbb Z_p[T]$. Modulo the preceding field its logarithm can be replaced by the integral series
$$
 \mathcal L H=\frac1p\log\frac{H(X)^p}{H(X^p)}
$$
of Theorem 11. This has order at least $e-R$ in $T$. If $H=1+cT^l+\cdots$ for $l\ge2$, its coefficient at degree $l$ is $(1-p^{l-1})c$. We use this integral series even when the ordinary logarithm of the unit may be nonintegral.

Let $Y(\xi_k)$ represent the resulting projected logarithm by an integral polynomial with only unit exponents. The expression for $F$ modulo $p^{k+1}$ is
$$
 p^k[Y]_k(u)+\text{a function of }u\bmod m ,
$$
where $[Y]_k$ groups coefficients modulo $p^k$, as in Theorem 13. Indeed the other part of the primitive trace is $-m[Y]_{k-1}(u)$ and all lower terms factor through reduction modulo $m$. For a first possible failure at $N$, $F$ is divisible by $p^k$, so the second term is also divisible by $p^k$. Dividing and reducing, the repeated part is killed by $\operatorname{ev}$. Consequently $\operatorname{ev}(C)=Y(\xi_k)\bmod p$ and (15.2) follows.

In particular for $R\le e-3$ the second derivative of $C$ vanishes at 1. This follows from (15.2) and monotonicity down to every smaller $R$, since $m\le e-3$ and the discarded powers of $X^p$ also have zero second derivative. But $2X-X^2$ has first derivative zero and second derivative $-2$ at 1.

## 2. Realizing the primitive projection

Use a rational product $U(X)$ in the quotient at $z^at^{p^h}$ and $t^{p^h}$. This gives trivial linear coordinates and contributes only in the chosen direction. The polynomials can all be divided by their constant terms at $X=0$, which are units. We explain each root test before raising to the power $p^r$.

First take
$$
 U(X)=1-X^m+pX^i,\qquad 1\le i<m,\quad p\nmid i .
$$
The root tests and nonvanishing follow from Theorem 11, §4. The lower logarithms through $k-1$ vanish, since the values there are $p$ times roots of unity. At $s=k$ discard the invariant $1-\xi_k^m$. The remaining logarithm has valuation at least $1-1/(p-1)\ge1/(p-1)$. Hence its trace against $\xi_k^{-u}$ is divisible by $p^k$, so $F\in p^k\mathbb Z_p$. Its projection modulo $p$ equals the projection of
$$
 \frac{p}{1-\xi_k^m}\,\xi_k^i.
$$
Indeed the terms with index divisible by $p$ are invariant, and for every other index $j\ge2$ one has $j(1-1/(p-1))\ge1$. The prefactor is a power $\pi_k^{e-m}$ times a unit in the sense that its $\pi_k$-order is $e-m$. It belongs to the preceding field. Multiplying it by all $1,X,\ldots,X^{m-1}$ spans $T^{e-m}\mathbb F_p[T]/T^e$ on reduction. Multiples with index divisible by $p$ disappear on projection. This gives the whole right side of (15.2) for $R=m$.

For $m<b\le R$, put
$$
 U_b(X)=\frac{(T^b+2p)(T^b+p/2)}{(T^b+p)^2}. \tag{15.5}
$$
At $s=0$ the value is 1. At $s\ge1$ the three polynomials have the same finite valuation $\min(1,b/e_s)$ because $e_{k-1}<b<e_k$. The resulting ratio is a unit. If $s\ge2$, multiplying the argument by a central $p$th root preserves its exact conductor. Represent this unit by a polynomial in $\xi_s$ over $\mathbb Z_p$ with unit augmentation. The same polynomial then represents the shifted value under every embedding, by Galois equivariance. The quotient of its two evaluations lies in $1+\pi(O\otimes O_s)$, with the roots kept independent. At conductors 1 and $p$ the two values come from one unit of $\mathbb Z_p[C_p]$. Indeed $U_b(\xi_1)\equiv1\bmod\pi_1$ and $U_b(1)=1$. The image of $\mathbb Z_p[C_p]$ in $\mathbb Z_p\oplus O_1$ consists exactly of pairs with equal residue, since one can correct the first coordinate by multiples of $\Phi_p(1)=p$ without changing the second. These checks prove all the root tests, also after substituting $X=\xi^{p^h}$.

At conductor $k$ the unit $U_b(\xi_k)$ minus 1 has order $l=e-b$ with a nonzero leading coefficient. Indeed it is
$$
 \frac{p\pi_k^b/2}{(\pi_k^b+p)^2}.
$$
The integral logarithm calculation of §1 therefore gives a representative **before projection** of the form $cT^l+\cdots$ modulo $(p,T^e)$, with $c\ne0$. The product may already have a defect at earlier layers. Subtract that earlier class using Theorem 13, §3 in this same direction only. This uses polynomials $1-X^{p^j}+pH$ for $1\le j\le k-1$, of degree at most $m$. Their projected logarithms at $k$ have representatives of order at least $e-m$, since $1-\xi_k^{p^j}$ is invariant and the other term has that lower bound. Their higher traces vanish modulo $p^{k+1}$. Thus the correction leaves the leading term at $l<e-m$ unchanged before projection.

As $b$ ranges from $m+1$ to $R$ these degrees $l$ range over all integers from $e-R$ through $e-m-1$. By triangular elimination, together with the already constructed terms of order at least $e-m$ they span the desired ideal before projection. Projecting proves sufficiency in (15.2) up to its repeated kernel. No assertion that the projection itself preserves every power of $T$ is required.

## 3. Recovering the repeated kernel

Applying Theorem 11 at the previous depth and raising the corresponding products to the $p$th power gives all (15.3) with $B'(1)=0$. The needed degree is at most $m$. One more independent vector is necessary. Define
$$
 A(X)=T^{m-1}(1+2T)+2p,\qquad
 U(X)=\frac{A(X)+p(X^m-1)}{A(X)}. \tag{15.6}
$$
Both polynomials have degree $m$ and unit leading and constant coefficients. At every root of order dividing $m$ the ratio is 1. The denominator has valuation 1 there, also in the boundary case $m=p,s=1$, since $\pi_1^{p-1}/p\equiv-1\bmod\pi_1$. At higher roots the denominator has valuation $(m-1)/e_s$ and the ratio is a unit, so the conductor argument in §2 proves all the root tests.

At $\xi_k$ the difference $U-1$ has exact $\pi_k$-order $e+m-(m-1)=e+1$. Thus
$$
 Z=\log U(\xi_k)/p\ \in\ \pi_k O_k\setminus\pi_k^2 O_k.
$$
Choose an integral power-basis representative $Z(X)$. The lower terms vanish and the higher terms contribute zero modulo $p^{k+1}$. The primitive trace gives
$$
 F(u)/p^k\equiv-[Z]_{k-1}(u)\pmod p,\qquad p\nmid u .
$$
This is repeated. Its shorter vector $B$ has derivative $-Z'(1)\ne0\bmod p$, since $p\mid m$ and discarding nonunit indices has no effect on this derivative. This completes the kernel and proves (15.1) for $k\ge2$ up to degree $e-2$. At $R=e-2$ the dimension is $e-1$, the full moment space. Monotonicity gives the same answer for larger bounds.

## 4. The first direction length and the cutoff

For $k=1$ the map $\operatorname{ev}$ on the unit indices $1,\ldots,p-1$ is an isomorphism onto $O_1/pO_1$, since the one relation also involves the constant term. Suppose $1\le R\le e-2$. After the unit removal in §1, the traces at $s\ge2$ vanish modulo $p^2$. The term $b_*\log\pi_1$ vanishes modulo $p$ because $p\mid b_*$ and $\log\pi_1$ is integral by (11.5). The rest of $\log U(\xi_1)$ has order at least $e-R$ in $\pi_1$ by (15.4) and the ordinary logarithm series, since $e-R\ge2$. The trace formula at $s=1$ now gives
$$
 \operatorname{ev}(C)\in\mathbb F_p+T^{e-R}\mathbb F_p[T]/T^e .
$$
Indeed the constant part in $F(u)$ is divisible by $p$, and $\sum_{u=1}^{p-1}\xi_1^u=-1$.

For every $1\le b\le R$ use (15.5) again. The root tests hold by the same argument, since $b<e_1$. Modulo constants, its image has leading degree $e-b$ with nonzero coefficient. This spans the indicated ideal. To get a constant vector use
$$
 U(X)=\frac{T+p(1+p)}{T+p}.
$$
The root tests hold since the value at 1 and the primitive value have residue 1. At the origin $\log U(1)\equiv p\bmod p^2$. At conductor $p$, the logarithm is in $p\pi_1O_1$ and its trace against $\xi_1^{-u}$ is zero modulo $p^2$. The same vanishing holds for higher conductors. Thus $c(u)=1$ for all unit indices. This also covers $p=3$, where the constant vector already fills the moment space. Degree zero always contributes zero. This proves (15.1) and the cutoff at $k=1$.

Using the largest $k=N-1$ gives the necessity of $R_N$ for the entire range. At $N=2,p\ge5$, the same second derivative argument applies whenever $1\le R<e-2$. Sufficiency follows by multiplying the constructions independently. The sequence $R_N$ is nondecreasing, so the induction on the layers in Theorem 13 proves sufficiency for all of $\mathcal E_N$. Conversely its kernel of reduction to the preceding layer is the first-failure space with zero included, proving necessity there too.

## 5. Realization by one pure motive at 11

Take $p=11$, $B\ge2$, $g=R_B$. In Theorem 12, §§1–2 use a curve of genus $g$ and make the finite prescriptions modulo $p^{B+4}$ in place of $p^3$, including the cyclotomic character and $\rho_\Delta$. The proof works unchanged through this precision by taking all the intermediate powers of the transvections. Fix the twist $n\ge8$ and make the construction for half the desired class.

In each polynomial used above or in Theorem 11 for the lower corrections, divide by its unit constant term to obtain $P(X)$. The degree is at most $g$ and the leading coefficient is a unit. On the full disc of $p$-power roots its valuations are between 0 and 1 by the displayed formulas. Its residual reciprocal roots (the eigenvalues of the companion matrix) are all 1, with the sole possible extra value 2 in (15.6). Use the same companion block as in Theorem 12, §3, multiplying $\kappa^{-1}C_P$ by $(q')^{n-11/2}$ to offset the twist. The other half of the symplectic block then has residual scaled eigenvalues among $\bar\kappa^2,\bar\kappa^2/2$ on these dimensions, neither 1 at 11. The spare dimensions still give $\bar\kappa\ne1$. Consequently the normalized local polynomial of the actual motive, after removing an integral series unit, is
$$
 P(X)^2+p^{B+4}A(X),\qquad A\in\mathbb Z_p[[X-1]].
$$
Each place pair has the two central coordinates $z^a,1$ as before. Use fresh pairs for repetitions and exchange their order for negative multiplicities.

Through layer $B$ every cyclotomic exponent equals the prescribed one there. At each evaluation the relative error from $P^2$ is in $1+p^{B+2}O_s$ by the valuation bound. Its logarithm therefore changes no class through $B$, by (11.6). For the root tests in this range the shifted and unshifted errors give a quotient in $1+p^{B+1}(O\otimes O_s)$. To see this, each component after adjoining both roots differs from 1 modulo $p^{B+2}$. Inverting evaluation in the **central** root by Fourier summation costs at most one power of $p$ (include central root 1 as well). For $s=0$ use the same calculation after adjoining $\zeta$, then take Galois invariants in the coefficients. This proves the required test for the error itself.

Above layer $B$ the exponents in any direction may have different unit parts, all congruent to 1 modulo $p$. The arguments then have order $p^s$, $s>B-h\ge2$, at each affected place. In (15.5), (15.6) and the constant-vector construction, the valuations in each numerator and denominator still cancel, including the squares and errors, since they depend only on the exact conductor. Hence the product value is a unit in $O_s$. Replacing the primitive argument by $\zeta^a$ times that argument shifts all the factors as required since the unit parts are $1\bmod p$. The polynomial representation of this unit used in §2 proves the root test. For a single factor $1-X^{p^j}+pH$ with $j\ge1$, first divide the perturbed square by the common invariant $(1-X^{p^j})^2$, up to the constant normalization. The result is again a unit by the same valuation bound as in Theorem 12, §4.

The linear coordinates always cancel. Theorem 12 gives disjoint good places realizing the finite prescriptions and absolute convergence at the indicated twists. This proves the arithmetic assertion. The cutoff is a necessary degree bound even with arbitrary numbers of omissions. We have not identified the least rank among pure motives realizing the full image.

## 6. Verification

The [cyclic logarithm checks](checks/sharp.py) evaluate the three families and the lower-layer generators by power-basis arithmetic, including the top conductor rather than dropping its trace. They check the repeated vector and its shorter nonzero moment directly. The columns are the $F$ values at all unit indices modulo $p^{k+1}$, before subtracting lower layers. The number of nonzero Smith factors is the dimension of the subgroup killed by $p$, equivalently of the kernel of reduction modulo $p^k$. This tests the dimension without counting powers of $T$ in the projected ideal. The computations include $p=3$ through $k=3$ and $p=5,7,11$ at $k=2$, as well as the four dimensions in the example above.

The [closed statements](Statement.lean) use one direction, $a=1,h=0$, rank parameter $r=1$. The two polynomials in the quotient are arbitrary products of normalized integral polynomials of the indicated individual degree. The constructions in §§2–4 use just this form. The necessity proof also applies to the more general products (11.1). The class congruence in the statement is justified in Theorem 11, §5.
