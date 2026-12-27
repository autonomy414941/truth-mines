# Leading-coefficient affine transforms and the 2-isogeny coverings

w-4b26, 2026-12-27. Continuation of zagier-affine-height.md. The next calculations concern local weights and the obstruction to getting a global normalization from them. They do not establish the missing BSD comparison.

## A root-free presentation

For squarefree even $n>0$, use $E_n:y^2=x^3-n^2x$ and the pencil $m=y/(x+n)$, with involution $P\mapsto(-n,0)-P$. Its discriminant is
$$ F_1(a,c)=a^4+6na^2 c^2+n^2c^4. $$
Indeed $x^2-(m^2+n)x-nm^2=0$, and $dx/(2y)=\pm dm/\sqrt{F_1(m,1)}$. This counts the two points at infinity of the quartic too. There are no real branch points. The trace at $u=1$ now has archimedean weight independent of translations of the pencil up to a determinant-one coordinate change.

More generally use the standard isogeny coverings
$$ C_d:w^2=F_d(a,c)=d(a^4+6N a^2 c^2+N^2 c^4),\quad N=n/d. $$
The map to $E'_n:Y^2=X(X^2+6n X+n^2)$ is $X=d(a/c)^2$, $Y=d(a/c)w/c^2$. Their Jacobian is $E_n$ (the 2-isogenous curve, via $X_{\rm dual}=4x+4n$). We treat odd positive $d|n$ with $d=1\bmod8$, d a square at all $p|N$ and the quartic inside the parentheses split with distinct roots modulo each $p|d$. These conditions hold for $n=3026$ and $d=1,17,89,1513$. At primes outside $2n$ the good-place calculation applies, by counting the smooth genus-one reduction with its Jacobian, independently of d. Over the reals rescale $(a,c)$ to $(d^{1/4}a,d^{-1/4}c)$ in $F_1$, determinant one.

## The primes dividing N, including 2

Use the notation of zagier-affine-height.md, in particular $b=p^{-1/2},t=1/p,x=p^{1/2-s},q=xy,r=\sqrt q=p^{-\delta}$. At $p|N$, on primitive pairs the values are local squares, with valuation $2h$, $h=0$ when $a$ is a unit, $h=1$ when $p|a$. At 2, if a is odd, the two last terms $6Na^2c^2+N^2c^4$ sum to zero modulo 8. If a is even divide by 4, exchange roles and use $N/2$ odd.

Take
$$ V_h(x)=\frac{(r,tr;r)_\infty}{(b x,b r/x;r)_\infty}
  \left(\frac{x}{b r}\right)^h. $$
The B-law follows from $V_h(1/x)/V_h(x)=x^{-2h}(1-bx)/(1-b/x)$, the quotient for the local generalized L-series. Under A,
$(V_1-V_0)/x$ and $(1-t y/x)(V_0+tV_1)/(1+t)$ are symmetric in x,y. These are all modes required (two cells). At $s=0$ the correction to $\mathcal L_{F_d,p}$ is $r^{-h}$, contributing $\gcd(a,N)^\delta$. At $u=1$, $x=r/b$ the mean times $(1-p^{-2})$ is exactly 2, i.e. the square root of the local Tamagawa number in the examples.

## The odd primes dividing d

Here $D=F_d=p G$ with G having four simple roots. The trace is now
$$ m(x)=1+\frac{t(3-t)}{1+t}x^2 . $$
Indeed $\rho_p=1$, and for $j\ge 2$, $\rho_{p^j}(pG)=p[\,p\mid G\,]\rho_{p^{j-2}}(G/p)$ with the evident odd-prime convention. Its average is $4p/(p+1)$. After subtracting the mean the $x^j$ modes are pure level $j-1$ by the conditional mean calculation on the four root discs. This lowers the level by one relative to good reduction.

Keep the previous M, H, J and $\mathcal D$ notation but put
$$ C(x)=\frac{\psi(x)}{b x\,(t q x^2,t q y^2;q^2)_\infty},\quad
 W=H(x)(C(1/x)-C(x))+M(x)C(x), $$
and take the same final multiplier $(q,t^2 q^2;q)_\infty/(t x^2,t y^2;q^2)_\infty$. The factor $1/x$ accounts for the lowered level. The mean equation becomes
$$ \frac{x J(x)[\psi(qx)-\psi(x)]-y J(y)[\psi(qy)-\psi(y)]}{x-y}
-t^2 q(x^2+y^2)\psi=t(t q^2+(t-1)q-3)\psi . $$
The basis is now $P_n=(t x^2,t y^2;q^2)_n$. Subtract the constant term $-t(1+q)(1-tq)$ from the operator and divide by t. In this basis the normalized operator has upper coefficient $q$, lower coefficient
$$ q^{-1}(1-q^{2n})(1+t q^{2n-1})(1+t q^{2n})(1-t^2 q^{2n+1}), $$
and diagonal given by continuous dual q-Hahn at base $q^2$ with parameters $A=-tq,B=-tq^2,C_*=1$. The eigenvalue is $-2$. Thus the solution is the previous series with these new parameters, $v=q$ and these $P_n$. Equivalently this follows by the same leading-coefficient and last-node argument, in $x^2+y^2$. The endpoint $C_*=1$ follows by continuity for fixed q (compact recurrence estimates and exponential series tail).

At $s=0$ the correction on local squares is 1. At $u=1$ the mean times $(1-p^{-2})$ is
$$ \sqrt q \left(\frac{(-1;q^2)_\infty}{(-q;q^2)_\infty}\right)^2 =
2q^{1/4}\,\vartheta_2(0,q)/\vartheta_3(0,q). $$
Here the connection formula uses $C_*=1$ versus $q$ and the spectral parameter $-1$. The last equality is the Jacobi triple product. After the $q^{1/4}$ factor the departure from 2 is exponentially small in $1/\delta$ for fixed p by Jacobi inversion. The bad-prime and good-prime recurrences are numerically tested in ram15.py and weyl15.py. The unramified algebraic identities and the trace for split bad primes are checked in Lean (Reflections.lean).

## Arithmetic negative control independent of any BSD input

$C_{89}$ at $n=3026$ is everywhere locally soluble. At 2 and 17 take $c=0$, at 89 lift the simple root $a/c=21$ of the inner polynomial by Hensel. Elsewhere use smooth genus-one reduction and Hasse, or Lang's theorem. It has no rational point, as follows.

Suppose $(a,c)$ is primitive integral. Put $U=a^2+34c^2$, $V=ac$, so that $W^2=89U^2+12104V^2$. The two integers
$$ L=-7U-544V+5W,\qquad L'=-7U+544V+5W $$
satisfy $89LL'=(445U-7W)^2$. Every odd prime outside $17,89$ dividing L has even valuation. In fact a common divisor there must divide V and $7U-5W$; the equation forces it to divide $2176 U^2$ with $2176=2^7\cdot17$. It would divide U and V, impossible by primitivity.

If $17\nmid a$, choose the sign of W so $W\equiv2a^2\bmod17$; then $L\equiv3a^2$. Otherwise c is a unit and $W/17\equiv4c^2\bmod17$ for one sign, giving $L/17\equiv6c^2\bmod17$. In both cases L is nonzero and its 17-unit part is nonsquare modulo 17, since 3 and 6 are nonsquares. But $-1,2,89$ are all squares modulo 17, contradicting the preceding factorization.

In particular in the entire family the limiting primitive local means alone cannot tell this torsor apart from $C_1$, where the square locus counts all of $E_{3026}(\mathbb Q)$. This does not rule out using the full functions or summing across the descent classes. No global continuation to the wall or identification of the Sha factor has been inferred from these calculations. Even d at 2 needs a different treatment.
