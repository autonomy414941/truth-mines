# Joint and conditional modes of the El-Bassiouny–Jones bivariate F distribution

El-Bassiouny and Jones introduced a bivariate F distribution with four freely chosen marginal degrees of freedom, after ordering the denominators. In §2.2 of the accepted manuscript they identify one coordinate of each interior mode and write “Hence, we conjecture unimodality when $n_2>2$.” In §2.6, immediately after equation (7) for $F_2\mid F_1$, they describe the generalized F law “which we believe must be monotone or unimodal”. The joint conjecture holds for a finite mode when $n_1\ge2$ and $n_2>2$. For $n_1<2<n_2$ the density is unbounded along an entire axis. The conditional assertion in (7) admits a bimodal counterexample. All section and equation numbers below refer to the accepted manuscript. [El-Bassiouny and Jones, *Statistical Methods & Applications* **18** (2009), 465–481, §§2.2, 2.4 and 2.6](https://oro.open.ac.uk/22505/1/bivariate_F.pdf) · [Journal record](https://doi.org/10.1007/s10260-008-0103-y)

**Theorem.** Let $n_1,n_2,\nu_1,\nu_2>0$ with $\nu_1\le\nu_2$. Use the density of the pair defined by equation (2) of the source, extended by continuity to the closed quadrant when $n_1,n_2\ge2$.

1. If $n_1,n_2\ge2$, there is a unique mode. It is interior exactly when $n_1,n_2>2$, and the density decreases strictly along straight segments emanating from it. When $n_1=2<n_2$, the mode is at $F_1=0$, $F_2=\nu_2(n_2-2)/(n_2(\nu_2+4))$. When either numerator degree is less than two, the density is unbounded and has no finite-valued maximizer. It diverges on approach to the corresponding axis with the other coordinate fixed and positive.
2. For $(n_1,n_2,\nu_1,\nu_2)=(40,50,40,41)$, the conditional density of $F_2$ given $F_1=100$ has exactly two strict modes separated by a strict local minimum. This also holds on an open interval of conditioning values about 100. Conditioning in the opposite direction always gives a decreasing or single-peaked density.
3. The joint density is totally positive of order two (TP2) if and only if $\nu_2-\nu_1\in\{0\}\cup[2,\infty)$. Throughout this set its mixed log derivative is strictly positive at every interior point, so every nondegenerate interior rectangle has strictly positive determinant. For $0<\nu_2-\nu_1<2$ there is a rectangle with strictly negative determinant.

El-Bassiouny and Jones prove positive quadrant dependence for all parameters in Theorem 2.3. The subsequent remark gives TP2 for equal denominator degrees and observes that the argument does not appear to extend to unequal degrees.

## Reduction to one variable

Write $a=n_1/2$, $b=n_2/2$, $c=\nu_1/2$, $e=(\nu_2-\nu_1)/2$. In the linear coordinates $x=n_1F_1/\nu_1$, $y=n_2F_2/\nu_2$, the model is

$$
 x=A/D,\qquad y=B/(D+E),
$$

where $A,B,D,E$ are independent unit-rate gamma variables with shapes $a,b,c,e$ respectively. For $e=0$, put $E=0$. Set $U=a+c$, $C=U+e$, $M=C+b$. For $e>0$, the change of variables $D=st$, $E=s(1-t)$ splits the denominator law into independent $s\sim\mathrm{Gamma}(c+e,1)$ and $t\sim\mathrm{Beta}(c,e)$. The conditional density in $x,y$ contributes the factor $x^{a-1}y^{b-1}(st)^a s^b\exp[-s(tx+y)]$. Integrating $s$ and absorbing $t^a$ into the beta density gives

$$
 f(x,y)=K x^{a-1}y^{b-1}\mathbb E(1+y+Tx)^{-M},\qquad
 K=\frac{\Gamma(M)\Gamma(U)}{\Gamma(a)\Gamma(b)\Gamma(c)\Gamma(C)},
 \qquad T\sim\mathrm{Beta}(U,e).
$$

The same expression holds with $T=1$ for $e=0$, by direct integration of $D$. Put $w=1+y$, $z=x/w$, $h(z)=\mathbb E(1+zT)^{-M}$. Then

$$
 f(x,y)/K=J_{a-1}(z)g(y),\qquad J_s(z)=z^s h(z),\qquad
 g(y)=y^{b-1}(1+y)^{-(b+c+e+1)}.
$$

This evaluates the original density relative to $dx\,dy$. A change of density to $dz\,dy$ would introduce a Jacobian and change the optimization problem. Equation (8) of the source identifies the corresponding conditional scale.

## One crossing for every exponent

For $s\le0$, $J_s$ strictly decreases on $(0,\infty)$ since $h>0$ and $h'<0$. For **each $0<s<U$**, $J'_s$ has exactly one zero, with $J_s''<0$ at that point.

Indeed, in the beta integral change variables to $v=(1+z)t/(1+zt)$ and set $q=z/(1+z)$. This gives

$$
 h(z)=(1+z)^{-U}\mathbb E(1-qT)^b .
$$

For $e=0$ this follows directly from $h=(1+z)^{-M}$. Thus $J_s$ tends to zero at both endpoints when $0<s<U$, and $J'_s>0$ near zero since $h(0)=1$ and $h'(0)$ is finite. Gauss's equation for $h={}_2F_1(M,U;C;-z)$ gives

$$
 z(1+z)J_s''+[C-2s+(M+U+1-2s)z]J_s'
 +\left[(M-s)(U-s)+\frac{s(s+1-C)}{z}\right]J_s=0.
$$

Alternatively the identity follows from the Taylor coefficients of the original integral, $h_{j+1}/h_j=-(M+j)(U+j)/((C+j)(j+1))$, and real analyticity on $z>0$. Differentiation of the beta integrals is valid locally there because $0\le T\le1$. [Gauss differential equation](https://dlmf.nist.gov/15.10.E1)

Write $B_s$ for the bracket multiplying $J_s$. Upon division by $z(1+z)$ let $P_s(z)>0$ be the exponential of the integral from $1$ to $z$ of the coefficient of $J_s'$. Then $(P_sJ'_s)'=-P_s B_s J_s/[z(1+z)]$. Since $(M-s)(U-s)>0$, $B_s$ is either always positive or first negative and then positive. Therefore $P_sJ'_s$ strictly decreases or first strictly increases and then strictly decreases. It is positive near zero and must be negative somewhere since $J_s$ is positive and tends to zero at infinity. It stays positive throughout any initial increasing part, including the turning point. Its unique zero therefore lies in $B_s>0$, where the equation gives $J_s''<0$.

## Joint and boundary modes

For $a,b\ge1$, the factor $J_{a-1}$ has a unique maximum at $z_*>0$ if $a>1$, and at $z_*=0$ if $a=1$. The maximum of $g$ is at $y_*=(b-1)/(c+e+2)$, including $y_*=0$ when $b=1$. The two coordinates $(z_*,y_*)$ determine a unique $(x_*,y_*)=((1+y_*)z_*,y_*)$. This proves all finite-mode formulas, including the boundary case in the theorem. Along any nonconstant segment from this point, $y$ is affine and $z=x/(1+y)$ is fractional linear with derivative of constant sign or identically zero. At least one coordinate moves strictly away from its maximizer. The product therefore decreases strictly up to the endpoint, including on a boundary segment from a boundary mode. In particular the positive superlevel sets are star-shaped about the mode.

If $a<1$, the original integral tends to a positive finite number as $x\downarrow0$ at fixed $y>0$, so $f$ diverges. The same argument applies to $b<1$ as $y\downarrow0$ at fixed $x>0$. There is no interior stationary point in these cases. In fact $f$ strictly decreases in $x$ whenever $a\le1$, and in $y$ whenever $b\le1$, by its untransformed integral. With $a>1$ it increases near $x=0$ at fixed $y>0$, and with $b>1$ it increases near $y=0$ at fixed $x>0$. Thus it is decreasing in both coordinates precisely when $a,b\le1$.

## A conditional with two modes

Fix $x=100$ and take the four degrees in the theorem. Then $b=25$, $U=40$, $e=1/2$ and $y=50F_2/41$. For any positive integer $b$, define

$$
 P(y)=\mathbb E\big[(w+x(1-T))^b\big]
 =\sum_{j=0}^b {b\choose j}\frac{(e)_j}{(C)_j}x^j w^{b-j},
 \qquad (v)_j=v(v+1)\cdots(v+j-1),\quad (v)_0=1.
$$

The transformed integral gives the conditional density up to a positive constant as $y^{b-1}P(y)w^{-b-e}(w+x)^{-U-b}$. Multiplying its log derivative by $yw(w+x)P(y)>0$ yields

$$
 Q(y)=\big[(b-1)w(w+x)-(b+e)y(w+x)-(U+b)yw\big]P(y)+yw(w+x)P'(y).
$$

Its signs at $16,24,36,50$ are $+,-,+,-$. Here is a rational certificate for all coefficient signs. Put $q_i=[y^i]Q$ and $d_i=[y^i](w(w+x)P)>0$. The entries below are $\lfloor1000q_i/d_i\rfloor$, with increasing $i$ within each row.

| $i$ | Integer lower endpoints |
| --- | --- |
| 0–6 | 24000, 8659, 4786, 3028, 2028, 1387, 945 |
| 7–13 | 625, 385, 203, 62, −46, −128, −186 |
| 14–20 | −224, −243, −241, −216, −164, −76, 61 |
| 21–27 | 279, 644, 1307, 2445, 3355, −106, −41500 |

They follow by expanding the displayed polynomial for $P$ with $x=100$, starting its beta moments at $1$ and multiplying the $j$th moment by $(2j+1)/(2j+81)$ for the next. Each tabulated value $k_i$ gives $k_i d_i\le1000q_i<(k_i+1)d_i$. Thus the signs of the 28 coefficients occur in runs $+^{11},-^{9},+^{6},-^{2}$. By Descartes' rule there are at most three positive roots counting multiplicity. The sign changes on three disjoint open intervals therefore give exactly three simple roots. In increasing order, their rational isolating intervals in the $y$ coordinate are

$$
 (19.744,19.745),\qquad (31.395,31.396),\qquad (39.327,39.328).
$$

The first and third give the two conditional modes. In the notation immediately following (7) of the source, this example has $\alpha=25$, $\beta=81/2$, $\beta-c_{\rm source}=1/2$ and $p=100/101$, with argument $y/101$. These values follow by factoring $w+x$ out of $w+xT=(w+x)-x(1-T)$ in the original integral. The coefficient signs and point signs persist for $x$ in a neighborhood of 100 by continuity. In the opposite direction, fixing $y$ leaves exactly the positive rescaling of $J_{a-1}$ classified above.

## The sharp TP2 boundary

For positive smooth $f$, TP2 on the open quadrant means $f(x_1,y_1)f(x_2,y_2)\ge f(x_1,y_2)f(x_2,y_1)$ whenever $x_1<x_2$, $y_1<y_2$. The logarithmic difference is the rectangle integral of $\partial_{xy}\log f$. With $L(v)=\log h(\exp v)$ and $R(z)=-zh'(z)/h(z)$,

$$
 \partial_{xy}\log f=-\frac{L''(\log z)}{xw}=\frac{R'(z)}{w^2}.
$$

For $e=0$, the mixed log derivative equals $M/(w+x)^2>0$. For $e\ge1$, insert $s=U$ into the differential equation. Its bracket becomes $U(1-e)/z\le0$, so $P_UJ_U'$ is nondecreasing and positive near zero. Thus $J'_U>0$ and $0<R(z)<U$ throughout. At any given $z>0$, fix the exponent $s=R(z)$. The identity $zJ'_s=(s-R)J_s$ makes this $z$ the simple stationary point from the one-crossing lemma. Differentiation at this point yields $zJ_s''(z)=-R'(z)J_s(z)$. The strict inequality $J_s''(z)<0$ proves $R'(z)>0$, including at $e=1$.

For $0<e<1$, $J_U=q^U\mathbb E(1-qT)^b$ has a finite positive limit as $q\uparrow1$. Its derivative in $q$ is negative near one. If $e+b>1$, dominated convergence (bounded by a constant times $1+(1-T)^{b-1}$ near $q=1$) gives the derivative limit

$$
 U\mathbb E(1-T)^b-b\mathbb E[T(1-T)^{b-1}]
 = U\mathbb E(1-T)^b\frac{e-1}{e+b-1}<0.
$$

Here the ratio of the second expectation to the first is $U/(e+b-1)$ by the beta integral. If $e+b\le1$, then $b<1$ and $\mathbb E[T(1-qT)^{b-1}]\uparrow\infty$ by monotone convergence, including the logarithmically divergent equality case. The derivative limit is then $-\infty$. Hence $v\mapsto\log J_U(e^v)=Uv+L(v)$ has a negative derivative somewhere and tends to a finite limit at $+\infty$. A differentiable concave function lies below each tangent line, so this function cannot be concave. Smoothness forces $L''>0$ somewhere, giving a neighborhood of strictly negative mixed derivative and a negative rectangle minor.

## Related work

Sarabia, Prieto and Jordá study distinct bivariate beta-generated families. Their result on TP2 for a shared-parameter model concerns a different family. [Sarabia et al. (2014)](https://doi.org/10.1186/2195-5832-1-15)

Carlson and Gustafson establish strict total positivity for a hypergeometric mean under a positive excess condition. Here the excess in the Euler integral is $C-M=-b<0$. Simon studies the convolution kernel of a beta times a gamma, involving Tricomi's confluent function. [Carlson and Gustafson](https://doi.org/10.1137/0514030) · [Simon](https://arxiv.org/abs/1207.6464)

## Checking the witness in the original integral

A direct check from the original beta integral uses $A=w+x$, $\lambda=x/A$ and

$$
 H_m=A^m\mathbb E(w+xT)^{-m}
 =\sum_{j\ge0}\frac{(m)_j(e)_j}{j!(C)_j}\lambda^j.
$$

All terms are nonnegative by the binomial expansion in $1-T$. The conditional log derivative in $y$ is $(b-1)/y-(M/A)H_{M+1}/H_M$. For the witness, the ratio of successive terms at $j\ge N$ is at most $\lambda(N+m)/(N+C)$ since $m>C$ and $e\le1$. For large enough $N$ this is below one, so a geometric tail gives rational enclosures. At $y=16,24,36,50$ the log derivatives multiplied by $10^6$ lie respectively in $(12054,12055)$, $(-3516,-3515)$, $(1504,1505)$ and $(-18794,-18793)$. The parameter-uniform statements follow from the proofs above.

The exact certificates and their reproduction commands accompany the [independent checks](audit.md).
