# A variance estimate at a degenerate horizon without a twist bound

Retain the smooth compact horizon hypotheses of [Degenerate collar](../DegenerateCollar/README.md) **except** its inequality (1). In particular the affine horizon one-form is not a gradient. Use the notation and operator of [the cylindrical estimate §§1–3](../DegenerateCollar/Estimate.md) and the rescaled parallel-frame curvature variation $W$ of [the curvature calculation](../DegenerateCollar/Curvature.md). On either chosen side of the cut set $s=-\log|\rho|$, $D=\partial_s$, $H=\rho^{-1}\mathcal L_S/c$, $Z=\mathcal L_K/c$, $Y=H+Z$. Use $L^2(M)$ norms on a single section with its fixed positive bundle metric. Recall that $K$ is the intrinsic Killing field, $S$ the tangential stationary projection and $c$ a positive constant.

**Theorem.** Suppose for all sufficiently large $s$ and all $j\ge1$ one has
$$
 \|W(s)\|_M\le C\exp(-\exp(c_0 e^{\delta s})),\qquad
 \|Z^j W(s)\|_M\le C^{j+1} j!\log(e+j)^{\beta j}, \tag{1}
$$
for some $c_0,\delta>0$ and $0\le\beta<3/2$. Then the affine generator is Killing on a smaller collar of that side. The conclusion still holds at $\beta=3/2$ if in the second bound $C^{j+1}$ can be replaced by $C_\epsilon\epsilon^j$ for every $\epsilon>0$, uniformly on the same collar.

Only one cut direction occurs in the high-order bound. No size or arithmetic assumption on the rotation, beyond the smooth horizon hypotheses, is used in the estimate. In particular the negative part of the angular commutator may be large.

## 1. A linear weight and the angular loss

Take a radial cutoff $\chi$ supported in $s>s_0$, equal to one for $s\ge s_0+1$, for $s_0$ sufficiently large. If $W$ vanishes in a neighborhood of infinity, the accompanying $Q$ of the curvature calculation vanishes there as well. Indeed $|D Q|\le C |Q|$ there and $Q$ decays faster than any exponential in $s$, so use Gronwall backwards from arbitrarily large $s$. The frame identity in that calculation then proves the theorem. Suppose therefore $W$ is nonzero arbitrarily far out.

Let the norms without a subscript use $ds$ and the fixed section density. Put
$$
 F(\tau)=\log\|\chi e^{\tau s} W\|,\quad
 w=e^{\tau s-F}\chi W,\quad q=e^{\tau s-F}\chi Q,\quad
 J=\|Zw\|^2 .
$$
For $Q$ sum the chartwise squares with a fixed partition as in the curvature calculation. Here $F/\tau\to\infty$ by using fixed intervals of mass arbitrarily far out. All cutoff derivative errors at $s_0$ are exponentially small, even after fixed polynomial losses. At fixed $\tau$ all integrations by parts are justified by ordinary smooth flatness of $W,Q$ and their jets at $\rho=0$, including the derivatives in the rescaled list. One may first use a far cutoff as well.

Write $P$ for operator (3) of the cylindrical estimate, with scalar coefficients $d,a$ and angular drift $V$, and set
$$
 P_\tau=e^{\tau s} P e^{-\tau s}=L+B,\qquad
 L=P+d\tau^2,\quad B=-2\tau R_d,\quad
 R_d=dD+\tfrac12 D(d)+Y+V .
$$
Thus $L$ is symmetric and $R_d$ is skew. With
$$
 E_1=\|Dw\|^2+\|Hw\|^2+\|\nabla w\|^2
$$
the transport and wave inequalities of [Curvature §§3–4](../DegenerateCollar/Curvature.md) give
$$
 \tau^2\|q\|^2+\|P_\tau w\|^2\le C(E_1+\tau^2). \tag{2}
$$
Indeed squaring $D-\tau$ controls $\tau q$. Absorb the undifferentiated $q$ there first and then use this bound for the wave equation. The normalization is $\|w\|=1$.

For clarity, the multiplier bound now needed is
$$
 \|Bw\|^2+\tfrac12\|Lw\|^2+c_1\tau E_1
 \le \|P_\tau w\|^2+C\tau(J+\tau^2). \tag{3}
$$
For the model $d=1$, $a=a_0$, $V=0$ use the commutator and multiplier in [Estimate §3, (6)–(7)](../DegenerateCollar/Estimate.md) with constant rate $\ell=\tau$ and multiplier parameter $1/4$. With $R=D+Y$,
$$
 \langle[L_0,B_0]w,w\rangle-\tau\langle L_0 w,w\rangle
 =\tau\big(\|Rw\|^2+3\|Yw\|^2-4\operatorname{Re}\langle Zw,Yw\rangle
                 +\|\nabla w\|_{a_0}^2-\tau^2\big).
$$
Bound the cross term by $2\|Yw\|^2+2J$. Use $D=R-Y$ and $H=Y-Z$ to get a lower bound $c_2\tau E_1-C\tau(J+\tau^2)$. For the varying coefficients the error in this expression is $O(e^{-s_0})\tau(E_1+\tau^2)$ by (8) of the cited calculation. That bound uses only decay of coefficient differences and flatness of their $S$ derivatives, not the strict twist bound or the choice of rate sequence. In particular $[D,H]=H$ must be retained and $\rho^{-1}\mathcal L_S$ on a coefficient difference still decays. Take $s_0$ large and use $\tau|\langle Lw,w\rangle|\le\tfrac12\|Lw\|^2+\tfrac12\tau^2$ in the symmetric-skew square identity. This proves (3). Combining (2) and (3) gives
$$
 \|R_d w\|^2\le C\left(\tau+J/\tau\right). \tag{4}
$$

## 2. Variance and interpolation along the intrinsic isometries

Use $|w|^2$ times the fixed density as probability. Let
$$
 m=F'=\mathbb E s,\qquad \sigma^2=F''/2=\mathbb E(s-m)^2,\qquad
 G=\tau F'-F+F(0),\quad G'=2\tau\sigma^2 .
$$
Since $[R_d,s]=d$ with $d\ge1/2$, pairing the commutator with $w$ and using skew-adjointness gives $1/2\le 2\sigma\|R_d w\|$. Hence
$$
 1\le C\sigma^2(\tau+J/\tau). \tag{5}
$$
The radial decay in (1) gives $F(\tau)=O(\tau\log\log\tau)$, $m=O(\log\log\tau)$ and $G=O(\tau\log\log\tau)$ for large $\tau$. To see the first bound split the integral at $s=C_3\log\log\tau$ with $C_3\delta>1$. Beyond that point $\exp(c_0 e^{\delta s})\ge4\tau s$ for all sufficiently large $\tau$, by comparison there and monotonicity of the ratio. Before that point use the unweighted norm. For the second use convexity and $F'(\tau)\le(F(2\tau)-F(\tau))/\tau$. Positivity and monotonicity of $G$ follow from $G(0)=0$ and its derivative.

Set $b(s)=\tau s-F$. We claim
$$
 J\le C(\log\tau)^{2\beta}\left(1+G^2+\tau^2\sigma^2\right). \tag{6}
$$
Take $k=\max(2,\lceil|b(s)|\rceil)$ separately at each $s$. Skew-adjointness on the compact section gives
$$
 \|Zw(s)\|_M \le \|Z^k w(s)\|_M^{1/k}\|w(s)\|_M^{1-1/k}
 \le C k\log(e+k)^\beta\left(\|w(s)\|_M+e^{-k}\right).
$$
The first inequality follows by log convexity of the norms of powers, by integration by parts and Cauchy–Schwarz. For the second use (1), $e^{b/k}\le e$ and split at $\|w(s)\|_M=e^{-k}$. At the limiting exponent under the stronger bound the coefficient $C$ can be taken arbitrarily small for $k$ sufficiently large, leaving a finite bound depending on that choice for smaller $k$.

For $s\le\tau$ we have $k\le C\tau^2$. Square and integrate, using $ds=db/\tau$ for the decaying remainder,
$$
 \mathbb E b^2=(G-F(0))^2+\tau^2\sigma^2 .
$$
For $s>\tau$ use $\|ZW(s)\|_M^2\le\|W(s)\|_M\|Z^2W(s)\|_M$ and the radial bound in (1), so even after multiplication by $e^{2b}$ the integrated tail is exponentially small. This proves (6). In the limiting case one obtains the same inequality with an arbitrarily small prefactor and an additional $O_\epsilon(1)$ term.

## 3. Contradiction

Combining (5)–(6), if $\sigma^2\le1/\tau$ absorb the contribution inside the parentheses from $\tau^2\sigma^2$ into $O(\tau)$ there since $(\log\tau)^{2\beta}=o(\tau)$. If $\sigma^2>1/\tau$ use $G'\ge2$. In either case
$$
 G'\left(1+(\log\tau)^{2\beta}(1+G)^2/\tau^2\right)\ge c_4>0 .
$$
Integrate on $[t/2,t]$ and use monotonicity, with $h=(1+G(t))/t$. Thus $h+4(\log t)^{2\beta}h^3\ge c_5>0$, so $G(t)/t\ge c_6(\log t)^{-2\beta/3}$ for large $t$. In the endpoint case one can put an arbitrarily small positive coefficient in front of the cubic with the same $c_5$, starting sufficiently far out. Consequently $(G(t)/t)\log t\to\infty$ then.

But
$$
 \left(\frac{F(\tau)-F(0)}{\tau}\right)'=\frac{G(\tau)}{\tau^2}.
$$
For $\beta<3/2$ integration forces $F(\tau)/\tau$ to grow at least as fast as a positive multiple of $(\log\tau)^{1-2\beta/3}$, contradicting the upper bound $O(\log\log\tau)$. At the endpoint the lower bound divided by $\log\log\tau$ tends to infinity, again impossible. This proves the theorem.

In particular, no mean-zero projection or torus character estimate was used. The *stationary* curvature reduction and the normalized leading metric are still essential. General characteristic uniqueness from flatness alone would contradict [the null example](Regularity.md).
