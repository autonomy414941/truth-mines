# Two rates for the angular metric difference

Use the operators of [Radial §4](Radial.md#4-symmetric-form) on the cylinder with measure $ds\,d\mu_*$. Test on a smooth section $y$ compactly supported at large $s$, with $v=e^\Phi y$. The two estimates also hold for sections vanishing below a large fixed $s_0$ and flat at infinity. Indeed for each fixed weight its slope is eventually bounded and all coefficients and their fixed derivatives grow at most exponentially. Cut off and pass to the limit using flatness. Write $l=\Phi'$, $l'\ge0$, $|l^{(j)}|\le C l$ through order three, $l_{\min}\to\infty$. Decompose the conjugate into symmetric and skew parts
$$
  e^\Phi \mathcal P e^{-\Phi}=L+B,\qquad
  L=-R^2+\mathcal Q-l^2,\qquad B=2l R+l'.
$$
With $C=[R,\mathcal Q]$, direct commutation gives
$$
 \|e^\Phi\mathcal P y\|^2=\|Lv\|^2+\|Bv\|^2
   +4\int l'|Rv|^2+\int(4l^2l'-l''')|v|^2-2\langle l C v,v\rangle . \tag{1}
$$
All scalar functions of $s$ commute with the angular operators. In particular $[-R^2,B]=-4R l' R-l'''$. For a smooth scalar $p(s)\ge0$, add
$$
  2\langle Lv,pv\rangle =
     2\int p |Rv|^2+2\langle p\mathcal Q v,v\rangle
                  -\int(2pl^2+p'')|v|^2 \tag{2}
$$
to the lower bound in (1), paying at most $\tfrac12\|Lv\|^2+2\|pv\|^2$ by Cauchy–Schwarz. In integrated expressions $\langle\cdot,\cdot\rangle$ denotes the full real pairing.

## 1. Producing the affine symmetry

Require the field $y$ to have zero average under the periodic $S$ flow on every cut. Use $p=l$. For large $b$ take
$$
  l(s)=\delta e^b \exp(\alpha(s-b))\quad(s\le b),
                \qquad \tfrac12<\alpha<1 .
$$
Extend the logarithmic derivative smoothly from $\alpha$ to zero on $[b,b+1]$ within $[0,\alpha]$ and use zero thereafter. Here $\delta>0$ is fixed and small. The rate floor on $s\ge s_0$ tends to infinity. The $l^2 l'$ and $pl^2$ terms in (1)–(2) give $(4\alpha-2)l^3$ below $b$. Above $b$ they give at least $-2l^3$. But there
$$
       l^2\|v(s)\|_M^2\le C \delta^2 e^{2\alpha}\|H v(s)\|_M^2
$$
by [Forms (4)](Forms.md#2-periodic-case). Choose $\delta$ so that one can pay $3l^3$ there from at most half the $H$ term of [Forms (3)](Forms.md#2-periodic-case). The remaining mass costs $O(l^2+l)$ are absorbed for large $b$. Thus
$$
   \int l\big(|Rv|^2+|Hv|^2+\rho|\nabla v|^2+l^2 |v|^2\big)
                         \le C\|e^\Phi\mathcal P y\|^2. \tag{3}
$$
This left side controls the integral of
$$
 l e^{2\Phi}\big(\rho|D y|^2+|H y|^2+\rho|\nabla y|^2+l^2 |y|^2\big)
$$
up to a constant. Indeed $R=D+Y$ and $Y$ on a section is bounded in norm by a fixed multiple of the section and its $H,\nabla$ derivatives. The coefficients in the operator need not preserve the mean-zero space.

## 2. Invariant comparison

Now use $\mathcal L_S y=0$ and $H=0$ as in [Forms §3](Forms.md#3-invariant-comparison). Take
$$
    \Phi=\tau(s+4e^{-s/2}),\quad l=\tau(1-2\sqrt\rho),\quad
    l'=\tau\sqrt\rho,\quad p=M\rho l .
$$
Here $M$ is fixed by (7) there. The angular form from (1)–(2) controls $2b_1 l\rho|\nabla v|^2$ in the integral up to $C l\rho|v|^2$. For large $s_0$ we have $l\ge\tau/2$, $p\le l'$, and $|p''|+|l'''|\le C l'$. The mass $4l^2l'-2pl^2\ge2l^2l'$ then absorbs the other costs including $2p^2$ for large $\tau$. We obtain
$$
  \int \tau e^{2\Phi}\big(\rho|D y|^2+\rho|\nabla y|^2+
                            \sqrt\rho\,\tau^2 |y|^2\big)
                     \le C\|e^\Phi\mathcal P y\|^2 . \tag{4}
$$
The change from $R v$ to $e^\Phi D y$ uses $Y=Z+V$ in this case.

## 3. The cutoff and both conclusions

Use the region $r<R_0$ in [Radial (6)](Radial.md#4-symmetric-form), so $s>-\log R_0+\log\Gamma(x)$. Choose $R_0$ sufficiently small, and fixed $s_2>s_1$ above the maximum of this lower endpoint. Let $\eta(s)$ be zero up to $s_1$ and one from $s_2$ onwards. Apply (3) or (4) to $\eta y$ with $y=e^{-s/2}b$ as in Radial. The cutoff is constant on each cut, which preserves the required condition on the field. The commutator with $\eta$ costs $C e^{\Phi(s_2)}$ in norm. Bound the norm of the uncut equation by Radial (6) on the fixed-$r$ region. Its right side on $s\le s_2$ is bounded by $C(1+l(s_2))e^{\Phi(s_2)}$ since the fields are fixed. Above $s_2$, its square is absorbed by (3) or (4) using the small factor $\rho^2$ and the large rate floor. Thus the left sides are bounded by $C(1+l(s_2))^2 e^{2\Phi(s_2)}$. At any fixed $s>s_2$ the excess $\Phi(s)-\Phi(s_2)\ge l(s_2)(s-s_2)$ dominates the logarithm of this polynomial. On every compact subinterval above $s_2$ we conclude $b=0$. Also $w=f=0$ there, either from (3) and $M_2\le C N$ of Radial on the same region, or from uniqueness for the bounded-coefficient $E$ transport equations with flat data at zero. In the latter argument one may shrink to a constant-$r$ region contained in $s>s_2$.

For the first application compare the metric with its pullback by a rotation by $S$ whose powers are dense in the circle. The metric difference in the angular slots has zero circle average at every $s$ since $\Gamma$ is invariant. This proves invariance under the whole circle by continuity, first at $u=0$ and then by stationarity. It follows that $\partial_u=T-S$ is Killing on a one-sided collar. For comparison of invariant metrics the second estimate gives exactly the asserted uniqueness. Now use this comparison with the pullback by a time of $K$ dense under powers in its closure torus. Such a time exists by avoiding the countably many nontrivial character resonances. These metrics have identical jets in the chosen cut and are $S$-invariant. This proves the joint torus assertion.
