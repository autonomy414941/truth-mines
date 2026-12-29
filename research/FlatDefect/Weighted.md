# Two different uses of flatness

Use a smooth Ricci-flat metric
$$
 g_0=d\rho^2+h_0(\rho)
$$
on a slab with $\rho\in[-l,R]$, $t\in\mathbb R$, $x\in\mathbb T^3$ of period $2\pi$. Each $h_0$ is a Lorentzian constant-coefficient metric in $(t,x)$. Let $T=\partial_t$ be spacelike. Consider another smooth Ricci-flat metric $g=g_0+u$ in the same Gaussian form, independent of $t$, equal to $g_0$ on $\rho\le 0$, and different in every right neighborhood of zero. In particular $u_{\rho\mu}=0$. The results are necessary conditions given such a metric.

Fix $\lambda\to+\infty$, $d=1/\lambda$, and target labels $K\in\mathbb Z^3$ with $\nu_d=dK\to\nu$. View these angular frequencies as covectors vanishing on $T$ and on $\partial_\rho$. Assume $h_0^{-1}(\nu,\nu)>0$ on $[0,R]$. Use
$$
 q_d=\sqrt{h_0^{-1}(\nu_d,\nu_d)},\quad
 \psi_d(\rho)=\tfrac12\int_0^\rho q_d(r)\,dr,\quad
 a=\tfrac12\sqrt{h_0(0)^{-1}(\nu,\nu)} .
$$
Write $W=e^{-\psi_d/d}$. The phases have bounded derivatives of every order and $\psi'_d\ge c>0$ for all small $d$, also on a fixed short interval to the left. Shrink $l$ if needed.

## 1. Linearization in the singly weighted norm

All integration uses $d\rho$ and normalized Haar measure in $x$. Take coordinate Euclidean norms componentwise, $D=(\partial_\rho,\partial_x)$, and set
$$
 \varepsilon^2=\int_0^R\!\!\int W^2(|u|^2+|dDu|^2),\qquad
 Y=\varepsilon^{-1}\chi W u. \tag{1}
$$
Use a fixed smooth cutoff $\chi(\rho)$, one near zero with compact support inside the slab, extending $Y$ by zero. Flatness and $\psi'_d\ge c$ give $\varepsilon=O(d^\infty)$, meaning $O(d^N)$ for each fixed $N$. Conversely $d\log\varepsilon\to0$ since every fixed small right interval starting at zero has positive unweighted mass. Outside every fixed such interval on the right $W/\varepsilon^j$ is exponentially small for every fixed $j$. Consequently $Y$ has bounded and bounded-below norm in $H^1_d$ with squared norm $\|Y\|_2^2+\|dDY\|_2^2$. Both terms concentrate at zero, in the sense that their integrals over $|\rho|>r$ tend to zero for every $r>0$. The norm comparisons use the product rule in both directions and bounded $\psi'_d$.

**Lemma.** For each multi-index $\alpha$ and $|\beta|\le 1$,
$$
  \| W D^\alpha u\,D^\beta u\|_2=O(d^\infty)\varepsilon . \tag{2}
$$
Tensor or component products are allowed. This estimate uses smoothness, with no relative bound on high derivatives of a flat function.

Indeed set $b=\sqrt d$. Estimate $D^\alpha u$ at $(\rho,x)$ by a stencil of values of $u$ at $(\rho-jb,x+bn)$ for **positive** integers $j$ and integral triples $n$. For any given $M$, choose a fixed tensor product grid with more than $M+|\alpha|$ points in each variable and use polynomial interpolation followed by differentiation at the origin in rescaled variables. The coefficients after the factor $b^{-|\alpha|}$ are fixed. Taylor expansion of total order $M+|\alpha|-1$ gives uniform error $O(b^M)$ in the derivative. All nodes lie in the extended slab for small $d$ and periodicity handles the angle shifts. The weighted $L^2$ norm of each shifted value is at most $e^{-cb/d}\varepsilon$, since $u$ vanishes to the left. Multiply the stencil by the bounded $D^\beta u$. Multiply its error by the weighted $D^\beta u$ of norm at most $d^{-1}\varepsilon$. As $M$ is arbitrary, this proves (2).

Let $L$ denote the linearization at $g_0$ of either the full Ricci tensor or the full two-index contravariant Einstein tensor density $\sqrt{|\det g|}\,G^{ij}$. Apply it to a covariant symmetric tensor and restrict to $t$-independent functions. With
$$
 L_{\psi}=W d^2 L W^{-1}
$$
one has
$$
 \|L_{\psi}Y\|_2=O(d^\infty). \tag{3}
$$
The nonlinear remainder has bounded smooth coefficients multiplying $u D^2u$, $Du\,Du$, $u\,Du$ and $u\,u$ near zero. These obey (2). The cutoff errors and terms away from zero are exponentially small, using (1). This step does not substitute the tangential equations for the normal constraints.

## 2. The twice weighted identity

In the following $F=g_0(0)$ is the constant metric in all five coordinates. Let $\mathcal B$ be the mixed second variation of full Ricci at $F$. Keep only the two tangential free indices and denote the result by $\mathcal B_{\rm tan}$. Both variations are in Gaussian form, so this expression has no second normal derivative. Use $\mathcal B^a_{{\rm tan},d}(Y,Y)$ for the same bilinear differential polynomial, replacing each derivative **on an input** by $dD+a\,d\rho$ in covector notation, where $d\rho$ denotes the coordinate one-form. The parameter $d$ in $dD$ is $1/\lambda$. In particular angular derivatives become $d\partial_x$. Let
$$
 e=\nu/(2a),\qquad
 \Pi_\nu H=H_\perp+(\operatorname{tr}_{h_0(0)}H_\perp)e\otimes e
$$
on tangent symmetric forms, where $\perp$ means restriction to the orthogonal complement of $e^\sharp$ extended by zero on $e^\sharp$.

We claim
$$
  \Pi_\nu\int\!\!\int e^{-\mathrm i K\cdot x}\mathcal B^a_{{\rm tan},d}(Y,Y)\ \longrightarrow\ 0. \tag{4}
$$
An angular second derivative can always be moved once by parts. This convention is essential as the scaled second derivatives of $Y$ need not be bounded.

For the proof, in Gaussian coordinates the tangential Ricci tensor is
$$
 \operatorname{Ric}(h)-\tfrac12\ddot h
 -\tfrac14\operatorname{tr}(h^{-1}\dot h)\dot h
 +\tfrac12\dot h h^{-1}\dot h .
$$
Separate its linearization and write the exact nonlinear remainder as $\mathcal N$. Writing hats for angular coefficients, the pair $X=(\widehat u_K,d\,\partial_\rho\widehat u_K)$ therefore satisfies
$$
 X'=(d^{-1}M+B+dC)X+d^{-1}(0,2d^2\widehat{\mathcal N}_K).
$$
Here $M(H,V)=(V,q_d^2\Pi_{\nu_d,\rho}H)$ by the slice Ricci symbol, using the corresponding projector for $h_0(\rho),\nu_d$. All lower linear coefficients are bounded with their derivatives. The homogeneous propagator $U_d(R,r)$ for $W^2X$ is uniformly bounded for $0\le r\le R$, and for $r\to0$, $d\to0$ tends to an injective transport on the range of
$$
 P_+(H,V)=(J,2aJ),\qquad J=\tfrac12\Pi_\nu(H+V/(2a)),
$$
composed with $P_+$. Indeed the weighted leading matrix $M-q_d I$ has semisimple zero eigenspace and a uniformly strictly stable complement. The bounded lower terms give the limiting transport on that eigenspace. See [the elementary block estimate](../ResonantTransfer/Propagation.md#1-spectral-projection), uniform here since the labels converge and the positive gap persists.

The left data vanish. Thus
$$
 \int_0^R U_d(R,r)\left(0,\frac{W^2}{\varepsilon^2}\,2d^2\widehat{\mathcal N}_K\right)\,dr
   =\frac{d W(R)^2}{\varepsilon^2}X(R)\ \longrightarrow\ 0. \tag{5}
$$
We spell out why the source on the left is bounded in $L^1(dr)$ and has the claimed leading form. Terms quadratic in first derivatives have this bound by (1), with mass tending to zero for $r$ bounded away from zero. The terms containing second derivatives have the form $A(h_0,u) u\,d^2\partial_{x_i}\partial_{x_j}u$. In the angular coefficient integrate once by parts. A scaled derivative of the exponential costs $|\nu_d|=O(1)$, a scaled derivative of $A$ contributes a bounded factor times $d\partial_xu$, and one falling on $u$ gives $d\partial_xu$. Each new integral satisfies the same bound. Extra undifferentiated factors of $u$ force $o(1)$ by concentration and continuity. Terms with fewer than two derivatives on the inputs gain at least one explicit power of $d$. This proves the bound, concentration, and the reduction of $2\mathcal N$ to the mixed second variation on two identical inputs, with the factor 2 canceling the Taylor factorial. All these estimates hold before applying the propagator, after the angular integration.

We may now replace $U_d(R,r)$ by its limit at $(d,r)=(0,0)$, freeze background coefficients, and insert the cutoff in both inputs. Moving one $W/\varepsilon$ onto each input replaces a scaled normal derivative by $d\partial_\rho+\psi'_d$, with $\psi'_d$ replaceable by $a$ by the same bounds. There are no second normal derivatives to treat in $\mathcal N$. Injectivity of transport on the growing subspace and $P_+(0,H)=(\Pi_\nu H/(4a),\Pi_\nu H/2)$ give (4).
