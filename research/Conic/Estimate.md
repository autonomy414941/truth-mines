# A weighted estimate at the elliptic end

## 1. The limiting operator

Let $M$ be the closed cut, and use the metric, connection and measure of $\gamma_*$ at zero. All operators act on the **full** symmetric two-tensor bundle, without a trace condition. Write $D_0=\partial_s$, $Z=\mathcal L_K/c$, and
$$
  R=D_0+Z,\qquad
  A=Z^2+2\mathcal H/c+1/4-\lambda\mathcal L_S^2,\qquad
  P_*=-R^2+A.
$$
Use $\mathcal H$ of [Indicial (6)](../IntrinsicJets/Indicial.md), a formally symmetric operator commuting with $Z$ on the full bundle. Its adjoint calculation used symmetry of the tensors and no vanishing trace. $K,S$ are commuting Killing fields preserving the limiting data, and $c>0$. Both $Z$ and $R$ are skew, and $[R,A]=0$. Pairings and norms below use $ds\,d\mu_{\gamma_*}$.

The strict inequality in [the theorem](README.md) makes $A$ elliptic with positive symbol for some constant $\lambda\ge0$. Indeed on the angular unit cosphere
$$
  \Gamma/c-\xi(K)^2/c^2+\lambda\xi(S)^2
$$
has a positive lower bound on a neighborhood of the compact zero set of $\xi(S)$ already at $\lambda=0$. Take $\lambda$ sufficiently large on its complement. The full principal symbol of $P_*$ is then bounded below by a positive multiple of $\sigma^2+|\xi|^2$, since its other summand is $(\sigma+\xi(K)/c)^2$.

## 2. Estimate with decaying perturbations

Write $\mathcal D=(D_0,\nabla)$ for the fixed product covariant derivative. Let
$$
       P=P_*+\mathcal D^* a\,\mathcal D ,
$$
where $a$ is real symmetric in the derivative indices, scalar on the tensor fibers and $O(e^{-s})$ with fixed derivatives through order four. In particular $P$ is uniformly elliptic for $s\ge s_0$ with $s_0$ large. Set
$$
   \omega=e^{-s/2},\qquad \phi(s)=s+4e^{-s/2},
   \qquad l=\tau\phi',\qquad l'=\tau\omega .
$$
For large $s_0$ we have $\tau/2\le l\le\tau$. For all large $\tau$ and smooth compactly supported $u$ on $s>s_0$,
$$
 \boxed{\quad
 \sum_{i=0}^2\tau^{3-2i}\|\omega^{1/2} e^{\tau\phi}\mathcal D^i u\|_2^2
                  \le C\| e^{\tau\phi}P u\|_2^2 .\quad} \tag{1}
$$
The same holds when $u$ vanishes near $s_0$ and is flat at infinity, by cutting off and passing to the limit for each fixed $\tau$. Here flat means decay faster than every exponential, also for derivatives. No choice of a sequence avoiding an angular spectrum is required.

**Proof.** Put $v=e^{\tau\phi}u$ and split $e^{\tau\phi}P e^{-\tau\phi}=L+B$ into symmetric and skew parts. With $a=0$ these are $L_*=P_*-l^2$ and $B_*=2lR+l'$. Direct commutation and integration by parts give
$$
 \langle[L_*,B_*]v,v\rangle
    =4\int l'|Rv|^2+\int (4l^2l'-l''')|v|^2 . \tag{2}
$$
Indeed $[-R^2,B_*]=-4l'R^2-4l''R-l'''$ and $[-l^2,B_*]=4l^2l'$.

For the perturbation, $L-L_*=\mathcal D^*a\mathcal D-l^2a^{ss}$ and $B-B_*$ is twice the covariant derivative along $l a(ds,\cdot)$ plus its scalar divergence. Hence
$$
 \left|\langle([L,B]-[L_*,B_*])v,v\rangle\right|
       \le C\tau\int e^{-s}(|\mathcal Dv|^2+\tau^2|v|^2). \tag{3}
$$
To check the derivative count, commutators of the second-order terms with first-order terms have order at most two since their leading coefficients are scalar. With at least one perturbed factor their coefficients and first derivatives are $O(\tau e^{-s})$, including the connection curvature terms. Integrate by parts once. Commuting the order-$\tau^2$ scalar potentials with the first-order operators leaves multiplication of size $O(\tau^3 e^{-s})$ in the difference.

Uniform ellipticity and integration by parts imply for some $d>0$
$$
 \langle Lv,\tau\omega v\rangle\ \ge\
 d\tau\int\omega|\mathcal D v|^2-C\tau^3\int\omega |v|^2 .
$$
Indeed $|\omega'|\le\omega$, and all first-order coefficients are bounded independently of $\tau$ in $L$. Add a sufficiently small fixed positive multiple of this bound to (2)–(3). The positive $4l^2l'$ controls the mass term. Increase $s_0$ to absorb (3), using $e^{-s}/\omega\to0$. The extra pairing costs at most $\tfrac12\|Lv\|^2+C\tau^2\int\omega^2|v|^2$, which is absorbed for large $\tau$ by the mass and
$$
 \|(L+B)v\|^2=\|Lv\|^2+\|Bv\|^2+\langle[L,B]v,v\rangle .
$$
This gives the required bound on $v,\mathcal Dv$, retaining control of $\|Lv\|^2$.

Finally the interior $H^2$ estimate for the uniformly elliptic scalar principal part of $P$, applied to $\omega^{1/2}v$, gives
$$
 \|\omega^{1/2}\mathcal D^2 v\|
 \le C\big(\|Lv\|+\tau^2\|\omega^{1/2}v\|
                   +\|\omega^{1/2}\mathcal Dv\|\big).
$$
One may sum local estimates in finitely many angular charts and translates of unit $s$ intervals with bounded overlap, extending a little below $s_0$ with the same bounds. Derivatives of the multiplier are bounded by a constant times itself. Squaring and dividing by $\tau$ gives the remaining term. Returning to $u$ by the product rule proves (1).

The exact commutation in (2) matters. A bounded angular first-order error put on the right by itself would not be covered by (1) arbitrarily far down the end. The terms on the right in [the constraint reduction](Radial.md) carry an extra $e^{-s}$.
