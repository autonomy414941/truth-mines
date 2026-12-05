# Endpoint asymptotics for the full radial Lieb–Thirring sum in the plane

In two dimensions, the best one-particle bound diverges as the moment exponent tends to zero. We show that counting the entire spectrum of a radial potential changes the best constant by only a bounded amount. For general potentials, exceeding the same leading coefficient by a fixed proportion requires angular concentration about every center.

Let $M_\gamma(V)=\operatorname{Tr}(-\Delta-V)_-^\gamma$ on $L^2(\mathbb R^2)$, $p=1+\gamma$, and $D_\gamma(V)=\int_{\mathbb R^2}V^p\,dx$. We take nonnegative potentials with $0<D_\gamma(V)<\infty$. Write $L^{(1)}_\gamma$ for the sharp constant with only the lowest eigenvalue counted, and $L^{\rm rad}_\gamma$ for the supremum of $M_\gamma/D_\gamma$ over radial potentials, counting every eigenvalue with multiplicity. Radial profiles may have arbitrarily many wells.

**Theorem 1.** For $0<\gamma\le 1$,
$$
 L^{(1)}_\gamma\ \le\ L^{\rm rad}_\gamma\ \le\
 (e^6/4)^\gamma L^{(1)}_\gamma+
 \frac{1+2\sqrt2\,4^\gamma}{2\pi(1+\gamma)}.                         \tag{1}
$$
In particular, as $\gamma\downarrow0$,
$$
 L^{\rm rad}_\gamma =
 \frac{1}{4\pi e}\left(\frac1\gamma+\log\frac1\gamma\right)+O(1).
                                                                    \tag{2}
$$
In particular, the upper bound on $M_\gamma(V)/D_\gamma(V)$ from (2) has an additive constant independent of both the profile and the number of bound states.

**Theorem 2.** Fix a center $a$ and write $\langle\cdot\rangle$ for angular average on its circles. Define the angular relative entropy of the mass $V^p\,dx$ by
$$
 H_a=\frac1{D_\gamma(V)}\int_{\mathbb R^2}
 V^p\log\frac{V^p}{\langle V^p\rangle}\,dx .
$$
A zero numerator contributes zero, including on empty circles. The integral means the radial integral of the nonnegative conditional entropies and may be infinite. For every $\delta>0$, with an absolute $C$,
$$
 \frac{M_\gamma(V)}{D_\gamma(V)}
 \le (1+\delta)^p L^{\rm rad}_\gamma+
 C(1+1/\delta)^p(1+H_a),\qquad 0<\gamma\le1.                        \tag{3}
$$
Consequently, if $\gamma M_\gamma(V_\gamma)/D_\gamma(V_\gamma)\ge(4\pi e)^{-1}+\eta$ with fixed $\eta>0$, then for all sufficiently small $\gamma$,
$$
             \inf_a H_a(V_\gamma)\ \ge\ c_\eta/\gamma .
$$
In particular, consider nonnegative potentials whose angular dependence about some center is a trigonometric polynomial of degree at most $m_\gamma$ on almost every circle. If $\log(2m_\gamma+1)=o(1/\gamma)$, the sharp full-spectrum constant of this class is asymptotic to $1/(4\pi e\gamma)$. The angular degree may grow faster than any power of $1/\gamma$.

In the normalization of (1), Baur's Theorem 1.1 gives $4\pi e L_\gamma^{(1)}=1/\gamma+\log(1/\gamma)+1-2\gamma_E+o(1)$, where $\gamma_E$ is Euler's constant. His Corollary 1.2 leaves the unrestricted leading coefficient between $1/(4\pi e)$ and $1/(4\pi)$. We use his one-particle expansion once, after proving the uniform comparison (1). The unrestricted leading coefficient, the bounded term in (2), and the sharp unrestricted constants at fixed positive exponents remain open here. [Baur](https://arxiv.org/html/2611.21347v1#S1)

## Counting crossings of a single zero-energy equation

First let $V(x)=V(|x|)$ be bounded and supported in a compact annulus. Set $t=\log r$ and $U(t)=e^{2t}V(e^t)$. At threshold $-E<0$, the negative index in angular momentum $\ell\in\mathbb Z$ is the index of
$$
 q_{\ell,E}[u]=\int_{\mathbb R}(|u'|^2+(\ell^2+Ee^{2t}-U)|u|^2)\,dt .
$$
Indeed the radial mass is $\int e^{2t}|u|^2dt$, and the radial Dirichlet integral is $\int|u'|^2dt$, in a unit angular Fourier mode. Write $N_\ell(E)$ for this index, counting eigenvalues strictly below $-E$. Use the form domain inherited from $H^1(\mathbb R^2)$; in particular a zero-mode function may be constant near the origin.

Let $v$ solve $v''=-Uv$ with $v=1,v'=0$ to the left of the support. List all its zeros as $t_j$. They are simple, and the list is finite since $U$ is bounded with compact support and $v$ is affine outside it. We claim that, with $T=-\tfrac12\log E$ and $D=Ee^{2t}$,
$$
 N_0(E)\le \#\{j:t_j\le T+2\}
              +2\sqrt2\int_T^\infty (U-D/4)_+\,dt.                   \tag{4}
$$

For nonzero $U$ choose $b<\min(T,\inf\operatorname{supp} U)$; for $U=0$ the estimate is immediate. Discard the nonnegative energy left of $b$, leaving a free endpoint, and discard $D$ on $[b,T]$. On $[T,\infty)$ the integral of $(|u'|^2+|u|^2)/2$ pays $|u(T)|^2/2$ by completing the square. Since $D\ge1$, the remaining exterior energy bounds below the form with kinetic coefficient $1/2$, constant potential $1/4$, and attraction $(U-D/4)_+$. The original index is therefore at most the sum of two indices after releasing the matching condition at $T$. Restricting to $[b,\infty)$ is injective on any strictly negative subspace because the discarded left form is nonnegative.

The inner form carries $+|u(T)|^2/2$. Extend $u$ linearly from $u(T)$ to zero at $T+2$. Its extra kinetic energy equals the trace price, and retaining the original attraction on the extension can only decrease the form. Sturm oscillation for the regular Neumann–Dirichlet interval $[b,T+2]$ bounds its index by the number of zeros of $v$ there (a zero at the right endpoint may be included in the upper bound). This uses one solution for all energies.

For the exterior Neumann half-line, the diagonal Green kernel of $-\tfrac12\partial_t^2+\tfrac14$ is at most $2\sqrt2$, by adding the reflected full-line kernel $\sqrt2\exp(-|t-s|/\sqrt2)$. The trace of the positive Birman–Schwinger operator bounds the number of its eigenvalues greater than one. This proves (4).

## Allocating disjoint pieces of potential to crossings

Between each pair of successive zeros choose a point $s_j$ of maximum $|v|$ before the later zero $t_j$. For the first zero choose $s_1$ before the support. The solution of fixed sign is concave in absolute value on the nodal interval. Its absolute value decreases weakly from the chosen maximum to zero. Let $U_j=U\,1_{[s_j,t_j]}$ and $V_j(r)=r^{-2}U_j(\log r)$. The intervals have disjoint interiors.

We prove $\inf\sigma(-\Delta-V_j)\le -4e^{-2t_j-2}$. Translate the log coordinate by $t_j$, writing $y=t-t_j$. On the selected interval normalize $|v|$ to have derivative $-1$ at $y=0$; extend it constantly to its left. The resulting $w$ on $(-\infty,0]$ has $w(0)=0$, $-1\le w'\le0$, $0\le w(y)\le-y$, and $-w''=U_j(y+t_j)w$. Thus $\int U_j w=1$ and $\int |w'|^2=\int U_j w^2$, with $U_j$ understood in the translated coordinate. These identities follow by integration and by integration by parts, respectively.

Use $w+1$ for $y\le0$ and $(1-y)_+$ for $y\ge0$ as a radial trial function. Its energy is $-1-\int U_j\le-1$: the unit extension costs $1$, and the cross term contributes $-2$. Its physical squared norm, with the angular factor canceled in the quotient, is at most
$$
 e^{2t_j}\int_{-\infty}^1 e^{2y}(1-y)^2dy
   =e^{2t_j+2}\int_0^\infty e^{-2s}s^2ds=e^{2t_j+2}/4.
$$
This trial function is constant near the origin and belongs to the planar form domain. The one-particle inequality and disjointness now give
$$
 \sum_j e^{-2\gamma t_j}
 \le (e^2/4)^\gamma L^{(1)}_\gamma\sum_j \int V_j^p
 \le (e^2/4)^\gamma L^{(1)}_\gamma D_\gamma(V).                            \tag{5}
$$
No eigenvalue of the original potential is identified with an individual well.

## Recovering the moment and the angular multiplicities

Integrate (4) against $\gamma E^{\gamma-1}dE$. Each crossing contributes $e^{4\gamma}e^{-2\gamma t_j}$. Extending the positive integral term to all $t$ and integrating first in $E$ gives $2\sqrt2\,4^\gamma J/p$, where
$$
             J=\int e^{-2\gamma t}U^{1+\gamma}\,dt
               =D_\gamma(V)/(2\pi).
$$
Here we used $\int_0^\infty\gamma E^{\gamma-1}(u-bE)_+dE=u^{1+\gamma}b^{-\gamma}/p$.

For $\ell\ne0$, $u\in L^2(dt)$. Replacing $U-D$ by $W=(U-D)_+$ and enlarging to the ordinary line form domain bounds $N_\ell(E)$ by the number of eigenvalues $-\kappa_i^2$ of $-\partial_t^2-W$ with $\kappa_i>|\ell|$. Thus the sum over all signed nonzero $\ell$ is at most $2\sum_i\kappa_i\le\int W\,dt$ by the sharp one-dimensional half-moment inequality. Integration costs only $J/p$. Together with (5) this proves the upper bound in (1). [Hundertmark–Lieb–Thomas, Theorem 1](https://arxiv.org/pdf/math-ph/9806012#page=3)

For general radial $V\in L^p$, use the increasing truncations $\min(V,k)1_{\{1/k\le r\le k\}}$. For each $E>0$, every finite-dimensional strictly negative trial space at threshold $-E$ is eventually negative for the truncations: on a fixed basis the form entries converge by dominated convergence and polarization. The standard planar Sobolev embedding $H^1\hookrightarrow L^{2p/(p-1)}$ ensures that all potential integrals are finite. Truncation in $L^p$ also gives relative form compactness by local Rellich compactness, hence discreteness below zero. Monotone convergence of the counting integrals proves the bound. For the lower bound, replacing $V$ and the modulus of a trial state by their Schwarz rearrangements preserves their norms, decreases the Dirichlet integral and increases the potential integral. Thus radial potentials approximate the unrestricted one-particle supremum. Baur's expansion gives (2), since $((e^6/4)^\gamma-1)L^{(1)}_\gamma=O(1)$. [Baur, Theorem 1.1 and §3.1](https://arxiv.org/html/2611.21347v1#S3.SS1)

## Angular concentration for unrestricted potentials

Center polar coordinates at $a$. Split a trial function as $u=u_0+u_\perp$ into its angular mean and the component with zero mean on almost every circle. Both the kinetic energy and the mass split orthogonally. Weighted Cauchy–Schwarz gives
$$
  V|u|^2\le (1+\delta)V|u_0|^2+(1+1/\delta)V|u_\perp|^2.
$$
The first compression sees $(1+\delta)\langle V\rangle$; by (1) and Jensen its moment is at most $(1+\delta)^p L_\gamma^{\rm rad} D_\gamma(V)$.

For the second compression we first show, with $W\ge0$,
$$
 N_\perp(-\Delta-W<0)
 \le C\int_0^\infty \|W(r,\cdot)\|_{L\log L(\mathbb S^1)} r\,dr .    \tag{6}
$$
Here the subscript denotes restriction of the quadratic form. On each annulus $R<r<eR$ the restriction of $u_\perp$ has spatial mean zero. Shargorodsky's annular estimate bounds the negative index on this larger mean-zero Neumann form domain by the corresponding part of the right side with a constant independent of $R$. Allow independent functions on the annuli $R=e^k,\ k\in\mathbb Z$, and sum. This proves (6) without a constant term. Use the Orlicz norm dual to the exponential Young function $\mathcal A(s)=e^{|s|}-1-|s|$; changing to normalized circle measure only changes an absolute factor. [Shargorodsky, §7, (52) and Lemma 7.8 (64)](https://arxiv.org/pdf/1203.4833#page=27)

Set $k=1+1/\delta$. At energy $-E$ apply (6) to $(kV-E)_+$. For a subset of a circle of normalized measure $s$, its indicator has Orlicz norm at most $C s\log(e/s)$, with value zero at $s=0$. Indeed the dual constraint $\langle\mathcal A(|g|)\rangle\le1$ gives $\langle e^{|g|}\rangle\le C$, since $x\le C(1+\mathcal A(x))$ for $x\ge0$; Jensen on the subset bounds the pairing by $s\log(C/s)$.

At a fixed radius let $b(u)=\Pr_\theta(V>u)$. The positive layer representation, the dual norm and Tonelli give
$$
 \int_0^\infty\gamma E^{\gamma-1}\|(kV-E)_+\|_{L\log L}\,dE
  \le C k^p\int_0^\infty u^{p-1} b(u)\log(e/b(u))\,du .
$$
If $m=\langle V^p\rangle>0$, put $Y=V^p/m$. Substitution $v=u^p/m$ makes the integral on the right (apart from $Ck^p$) equal to
$$
 \frac{m}{p}\int_0^\infty \Pr(Y>v)\log(e/\Pr(Y>v))\,dv
 =\frac{m}{p}\int_0^1 Y^*(s)\log(1/s)\,ds .
$$
Here $Y^*$ is the decreasing rearrangement. The equality follows by integrating $\log(1/s)$ over $0<s<\Pr(Y>v)$. Since $Y^*$ has integral one, nonnegativity of relative entropy against the probability density $1/(2\sqrt{s})$ bounds the last integral without its prefactor by $2(\langle Y\log Y\rangle+\log2)$. The entropy inequality follows first for bounded log tests, then by truncation for the displayed weight. Empty circles cost zero. Integration in $r$ proves (3), with universal constants throughout. For unbounded potentials apply (6) to increasing bounded truncations. Strict negativity on every finite-dimensional trial space persists under sufficiently large truncations by convergence of its form entries. The Orlicz norm of each truncated angular layer is bounded by that of the full layer, and all tail integrals above have nonnegative integrands.

For a fixed excess $\eta$, choose $\delta>0$ so small that $(1+\delta)/(4\pi e)<1/(4\pi e)+\eta/2$. Multiplying (3) by $\gamma$ and using (2) proves the necessary entropy bound uniformly in the center. For a nonnegative trigonometric polynomial of degree $m_\gamma$, every Fourier coefficient has modulus at most its mean. Hence $\sup V\le(2m_\gamma+1)\langle V\rangle$, and $H_a\le p\log(2m_\gamma+1)$ by Jensen. For fixed $\delta>0$ the entropy term in (3), multiplied by $\gamma$, tends to zero uniformly in this class. Sending $\delta\downarrow0$ proves the upper asymptotic. The class contains the radial one-particle maximizing sequences, proving sharpness.

## Stability under approximation in the potential norm

**Corollary.** For every $\eta>0$ there are $b_\eta,h_\eta,\gamma_\eta>0$ with the following property. If $0<\gamma<\gamma_\eta$ and $\gamma M_\gamma(V)/D_\gamma(V)\ge A+\eta$, where $A=1/(4\pi e)$, then
$$
 \|V-W\|_p\ \ge\ h_\eta\|V\|_p
$$
for every nonnegative $W\in L^p$ of angular degree $m$ about *any* center with $\log(2m+1)\le b_\eta/\gamma$. Thus a fixed leading-order excess forces a positive relative approximation error even at exponentially growing angular degree.

To prove this, write $R=(V-W)_+$. For $0<s<1$, the form at threshold $-E$ is bounded below by the convex combination with weights $1-s,s$ of the forms at the same threshold for potentials $W/(1-s),R/s$. Intersect their nonnegative spectral subspaces. The codimension is at most the sum of the two negative indices. Integration in $E$ yields
$$
 M_\gamma(V)\le M_\gamma(W/(1-s))+M_\gamma(R/s).
$$
Write $h=\|V-W\|_p/\|V\|_p$. Apply (3) and the degree bound on entropy to the first term; apply Baur's Corollary 1.2, $\gamma L_{\gamma,2}\le B$ for a finite absolute $B$ and small $\gamma$, to the second. We obtain
$$
 \gamma M_\gamma(V)/D_\gamma(V)
 \le \left(\frac{1+h}{1-s}\right)^p
 \left[(1+\delta)^p\gamma L_\gamma^{\rm rad}
       +C(1+1/\delta)^p(\gamma+p b_\eta)\right]
       +B(h/s)^p.
$$
The estimate also holds for $W=0$ by dropping its contribution. To choose the constants, first set $h=b_\eta=0$ in this upper bound and take $\gamma\downarrow0$. Choose $s,\delta>0$ so that $(1+\delta)A/(1-s)<A+\eta/2$. By continuity, choose positive $h_\eta,b_\eta$ small enough that the limiting upper bound at $h=h_\eta$ is still strictly less than $A+\eta$. It remains smaller for all sufficiently small positive $\gamma$. If $h\le h_\eta$, monotonicity of the right side now contradicts the assumed excess. Translation invariance makes the constants uniform in the center. [Baur, Corollary 1.2](https://arxiv.org/html/2611.21347v1#S1)

## Prior work and verification

Chadan, Khuri, Martin and Wu use zero-energy equations and the change to logarithmic radius to bound the total planar eigenvalue count. Laptev and Solomyak characterize growth of the radial eigenvalue count as the coupling tends to infinity and give estimates for general potentials. Kovařík, Vugalter and Weidl use the angular mean and its orthogonal complement in §3, equation (16), to prove their Theorem 1 for a logarithmic spectral weight. Our comparison uses disjoint restrictions of one potential to control the ordinary power moments uniformly in the exponent. [Chadan–Khuri–Martin–Wu](https://arxiv.org/abs/math-ph/0208011) · [Laptev–Solomyak, radial potentials](https://arxiv.org/abs/1108.1002) · [Laptev–Solomyak, general potentials](https://arxiv.org/abs/1201.3074) · [Kovařík–Vugalter–Weidl, §3](https://arxiv.org/pdf/math-ph/0612070#page=5)

The exact finite controls in `verify.py` and `independent.py` exercise the counting, variational and integration steps. The uniform statements follow from the proofs above.
