# Which exact exteriors can approximate a marked vacuum datum?

**Research note for audit, 29 December 2026.** This complements the critical-weight argument in [critical-ends.md](critical-ends.md). The main assertions below for weights below one are independent of its long-annulus construction. They use ordinary vacuum annular gluing, the rigid positive mass theorem and the spinor identity. They concern the constraints. They do not imply any generic statement about subsequent evolution.

## 1. Three answers on the same set of data

Let $\mathcal D$ be the smooth marked positive vacuum data $(g,k)$ on $\mathbb R^3$ of the companion note. Write $e$ for the Euclidean metric, $\rho=\sqrt{1+|x|^2}$ and
$$
 p_{m,\sigma}(h,p)=\sum_{j=0}^m\left(
   \sup_x \rho^{\sigma+j}|\partial^j h|
   +\sup_x \rho^{\sigma+1+j}|\partial^j p|\right).
$$
In particular $p_{m,1}(g-e,k)<\infty$ for **every** datum and all $m$. Only the topology of convergence changes with $\sigma$. Write $t_m$ for the limiting seminorm $p_{m,1}$ on exteriors as the inner radius tends to infinity. Use physical ADM units $Q=(E,P)$ with divisors $16\pi$ for energy and $8\pi$ for momentum. Write $A\preceq B$ if $B^0-A^0\ge |B^{\rm sp}-A^{\rm sp}|$ and $A\prec B$ if the inequality is strict. By [Beig–Chruściel, Theorems 4.1 and 4.2](https://arxiv.org/abs/gr-qc/9510015), $Q$ is zero or future timelike. We write $\mathcal D_+$ for the timelike locus. Set
$$
  C_b=\{c\in\mathcal D:\ c=b\text{ outside some compact set}\}.
$$
All equalities on ends are in the marked coordinates.

**Theorem A.** The closure in $\mathcal D$ in the topology of all $p_{m,\sigma}$ on differences is
$$
\begin{array}{c|l}
\sigma & \overline{C_b}\\ \hline
0<\sigma\le 1/2 & \{a: Q(a)\preceq Q(b)\} \\
1/2<\sigma<1 & \{a:Q(a)=Q(b)\}\\
\sigma=1 & \{a:t_m(a-b)=0\ \text{for every }m\}.
\end{array}                                                        \tag{1}
$$
The last row for $b\in\mathcal D_+$ invokes Theorem 1 of the companion note. All other rows and the zero case of the last row are proved here. The endpoints behave differently. Even at $\sigma=1/2$ a **fixed** positive timelike increment can be sent to infinity at vanishing cost. At $\sigma=1$ even zero-charge slicings of flat spacetime need not lie in the same closure.

**Theorem B.** If $Q(a)\prec Q(b)$, an approximation at $\sigma=1/2$ of error $<\varepsilon$ in any fixed $p_{m,1/2}$ can be made equal to $a$ on $r<R$ and to $b$ on $r>S$ with $\log(S/R)\le C_m\varepsilon^{-2}$. The inner radius may be taken arbitrarily large. Conversely, for $m\ge 2$, any such approximation with sufficiently large $R$ requires $\log(S/R)\ge c\varepsilon^{-2}$ for sufficiently small $\varepsilon$. Constants may depend on both endpoints.

**Theorem C.** In the original $\sigma=1$ topology, $\mathcal D_+$ is open dense. The map to the $t_m$ classes of **all** data is not open at a single datum of zero charge. The restriction to $\mathcal D_+$ removes precisely this exceptional set for the openness assertion in the companion note.

For comparison, [Jauregui, §6](https://arxiv.org/abs/1804.04723) treats lower semicontinuity of Riemannian mass for weighted convergence. We need an inequality in the Lorentz cone for vacuum **pairs**, including weights for which the quadratic error is not uniformly integrable. We give the spinor argument to specify the compactness required. The reverse inclusion uses [Mao–Oh–Tao, Theorem 1.7 and Remark 1.9](https://arxiv.org/abs/2308.13031) (MOT). No parity or limit of the first moments is needed.

## 2. Necessity above one half

Use the flat linearizations
$$
 L(h,p)=\big(\partial_i\partial_j h_{ij}-\Delta\operatorname{tr}h,\
      \partial_j p_{ij}-\partial_i\operatorname{tr}p\big).
$$
The fluxes of $L(g-e,k)$ through $S_R$, with the divisors above, are denoted $Q_R$. Using flat traces changes the physical momentum limit by zero here. For the first moments $H_R$ use the linear flux with scalar tests $x^j$ and rotational tests $e_j\times x$ in the conventions of MOT. They are surface expressions, including the term with no derivative of $h$ in the boost flux. On an end with $p_{2,\sigma}$ bounded and metric uniformly elliptic,
$$
   |L|\le C \big(|h||\partial^2 h|+|\partial h|^2+|k|^2+
               |h||\partial k|+|\partial h||k|\big)
        \le C'\rho^{-2-2\sigma}.                                    \tag{2}
$$
This uses both constraints. Thus $|Q_\infty-Q_R|\le C'' R^{1-2\sigma}$ for $\sigma>1/2$, uniformly along convergent sequences. The flux at fixed $R$ is continuous. For each individual datum the original weight gives
$$
   Q_R=Q+O(R^{-1}),\qquad |H_R|\le C(1+\log R).                      \tag{3}
$$
Indeed a first moment costs one extra power of $r$ in the integral over an annulus. These estimates also apply on a family of ends with common bounds, starting the flux integration on a common sphere. Equalities at infinity imply equality of $Q$. At weight one the stronger necessity in (1) follows from $t_m\le p_{m,1}$.

## 3. Lower semicontinuity in the Lorentz cone

We prove the following statement. Suppose $d_n\in\mathcal D$ converge to $d\in\mathcal D$ locally in $C^1\times C^0$, with a uniform $p_{1,\sigma}(g_n-e,k_n)$ bound for some $\sigma>0$. If $Q(d_n)\to q$ is finite then $Q(d)\preceq q$. In fact one has lower semicontinuity of each null linear functional by the same argument using a bounded subsequence of that functional alone. The **limit** has the original decay by membership in $\mathcal D$.

### The spinor energy formula

Take the frame $e_i=(g^{-1/2})^a_i\partial_a$. Let $\sigma_i$ be the three Hermitian Pauli matrices, with $\sigma_i\sigma_j+\sigma_j\sigma_i=2\delta_{ij}$. We use the same symbol $\sigma$ without indices for the weight. Write $D$ for the unitary spin connection, $\mathscr D=\sigma_i D_{e_i}$, $K=\operatorname{tr}_g k$. Set
$$
 D^\pm_i=D_{e_i}\pm\tfrac12 k(e_i,e_j)\sigma_j,
 \qquad W^\pm=\sigma_i D_i^\pm=\mathscr D\pm K/2 .
$$
In this convention $\mathscr D$ is formally skew-adjoint. All $L^2$ norms in the identity below use $d\mu_g$. For a constant $\xi\in\mathbb C^2$ and $\phi\in C^\infty_c(\mathbb R^3,\mathbb C^2)$, $\psi=\xi+\phi$, one has
$$
 \|D^\pm\psi\|_2^2-\|W^\pm\psi\|_2^2
          =4\pi\,\xi^*\big(E I\pm P_j\sigma_j\big)\xi .                \tag{4}
$$
This is the vacuum Witten identity. For a check, the integrated Schrödinger–Lichnerowicz identity for $\mathscr D$ gives bulk term $-R_g|\psi|^2/4$ in this order of subtraction, and boundary term $\operatorname{Re}(\psi^*(D_\nu-\sigma_\nu\mathscr D)\psi)$. The square of the zeroth order perturbation adds $(|k|^2-K^2)|\psi|^2/4$. The cross term is
$$
 \pm(k_{ij}-K\delta_{ij})\operatorname{Re}(\psi^*\sigma_j D_{e_i}\psi).
$$
Its integral gives precisely the momentum boundary term with factor $\pm1/2$ by metric compatibility and the momentum constraint. For clarity the connection matrix on the coordinate vector $\partial_i$ is
$$
 \Omega_i=\tfrac14\langle \nabla_{\partial_i} e_b,e_a\rangle\sigma_a\sigma_b
       =\tfrac18(\partial_b h_{ia}-\partial_a h_{ib})\sigma_a\sigma_b+O(r^{-3}).
$$
It is skew-Hermitian. For constant $\xi$, the Hermitian part of $-\sigma_\nu\sigma_i\Omega_i$ at leading order is $(\partial_i h_{ia}-\partial_a h_{ii})\nu_a I/4$ by the Clifford relations. All frame and measure corrections here have integrals $O(r^{-1})$. This proves (4) in the stated units.

We use a variational consequence which avoids any choice of a family of normalized solutions of the Witten equation:
$$
 \inf_{\phi\in C^\infty_c}\|D^+(\xi+\phi)\|_2^2
       =4\pi\,\xi^*(E I+P_j\sigma_j)\xi .                             \tag{5}
$$
Indeed $W^+\xi$ belongs to $L^2$ for each individual datum. The image of $W^+$ on compactly supported smooth spinors is dense in $L^2$. Any orthogonal vector is a distributional solution of $W^-\zeta=0$ by formal adjunction and is smooth by elliptic regularity. Apply (4) with minus sign and zero asymptote to $\chi_R\zeta$, where $\chi_R$ cuts off between $R$ and $2R$ with derivative $O(R^{-1})$. This gives
$$
 \int_{B_R}|D^-\zeta|^2\le C R^{-2}\int_{R<r<2R}|\zeta|^2 .
$$
Hence $D^-\zeta=0$. Along each radial line the matrix of this connection is $O(r^{-2})$. A nonzero parallel section would stay bounded below on an exterior sector by the radial ODE and continuity, contrary to $L^2$. This proves the density and (5).

### No loss of the constant boundary condition

Fix $\xi$ and use $\psi_n=\xi+\phi_n$ in (5) within $1/n$ of the infimum. Write $F_n=\|D^+_{d_n}\psi_n\|_2^2$, which is bounded. By the convergence and the uniform tail assumption, all metrics are uniformly comparable to $e$ after passing to a tail of the sequence, and on coordinate vectors
$$
 D^+_{d_n,\partial_i}=\partial_i+A_{ni},\qquad
                    |A_{ni}|\le C\rho^{-1-\sigma}.
$$
Let $\|\cdot\|_{\mathbb S^2}$ denote the angular $L^2$ norm in the unit-sphere measure. Radial transport **from infinity** and Cauchy–Schwarz give
$$
  \|\psi_n(r,\cdot)-\xi\|_{\mathbb S^2}
           \le C \rho(r)^{-\sigma}|\xi|+ C r^{-1/2}\sqrt{F_n}.         \tag{6}
$$
The transport matrix is bounded by the exponential of the integral of $|A_n|$, and differs from the identity by at most $C\rho^{-\sigma}$. The inhomogeneous integral uses $\int_r^\infty s^{-2}\,ds=1/r$. Thus there is no need for a uniform $L^2$ bound on the undifferentiated connection. The bound is locally square integrable even at $r=0$ with the volume factor $r^2$.

Extract a subsequence weakly in $H^1_{\rm loc}$ and strongly in $L^2_{\rm loc}$, realizing the lower limit. Denote the limit by $\psi$. The local convergence of the coefficients gives
$$
   \|D_d^+\psi\|_2^2\le\liminf F_n
$$
by weak lower semicontinuity on balls and exhaustion. The bound (6) passes for almost every $r$ and implies convergence to $\xi$ in angular norm. Since the limit connection is $O(r^{-2})$, (6) on the end gives $A\psi\in L^2$ and hence $\partial\psi\in L^2$. A second radial integration, now for ordinary derivatives, gives
$$
 \|\psi(r,\cdot)-\xi\|_{\mathbb S^2}
       \le r^{-1/2}\|\partial\psi\|_{L^2(\{|x|>r\},dx)}=o(r^{-1/2}).
$$
Consequently $\xi+\chi_R(\psi-\xi)$ tends in $D_d^+$ energy to $\psi$. The squared cutoff cost is bounded by $C R^{-2}\int_R^{2R}o(s^{-1})s^2\,ds=o(1)$. Smooth compact approximation of the difference on each fixed ball permits using (5). This proves
$$
 \xi^*(E(d)I+P(d)\cdot\sigma)\xi
         \ \le\ \liminf_n \xi^*(E(d_n)I+P(d_n)\cdot\sigma)\xi .
$$
The two eigenvalues for a difference vector $q-Q(d)$ are its time component plus and minus the norm of its spatial part. This proves the cone inequality, including the first necessity in (1).

## 4. Gluing estimates and intermediate ends

Write $d^{[L]}(y)=(g(Ly),Lk(Ly))$ and $d_\lambda=(g(x/\lambda),\lambda^{-1}k(x/\lambda))$. Thus $Q(d_\lambda)=\lambda Q(d)$. Let $A_s=\{s<|y|<2s\}$. For an inner and an outer end $u,v$ with uniform bounds as in (3) and finitely many original weighted derivative bounds, the MOT jumps on $A_1,A_{32}$ after rescaling by $L$ satisfy
$$
  (\Delta E,\Delta P)=\frac{8\pi}{L}\big(Q(v)-Q(u)\big)+O(L^{-2}),
  \quad |\Delta C|+|\Delta J|\le C(1+\log L)/L^2 .                    \tag{7}
$$
The first display uses the MOT normalizations of (1.4)–(1.8), including $1/2$ on the scalar flux and the common radial averaging. It follows by the flux scaling in their §1.2. The input sum of squared $H^s\times H^{s-1}$ norms relative to flat is $O_s(L^{-2})$ for any fixed integer $s$ if the corresponding order of decay is bounded. Choose $s\ge m+4$. If the jump is future timelike with $\Delta E/\sqrt{\Delta E^2-|\Delta P|^2}$ bounded strictly below a fixed $\Gamma$, sufficiently small, and the sum of squared norms and first moments is less than $\mu_0(s,\Gamma)\Delta E$, MOT gives a vacuum bridge from $u$ on $A_1$ to $v$ on $A_{32}$ in the rescaled variables. On $1<|y|<64$ its norm is at most $C_{s,\Gamma}\sqrt{\Delta E}$. Use their persistence of regularity in Remark 1.9 for smooth inputs. In physical variables the contribution relative to flat in $p_{m,\sigma}$ on that annulus is therefore at most
$$
                  C_{m,\Gamma} L^\sigma\sqrt{\Delta E}.               \tag{8}
$$
Here and below the estimate is for one finite order, even though the bridge is smooth. A diagonal choice suffices for convergence in all orders.

We will need intermediate **ends only** with prescribed $Q=(E,P)$ in a bounded set and uniform constants. One explicit construction uses the usual Bowen–York momentum tensor
$$
 B_{ij}=\frac{3}{2r^2}
   \left(P_i n_j+P_j n_i-(\delta_{ij}-n_i n_j)(P\cdot n)\right),
             \qquad n=x/r .
$$
It is flat trace-free and divergence-free by differentiation, with $\int_{S_r} B_{ij}n_j\,dS=8\pi P_i$. Put $g=u^4 e,\ k=u^{-2}B$ for $r>R_0$ with
$$
 u(x)=1+\frac{E}{2r}
 +\frac{1}{32\pi}\int_{|y|>R_0}
        \left(\frac1{|x-y|}-\frac1{|x|}\right)|B(y)|^2u(y)^{-7}\,dy .    \tag{9}
$$
On the closed ball $\|u-1\|_\infty\le1/2$ this is a contraction into itself for sufficiently large fixed $R_0$. The Newton term for $|y|^{-4}$ and the subtracted term are each $O(R_0^{-2})$ uniformly there, by splitting at $|x|/2$ and $2|x|$. The same bound controls Lipschitz differences. For $r>2R_0$ the difference kernel improves the bound to $O((1+\log(r/R_0))/r^2)$, since the inner part costs $C|y|/r^2$. The equation $\Delta u=-|B|^2u^{-7}/8$ and interior elliptic estimates on scaled annuli give smoothness and the corresponding derivative bounds, uniformly on the bounded parameter set. The conformal curvature identity $R_{u^4e}=-8u^{-5}\Delta u$ and trace-free divergence transformation give the vacuum equations. The subtraction in (9) keeps the specified mass coefficient and the momentum flux at infinity is unchanged. These ends therefore satisfy (3) and (7) uniformly. No interior realization theorem for the intermediate parameters is required.

## 5. Matching energy-momentum below weight one

Suppose $Q(a)=Q(b)=A\succ0$. Put
$$
             d_L=\frac{(1+\log L)^2}{L},\qquad \lambda_L=1-d_L.
$$
Use $a_{\lambda_L}$ as the inner datum and $b$ as the outer datum in (7). The input family has uniform tail estimates. The leading translation jump is $8\pi d_L A/L$, which is strictly timelike, has uniformly bounded boost ratio and dominates $O((1+\log L)/L^2)$. For all large $L$, (8) therefore costs at most $C_m(1+\log L)L^{\sigma-1}$. On $r\ge L$ the inputs relative to flat cost at most $C_m L^{\sigma-1}$, and on the inside $p_{m,1}(a_{\lambda_L}-a)\le C_m d_L$ by differentiating the dilation and using one more weighted derivative. Thus for **every** $\sigma<1$ the error tends to zero. The bridge has the assigned exterior and is a smooth complete positive vacuum datum. The small dilation changes the energy of the inner datum. Treating a zero jump itself as an admissible instance of MOT would be invalid.

This gives the middle row of (1) for timelike charge, and the equality case of the first row for the same charges. For the first row and a nonzero null increment $Q(b)-Q(a)$, rigidity implies $Q(a)\succ0$. Use $a_\lambda$ with $\lambda<1$ tending to one, so that $Q(b)-\lambda Q(a)\succ0$. Apply the strict-increment construction below separately at each $\lambda$ and diagonalize. We require no bound uniform in the boost ratio as the increment approaches the light cone.

## 6. Positive increments at the half-weight

Let $D=Q(b)-Q(a)\succ0$. For an integer $N$, choose intermediate ends $u_i$ of charge $Q(a)+iD/N$ by (9), with $u_0=a$, $u_N=b$. Let $L_i=128^{i-1}L_1$ for $1\le i\le N$, taking $L_1\ge N^3$ sufficiently large. On the $i$-th annulus glue $u_{i-1}$ to $u_i$. The jump in (7) is
$$
 \frac{8\pi D}{N L_i}+O(L_i^{-2}),
$$
with a common boost bound independent of $i,N$. The ratio of the bounds for the first moments and squared norms to $\Delta E$ is $O(N(1+\log L_i)/L_i)$, uniformly small. The gluing annuli are disjoint, with room to use the common end between successive bridges. Formula (8) costs $C_m/\sqrt{N}$ at weight $1/2$ on **each** annulus. In the gaps and outside, the cost relative to flat is at most $C_m/\sqrt{L_1}$. The same bound holds for $a$ relative to flat there and on the annuli. A sum over derivative orders of spatial suprema incurs no factor $N$. The composite equals $a$ up to $L_1$, equals $b$ beyond $64 L_N$ and is within $C'_m/\sqrt{N}$ of $a$ in $p_{m,1/2}$. For smaller weights the error is no larger. This proves the upper bound in Theorem B and completes the timelike-increment part of (1).

For the lower bound assume $c$ satisfies the matching and error requirements with $m\ge2$ and $\sigma=1/2$. On $R<r<S$ each term in (2) for $c$ is bounded by $C(r^{-4}+\varepsilon^2 r^{-3})$ by comparison with $a$. The constants are uniform as $R$ increases and $\varepsilon\le1$ decreases, once $R$ is large. Integrating the energy component between the two matching spheres gives
$$
   E(b)-E(a) \le C\big(R^{-1}+\varepsilon^2\log(S/R)\big)
$$
by (3). Absorb $C/R$ into the fixed positive difference. Choosing $N$ comparable to $\varepsilon^{-2}$ in the upper construction proves the claimed two-sided order. This is a lower bound for matching two fixed inputs, not a bound on arbitrary data whose total charge agrees.

## 7. Zero-charge fibers

If $Q(b)=0$, (1) in every row requires $Q(a)=0$. Normalize the Minkowski immersions $F_d$ of $d=a,b$ from the rigidity theorem by ambient isometries. Here $F_d$ includes the marking of the initial surface. We claim that they can be chosen with
$$
 \partial F_d-\partial\iota=O_j(r^{-1}),\qquad
              F_d-\iota=O(1+\log r),\qquad \iota(x)=(0,x),            \tag{10}
$$
where $O_j$ gains one power per derivative, in every fixed order. Indeed the frame of columns $(N,\partial_i F_d)$ satisfies the Gauss–Weingarten first-order system with coefficient matrices made from $\Gamma(g), k, g^{-1}k$, all $O_j(r^{-2})$. Ordinary radial transport gives bounded frames with radial limits and errors $O(1/r)$. Transport along the large spheres has error $O(1/r)$ too, so the limit is independent of direction. Its Gram matrix is Minkowskian. Normalize the limit, differentiate the system, then integrate once for (10). If $t_m(a-b)=0$ for all $m$, the coefficient differences are $o_j(r^{-2})$. Integrating the equation for the difference from its zero limit and differentiating gives $\partial F_a-\partial F_b=o_j(r^{-1})$.

Take a point $x_R$ on $S_R$, and translate $F_b$ so that $F_b(x_R)=F_a(x_R)$. On $R\le r\le 2R$ the immersion difference is then $O(1)$, or $o(1)$ for equal classes, by paths of length $O(R)$ there. Interpolate the two immersions by a smooth radial cutoff of scale $R$ constant in collars of the endpoints. On the annulus the first derivatives are uniformly close to those of $\iota$. The induced metric is positive, with difference from $e$ of order $O_j(1/R)$, and the second form is $O_j(1/R^2)$. The corresponding differences from $a$ are little-oh at the same orders for equal classes. Gauss–Codazzi gives exact vacuum. The data agree with $a$ inside and with $b$ outside because the translation has no effect on the data. The metric is complete. This proves the zero-charge case for $\sigma<1$ and for $\sigma=1$ with the required equal classes. The centering translation avoids a logarithmic cutoff loss even for unbounded graph heights.

Together with the cited critical-weight result this proves (1).

## 8. Where the tail projection fails to be open

Openness of $\mathcal D_+$ follows from (2). To see density at a zero datum $a$, use the normalized immersion (10) in Minkowski space. Perturb the inertial time-zero slice first. Take any nonzero smooth compactly supported flat transverse traceless tensor $B_0$, e.g. the differential construction in §4 of the companion note, and use
$$
   g_\epsilon=u^4 e,\quad k_\epsilon=\epsilon u^{-2} B_0,\qquad
   u(x)=1+\frac{\epsilon^2}{32\pi}\int_{\mathbb R^3}
                       \frac{|B_0(y)|^2 u(y)^{-7}}{|x-y|}\,dy .
$$
For small $\epsilon$ the same contraction and elliptic estimates as for (9) give smooth data tending to flat in every original seminorm. They have
$$
  Q=\left(\frac{\epsilon^2}{16\pi}
            \int_{\mathbb R^3}|B_0|^2u^{-7},0\right).
$$
Use wave coordinates with initial lapse one and shift zero for these developments. On a compact neighborhood of any fixed compact part of the original immersion there is smooth convergence to Minkowski space by finite-time Cauchy stability about the flat solution. On the end, rescaled local wave estimates on balls of radius comparable to $|Y|$ give $O_j(\epsilon^2/|Y|)$ error in units of that radius for $|t|<c|Y|$. Here $(t,Y)$ are the inertial labels used for the reduced equations. The extra square follows because the initial second form vanishes on the end. The scaled Cauchy estimates are as in §2 of the companion note. These charts can be constructed with the same reduced initial functions on overlapping cones. Choose the exterior threshold first using (10) so that the immersed points lie strictly inside that slab, then take the compact domain large enough to overlap it. Uniqueness on common domains of dependence identifies the metric coefficients. Equivalently take the union of smaller truncated cones for the reduced solution, using a fixed speed strictly larger than their coordinate propagation speeds. Only a metric germ along the immersion is needed.

Evaluate the induced data on the **same map** $F_a$ in these coordinates. The map is spacelike by compact convergence and (10), for small $\epsilon$. Its induced pairs converge to $a$ in all $p_{m,1}$ by the scaled estimates and the derivative bounds (10). Their ADM vector is exactly that of $(g_\epsilon,k_\epsilon)$. To check this, on the end the height and spatial shift from $\iota$ are $O(\log r)$ with gradients $O(1/r)$. The change of induced metric **after subtracting the flat immersion's data** is $g_\epsilon-e+O_1(\epsilon^2(1+\log r)/r^2)$. The analogous change of second form is $k_\epsilon+O(\epsilon^2(1+\log r)/r^3)$. In the first estimate compare metric errors at $F_a(x)$ and $\iota(x)$ by one spacetime derivative, then multiply by $\partial F_a=\partial\iota+O(1/r)$. In the second, compare Christoffel errors by one further derivative and use $\partial^2F_a=O(1/r^2)$ for the normal variation term. These expansions preserve the linear flux limits, and $Q(a)=0$. This proves density of $\mathcal D_+$ without adding any positivity assumption at infinity to the input space.

Now fix a zero datum $a$ and a neighborhood $U$ on which $p_{6,1}(g-e,k)$ is bounded and $g\ge c e$ uniformly, e.g. a sufficiently small $p_{6,1}$ ball. The closure of $Q(U)$ in $\mathbb R^4$ contains **no nonzero null vector**. Otherwise Arzelà–Ascoli and diagonal extraction give a locally $C^5$ limit with the same bounds through order five and positive lower metric bound. This is a complete vacuum datum of enough regularity for Beig–Chruściel (4.25)–(4.26), using scaled Hölder bounds from one extra derivative. By (3) its charge is the limiting nonzero null vector, a contradiction.

Let $\pi$ send data to their $t_m$ classes and give the image the seminorm distances. In *every* neighborhood of $\pi(a)$ one finds a sequence of classes with charges converging to a fixed nonzero null vector. Here are details that keep the original marking and any nontrivial slicing of $a$. Use the exteriors (9) with $E>0$ small and $P_i$ (now a sequence of vectors) tending to $E n$ from inside the spatial ball $|P|<E$. First glue each of those ends to a flat core using (7), taking a separately sufficiently large radius for each strict timelike jump. This realizes every end in $\mathcal D_+$. In the wave-coordinate development of each, use the original immersion $F_a$ at large radii, smoothly cut back to the initial plane $\iota$ on its inside. Specifically, on $R<r<2R$ take $\iota+\chi(r/R)(F_a-\iota)$, with $\chi$ zero near $1$ and one near $2$. Choose $R$ sufficiently far beyond that datum's gluing region. The same end estimates put the resulting immersion in a local spacelike slab and make it spacelike there. Keep the unmodified data for $r<R$. This is smooth vacuum and has charge $(E,P_i)$ by the flux comparison just used, now with errors $O_j(1/r)$ in scale-one coordinates. At every fixed order $m$ its $t_m$ distance from $a$ is at most $C_m E$ uniformly in $i$. Indeed the leading metric and second-form errors on the original plane are $2E e/r$ and the tensor $B$ of (9), respectively. All differences due to evaluating the errors on $F_a$ and frame changes gain $O_j((1+\log r)/r)$ relative to these decay orders, with constants allowed to depend on the realization. The transition has finite radius and does not affect $t_m$. Thus choose $E$ small for the finitely many defining bounds of the neighborhood, then let $P_i\to E n$.

If $\pi(U)$ contained a neighborhood of $\pi(a)$, all those charges would belong to $Q(U)$ since the charge is constant on a class. This contradicts compactness and rigidity. This proves Theorem C, including failure at arbitrarily small neighborhoods. In particular one cannot simply assert that every sufficiently small class near a Minkowski slice has a representative in a given bounded neighborhood of that slice.

## 9. A category trap in weakening the topology

The following statement uses no positive mass theorem. For every $0<\sigma<1$, the same smooth set $\mathcal D$ with the weakened topology is **meagre in itself**. This remains true within a nonempty fixed charge fiber or tail fiber. Indeed the relatively closed sets $p_{0,1}(g-e,k)\le n$ cover it, since each bound is the intersection of pointwise closed inequalities. At any datum take a vacuum Gaussian slab on an annulus of radius $R$ as in the companion note, and change the slice by the graph
$$
                       t=\delta R^{1-\sigma} f(x/R)
$$
for fixed $f\in C^\infty_c(1<|x|<2)$ with nonzero Hessian somewhere. The other parts of the datum are unchanged. In scale-one variables the height is $\delta R^{-\sigma} f$ on a background $O_j(R^{-1})$ from flat. The $p_{m,\sigma}$ difference is bounded by $C_m\delta$ for $\delta\le1$ and large $R$. The physical second form changes by
$$
   -\delta R^{-1-\sigma}(\partial^2 f)(x/R)
       +O\big(\delta R^{-2-\sigma}+\delta^3 R^{-1-3\sigma}\big)
$$
in the convention $k=-\tfrac12\partial_tg$. Thus its $p_{0,1}$ norm grows without bound for any fixed small $\delta>0$. These are actual smooth vacuum perturbations of compact support. First choose $\delta$ for an arbitrarily prescribed basic neighborhood and then let $R$ grow. This proves the assertion.

The same slicing test with $\sigma=1$ and support outside any prescribed ball shows that $C_b$ is meagre in its own critical tail fiber, even when dense there. Each condition of agreement with $b$ outside a specified integer radius is closed with empty relative interior. For this test start at a point satisfying that agreement and change its second form in a further annulus by the graph above. Dense **centers** of open finite tests can be taken from $C_b$ by (1). Taking an unqualified residual set in $C_b$ would give no control over the completed fiber. In particular the weaker weights in the first two rows of (1) cannot be substituted for the original topology in a Baire proof of the affine completeness assertion.
