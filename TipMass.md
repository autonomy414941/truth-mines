# A nonnegative limiting Hawking mass and a trapping criterion at shrinking vacuum cones

**Paper theorem for audit.** Consider a smooth achronal incoming cone shrinking to zero area, with a smooth bounded side initially. No regularity of the tip is assumed. We prove a limit law for the ordinary Hawking mass and characterize **positive** limit by the occurrence of weakly trapped cuts arbitrarily late with bounded logarithmic oscillation. In fact a positive limit gives strict trapping in every sufficiently late window of a fixed width. No bound on interior geometry, no sign condition on the conjugate expansion and no smallness of the total shear integral are imposed. The angular estimates require only one derivative in $L^p$, $p>2$. A limiting density need not be represented by an $L^p$ function in the proof.

The question comes from [Christodoulou, A33–A34](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). The Hawking energy and its variation in luminosity foliations are classical. Compare [Mars–Soria, arXiv:1506.01545](https://arxiv.org/abs/1506.01545) on asymptotically flat null ends, and [Roesch, arXiv:1609.02875](https://arxiv.org/abs/1609.02875) on a different quasi-local mass and convex foliations. Here the area tends to **zero**. The proof neither assumes monotonicity of the Hawking mass nor uses an untrapped foliation. Compare also the formation mechanisms cited in IncomingTrapping.md §1 and the graph calculation of [Roesch–Scheuer, arXiv:2103.16402, after (2.5)](https://arxiv.org/abs/2103.16402). The main steps are positivity in a negative Sobolev space, cancellation of the entire term quadratic in a cut slope by writing the equation as a weighted divergence, and a two-way comparison for the cut equation with a possibly singular limiting measure.

## 1. Statement

Work in the smooth four-dimensional maximal globally hyperbolic vacuum development of smooth complete data on $\mathbb R^3$. Let $S$ be the boundary of a smooth closed three-ball on a spacelike Cauchy surface. Take the future inward normal null sheet $\mathcal N$, with strictly negative initial expansion. Assume it forms a smooth embedded achronal product $[0,\infty)\times S$ in the following parametrization. Normalize the tangent $L$ by $\theta_L=-2$, $Ls=1$, $s=0$ on $S$. Pull back all cut fields by the generators to $S$. In particular, writing $h_s$ for the cut metric and $B_L$ for the mixed null shape operator, put
$$
      q_s=e^{2s}h_s,\quad B_L=-I+D,\quad
      \alpha=\tfrac12\operatorname{tr}(D^2),\quad dA=dA_{q_s}=dA_{q_0}.
$$
Here $D$ is trace free and self-adjoint in $q_s$. Set $\mathcal A=\int_S dA$. For the other future null normal $\underline L$ with $\mathbf g(L,\underline L)=-2$, set
$$
      y=\tfrac12\theta_{\underline L},\qquad z=e^{-2s}y,\qquad
      \nabla_X L=B_L X+\omega(X)L
$$
for $X$ tangent to a constant cut. Write $K_s$ for the Gauss curvature of $q_s$. The sign of the Laplacian is $\Delta=\operatorname{div}\operatorname{grad}$.

Fix a smooth reference metric $\gamma$ on the marked sphere. Spatial norms use this **fixed** metric or a fixed smooth atlas. Assume for some $2<p<\infty$ and finite $C$ that
$$
 C^{-1}\gamma\le q_s\le C\gamma,\qquad
  \sup_{s\ge0}\|q_s\|_{W^{1,p}}\le C,\qquad
        \int_0^\infty\|D(s)\|_{W^{1,p}}^2\,ds<\infty .              \tag{1}
$$
There is no angular second-derivative bound, time derivative hypothesis or control of the values of $D$ on nonconstant graphs. We need no compact family of rescaled spacelike fillings. If $\|D\|_{W^{1,p}}$ is also time integrable, the two metric bounds in (1) follow directly from $q'=2qD$ and its inverse equation by the algebra estimate and Gronwall.

Let $W^{-1,p}$ be the dual of $W^{1,p'}$, $1/p+1/p'=1$, identifying functions with densities by $dA$. We use ordinary Hawking mass
$$
 \begin{split}
 m_H(s)&=\sqrt{\frac{|S_s|_{h_s}}{16\pi}}\left(
       1+\frac{1}{16\pi}\int_{S_s}\theta_L\theta_{\underline L}\,dA_{h_s}\right)\\
       &=c_{\mathcal A} e^{-s}\int_S (K_s-z(s))\,dA,\qquad
                 c_{\mathcal A}=\frac1{4\pi}\sqrt{\frac{\mathcal A}{16\pi}} .
 \end{split}                                                        \tag{2}
$$

**Theorem.** Under (1) there is a nonnegative finite Radon measure $\mu$ on $S$ such that
$$
 e^{-s}(K_s-z(s))\,dA\longrightarrow\mu
       \quad\text{strongly in }W^{-1,p},\qquad
                 \lim_{s\to\infty}m_H(s)=c_{\mathcal A}\mu(S).       \tag{3}
$$
The following are equivalent.

1. The limit of the Hawking mass is strictly positive.
2. For some $B<\infty$, every sufficiently late block $[a,a+B]$ contains a smooth **strictly** future trapped graph cut $s=u(x)$ with values in its interior.
3. There are smooth **weakly** future trapped graph cuts $s=u_j(x)$ with $\min u_j\to\infty$ and $\sup_j(\max u_j-\min u_j)<\infty$.

If the limit is zero, then
$$
  \|\omega(s)\|_{L^p}+\|K_s-z(s)\|_{W^{-1,p}}\longrightarrow0,\qquad
  e^s |m_H(s)|\longrightarrow0,\qquad
               \int_0^\infty e^s|m_H(s)|\,ds<\infty .              \tag{4}
$$
More quantitatively put $E(a)=(\int_a^\infty\|D\|_{W^{1,p}}^2)^{1/2}$. For sufficiently late $a$ in this zero case,
$$
                     e^a|m_H(a)|\le C_1 E(a)^2 .
$$
There is even a fixed $\eta>0$ such that any sufficiently late weakly trapped graph must have
$$
          \int_{\min u}^{\max u}\|D(s)\|_{W^{1,p}}\,ds>\eta .       \tag{5}
$$
In the zero case every sufficiently late block of a suitable fixed width also contains a **strictly untrapped** smooth cut with positive conjugate expansion and negative inward expansion. In particular when the first time power is finite too, the zero limit excludes **all** sufficiently late trapped graphs. Constants can depend on the geometry bounds, the marking, $p$ and the sheet.

For a smooth spherical terminal trace whose boundary sheet is of this kind, the positive case gives trapped cuts in the closed dependence domain by IncomingTrapping.md §2. The result does not prove that a zero-mass tip is regular. The smallness implied by (4) is at the level of the null constraints, with no interior compactness conclusion.

## 2. Inputs on the cuts

We recall the equations and one inequality from IncomingTrapping.md §§2–4 with exactly the same conventions. The area form is fixed by the trace of the first equation. Write $\operatorname{div}$ of a vector for divergence with respect to $dA$ and $\sharp_s$ for raising by $q_s$. Then
$$
 \begin{aligned}
 q'_s&=2q_sD,\qquad
      \omega'=2\omega-d\alpha-\operatorname{div}_{q_s}D,\\
 z'&=(1+\alpha)z-K_s+\operatorname{div}\omega^{\sharp_s}
                                            +|\omega|_{q_s}^2 .
 \end{aligned}                                                      \tag{6}
$$
Here $\operatorname{div}_{q_s}D$ is the covector divergence, equivalently that of $q_sD$. For a smooth cut $s=u(x)$, with $y[u]$ its conjugate half expansion, one has
$$
 e^{-2u}y[u]=z+\Delta_{q_s}u+2\,\omega^{\sharp_s}\cdot du
      -\alpha|du|_{q_s}^2-2q_s(D\,\operatorname{grad}_{q_s}u,
                               \operatorname{grad}_{q_s}u)
                       \quad\text{at }s=u(x).                      \tag{7}
$$
Every derivative on the right is taken at fixed $s$ before substitution. The notation $X\cdot df$ means the action of a vector on a covector.

For any negative-chirality test spinor $\varphi$ on this marked cut in the conventions of IncomingTrapping.md §3,
$$
 \int z|\varphi|^2\,dA
      \le\int\big|(\mathscr D_{q_s}
                    +\tfrac12 T\!\cdot\!\omega^{\sharp_s}\!\cdot)
                                                       \varphi\big|^2dA. \tag{8}
$$
In (8) the dots are Clifford multiplication. The last operator without the factor $1/2$ acts with norm $|\omega|_{q_s}$ on every unit spinor. For the precise input, achronality makes the interior cut acausal and allows a smooth spacelike bounded side with $L=T-\nu$ at the cut. The Dirac–Witten identity (4) of that paper on this filling, with the incoming strict sign $H-P=2$, gives (8) by completing the square. The strict sign is used for the boundary kernel as in [Zhang, arXiv:0905.2728, Proposition 1(c)](https://arxiv.org/abs/0905.2728). The filling can change at every time. In particular no uniform elliptic constant for a three-dimensional spinor problem is used.

For any fixed real smooth $f$ supported in one coordinate patch, take $\varphi$ with components $f$ times a fixed unit negative-chirality vector in an oriented orthonormal frame obtained by Gram–Schmidt from that chart. The two normal symbols are fixed in the product connection. Thus
$$
           |\varphi|=|f|,\qquad
       \sup_s\|\mathscr D_{q_s}\varphi\|_{L^2}\le C_f                 \tag{9}
$$
by (1), since the frame and spin connection cost at most one metric derivative. A local spin lift suffices and the test is extended by zero. These are the only probes of (8) needed below.

## 3. Eliminating an unstable mode

In the remainder scalar and vector functions in integrals over $S$ use $dA$. Denote $d_s=\|D(s)\|_{W^{1,p}}$ and $A_s=\int_0^s\alpha(t)\,dt$. In two dimensions $W^{1,p}$ is an algebra embedded in continuous functions. Multiplication by a $W^{1,p}$ function is bounded on $W^{-1,p}$ by duality, using
$$
         W^{1,p'}\subset L^{p/(p-2)},\qquad
                          L^{p/2}\subset W^{-1,p} .
$$
In particular $A_s$ converges in $W^{1,p}$ to $A_\infty$, since $\|\alpha(s)\|_{W^{1,p}}\le C d_s^2$. Exponentials of $\pm A_s$ are uniformly bounded in this algebra.

The estimate for curvature needed below is
$$
  \|K_s\|_{W^{-1,p}}\le C,\qquad
         \|K_t-K_s\|_{W^{-1,p}}\le C\int_s^t d_r\,dr\quad(t\ge s).
                                                                    \tag{10}
$$
For the first assertion the coordinate expression for $K$ is a sum of divergences of $L^p$ quantities and terms in $L^{p/2}$, by integrating a derivative of a Christoffel symbol by parts. Use the metric bounds and fixed area density. For the second, the scalar curvature variation with trace-free $q'_s=2q_sD$ and $\mathrm{Ric}(q_s)=K_s q_s$ gives exactly
$$
                   K_s'=\operatorname{div}J_s,\qquad
                      J_s=(\operatorname{div}_{q_s}D)^{\sharp_s}.
                                                                    \tag{11}
$$
One has $\|J_s\|_{L^p}\le C d_s$. The absence of a derivative of the volume form here and in (7) is essential.

By (6) the one-form
$$
        W=\omega(0)-\int_0^\infty e^{-2t}
                 (d\alpha+\operatorname{div}_{q_t}D)(t)\,dt
$$
exists in $L^p$, and
$$
 \omega(s)=e^{2s} W+w_s,\qquad
 w_s=\int_s^\infty e^{-2(t-s)}
                  (d\alpha+\operatorname{div}_{q_t}D)(t)\,dt .
$$
The integrand without the exponential has $L^p$ norm at most $C(d_t+d_t^2)$. Hence
$$
      \sup_{s\ge a}\|w_s\|_p+
       \left(\int_a^\infty\|w_s\|_p^2\,ds\right)^{1/2}
                    \le C(E(a)+E(a)^2).                            \tag{12}
$$
Use the exponential kernel in $L^1$ and $L^2$ for the square-integrable term and in $L^2$ and $L^\infty$ for the integrable term.

We claim $W=0$. Variation of constants in the last equation of (6) gives
$$
 e^{-4s}z(s) =
       \int_0^s e^{-3(s-t)} e^{A_s-A_t}|W|_{q_t}^2\,dt
                     +o_{W^{-1,p}}(1)
            =\tfrac13 |W|_{q_s}^2+o_{W^{-1,p}}(1).                 \tag{13}
$$
For the first equality all terms besides the leading square have growth at most $C(1+e^{2t})$ in $W^{-1,p}$ in the source for $z$, by (10), (12) and the product estimates. The propagator costs $C e^{s-t}$. For the second equality, $A_s-A_t$ and $q_s-q_t$ tend to zero uniformly for bounded nonnegative $s-t$ as $s\to\infty$, because $\|q'_r\|_{W^{1,p}}\le C d_r$. The tail in $s-t$ is uniformly small in $L^{p/2}$ by exponential decay. This argument does not take a limit of $q_s$.

Test (8) using (9), divide by $e^{4s}$ and use (13). The cross term with $\mathscr D_{q_s}\varphi$ tends to zero. Thus
$$
           (1/3-1/4)\int |W|_{q_s}^2 f^2\,dA\le o(1) .
$$
Uniform ellipticity and a finite collection of such $f$ give $W=0$. In particular $\omega=w_s$ satisfies (12).

## 4. The mass measure and the zero limit

Now define
$$
     P_s=-K_s+\operatorname{div}\omega^{\sharp_s}+|\omega|_{q_s}^2.
$$
This is uniformly bounded in $W^{-1,p}$. The formula
$$
     \lambda=-z(0)-\int_0^\infty e^{-t-A_t} P_t\,dt
                     =\lim_{s\to\infty}(-e^{-s-A_s}z(s))
$$
defines a distribution and the limit is strong in $W^{-1,p}$. Here and in distributional identities we often suppress $dA$. Since $e^{A_s}$ converges in $W^{1,p}$, (10) gives (3) with $\mu=e^{A_\infty}\lambda$. By (8)–(9) and (12) we have $\langle\mu,f^2\rangle\ge0$ for each local test. This implies positivity on nonnegative smooth tests. For example partition by a sum of squares of cutoffs and approximate a nonnegative function $\psi$ by $\psi+\epsilon$, taking smooth square roots before multiplying by those cutoffs. A positive distribution is a Radon measure, finite here by compactness. Thus $\lambda=e^{-A_\infty}\mu$ is a nonnegative measure too. These products with measures have their usual continuous-multiplier meaning by smooth approximation in $W^{1,p}$.

We will need more than relative convergence in (3). There is an **absolute** error estimate
$$
    \big\|K_s-z(s)-e^{s+A_s}\lambda\big\|_{W^{-1,p}}
                                  \longrightarrow 0 .              \tag{14}
$$
Indeed solving from infinity gives
$$
 z(s)=-e^{s+A_s}\lambda+
   \int_0^\infty e^{-r} e^{A_s-A_{s+r}}
       (K_{s+r}-\operatorname{div}\omega^{\sharp_{s+r}}
                                  -|\omega(s+r)|_{q_{s+r}}^2)\,dr .
$$
In the integral use (12), (10), $\int_s^{s+r}d_t\,dt\le\sqrt r E(s)$ and the algebra estimate on $A_s-A_{s+r}$. The integral is $K_s+o_{W^{-1,p}}(1)$.

If $\mu(S)=0$, positivity gives $\lambda=0$. The first convergence in (4) follows and $z$ is bounded in $W^{-1,p}$. For $J(s)=\int(K_s-z(s))\,dA$ the exact integrated identity is
$$
 J'-J=-\int_S (\alpha z+|\omega|_{q_s}^2)\,dA,\qquad
 J(s)=\int_s^\infty e^{s-t}
                  \int_S(\alpha z+|\omega|_{q_t}^2)(t)\,dA\,dt .     \tag{15}
$$
Use (6), Gauss–Bonnet and boundedness of $J$ for the second equality. The absolute value of the inner integral is at most $C(d_t^2+\|\omega(t)\|_p^2)$, by duality since $\|\alpha(t)\|_{W^{1,p'}}\le C d_t^2$. This is integrable with tail at most $C E(s)^2$ for sufficiently late $s$ by (12). Fubini in (15) proves all remaining mass estimates in (4). In particular the estimate does not require the term $\alpha z$ to have a sign.

## 5. Controlling all graph evaluations on one block

Fix a finite block $[a,c]$ with $a$ late and
$$
                   \ell=\int_a^c d_s\,ds\le1 .
$$
We use constants independent of $c-a$. Denote by $o_a(1)$ a nonnegative quantity tending to zero uniformly for such blocks. For a time-dependent field write $\|F\|_{p,*}=\|\sup_{a\le s\le c}|F(s,\cdot)|_\gamma\|_{L^p}$. This is deliberately stronger than the supremum of the spatial norms.

Set $b_s=e^{A_a-A_s}$ for this section and the remainder of the proof. Thus $\partial_s b_s=-\alpha b_s$. Spatial derivatives $db_s$ below always mean derivatives with $s$ held fixed. We have
$$
 \begin{aligned}
 \sup_{[a,c]}\|b_s-1\|_\infty+\|db_s\|_{p,*}
       +\|\omega^{\sharp_s}\|_{p,*}&=o_a(1),\\
 \sup_{[a,c]}\|q_s-q_a\|_{W^{1,p}}+\|T_s^*\|_{p,*}
       &\le C\ell,\qquad T_s^*=\int_a^s J_t\,dt .
 \end{aligned}                                                       \tag{16}
$$
For $db_s$ use $\int_a^c|d\alpha|\,ds$, bounded in $L^p$ by $C E(a)^2$. For $\omega$ use its future integral in §3 with $W=0$. The pointwise supremum of the part from $d\alpha$ is estimated in the same way. The part from $\operatorname{div}D$ is bounded pointwise by a constant times $(\int_a^\infty|\operatorname{div}_{q_t}D|^2\,dt)^{1/2}$ by Cauchy–Schwarz against the exponential. This has $L^p$ norm at most $C E(a)$ by Minkowski since $p>2$. The last two estimates follow by integration.

We claim a representation by smooth fields on this one finite block,
$$
        b_s z(s)=-e^s M+K_a+\operatorname{div} Z_s+r_s,\quad
           \|Z\|_{p,*}+\|\partial_s Z\|_{p,*}
                        +\|r\|_{p/2,*}\le C\ell+o_a(1).             \tag{17}
$$
Here $M$ is a nonnegative **smooth** density relative to $dA$, independent of $s$ on the block. It is zero when $\mu=0$. Otherwise $\|M\|_{W^{-1,p}}$ is uniformly bounded and $\int M\,dA\to\mu(S)>0$ as $a\to\infty$. No uniform pointwise bound on $M$ is needed.

To prove the claim choose $M$ approximating $e^{A_a}\lambda$ with $W^{-1,p}$ error at most $e^{-2c}$, using zero in the zero case. Such smooth nonnegative approximations exist by localization with a nonnegative partition and convolution by nonnegative kernels on the charts. Smoothing converges strongly in $W^{-1,p}$ by the local representation as a function plus a divergence of $L^p$ fields. The area weights are fixed smooth. Then (14) at time $c$ and (10), (16) give
$$
              \|b_c z(c)+e^c M-K_a\|_{W^{-1,p}}
                                             \le C\ell+o_a(1) .     \tag{18}
$$
In fact $b_c e^{A_c}=e^{A_a}$ exactly. This use of the **last** time avoids any multiplication of a small absolute error by $e^{c-a}$.

For every smooth scalar $v$ on $S$ we may write $v=\bar v+\operatorname{div}Q$ with $\bar v$ its $dA$ mean and $|\bar v|+\|Q\|_p\le C\|v\|_{W^{-1,p}}$, with $Q$ smooth. Solve the scalar Poisson equation in a fixed smooth metric with volume form $dA$. Apply this to the left side of (18) to get $\overline r+\operatorname{div}\overline Z$ and to $K_a$ to get $\bar K+\operatorname{div} Q_a$. By (11), $K_t=K_a+\operatorname{div}T_t^*$. Consequently
$$
 \begin{aligned}
 b_t(K_t-\operatorname{div}\omega^{\sharp_t}-|\omega|_{q_t}^2)
    &=K_a+\operatorname{div} F_t+G_t,\\
 F_t&=(b_t-1)Q_a+b_t(T_t^*-\omega^{\sharp_t}),\\
 G_t&=(b_t-1)\bar K
       -db_t\cdot(Q_a+T_t^*-\omega^{\sharp_t})-b_t|\omega|_{q_t}^2 .
 \end{aligned}
$$
Thus $\|F\|_{p,*}+\|G\|_{p/2,*}\le C\ell+o_a(1)$. Solve the equation for $b_s z(s)$ backwards from $c$, using (6). This gives (17) with
$$
       Z_s=e^{s-c}\overline Z+\int_s^c e^{s-t}F_t\,dt,\qquad
       r_s=e^{s-c}\overline r+\int_s^c e^{s-t}G_t\,dt .
$$
Use $\partial_s Z_s=Z_s-F_s$ for the derivative bound. Neither $\partial_s D$ nor any time supremum of $D$ was taken.

## 6. An exact divergence form

Write $Q_s=q_s^{-1}$ as a map on covectors. Because the volume form does not depend on $s$ and $\partial_s Q_s=-2D Q_s$, (7) gives
$$
 b_u e^{-2u}y[u]=b_u z(u)+\operatorname{div}(b_u Q_u du)
             + (2b_u\omega^{\sharp_u}-Q_u(db_s)|_{s=u})\cdot du .    \tag{19}
$$
A subscript $u$ means composition with $s=u(x)$ before any outside derivative. The derivative of $Q$ in the divergence gives exactly the term with $-2D$ in (7). The derivative $\partial_s b_s=-\alpha b_s$ gives the remaining quadratic term. These two cancellations keep high instantaneous shear off the right side of the estimates, even on a cut of large slope.

In (17), $(\operatorname{div}Z_s)|_{s=u}=\operatorname{div}Z_u-(\partial_s Z_s)|_{s=u}\cdot du$. Thus (19) becomes
$$
   b_u e^{-2u}y[u]
       =-e^u M+K_a+\operatorname{div} Z_u+r_u
                 +\operatorname{div}(A(u)du)+B(u)\cdot du,           \tag{20}
$$
where in the graph equation the matrix $A(u)=b_u Q_u$ and vector
$$
             B(u)=(2b_s\omega^{\sharp_s}
                         -Q_s db_s-\partial_s Z_s)|_{s=u}
$$
are functions of the **value alone** of $u$ at each point, in addition to explicit spatial dependence. The matrix $A(u)$ in (20) is distinguished by parentheses from the scalar integral $A_s$ of §3. For every continuous function $u$ with values in the block,
$$
 \|A(u)-Q_a\|_\infty+\|B(u)\|_p+
                  \|Z_u\|_p+\|r_u\|_{p/2}\le C\ell+o_a(1).           \tag{21}
$$
This is the reason for proving (16)–(17) with the time supremum **inside** the spatial integral.

## 7. The elliptic comparison and strict trapping

Use zero-mean spaces with respect to $dA$ and let $\Pi$ subtract the mean, also for distributions. The operators
$$
                \Delta_{q_a}: W^{1,p}_0\longrightarrow W^{-1,p}_0
$$
are isomorphisms with uniformly bounded inverse. The subscript $0$ denotes zero mean here. For detail, the estimate with an extra $\|v\|_p$ on the right follows by freezing the uniformly Hölder leading coefficients on small patches, applying the usual constant-coefficient divergence estimate and absorbing the small $L^\infty$ difference. One may localize $\operatorname{div}(Q_a dv)$ with a cutoff $\eta$ by expanding $\operatorname{div}(Q_a d(\eta v))$ as $\eta\operatorname{div}(Q_a dv)+2\operatorname{div}(vQ_a d\eta)-v\operatorname{div}(Q_a d\eta)$. The last product is in $L^{p/2}$ with norm controlled by $C\|v\|_p$ by (1), and $dA$ is smooth and fixed. If the extra norm could not be omitted, take a violating normalized sequence with right sides tending to zero. Pass to a uniform coefficient limit and a strong $L^p$ limit of the functions. The limiting zero-mean homogeneous solution is constant by the energy identity and hence zero, contradicting the preceding estimate. Solvability separately for each smooth metric is ordinary elliptic theory on the sphere.

In particular for continuous $u$ in the block the projected operator
$$
       \Pi L_u v=\Pi\big(\operatorname{div}(A(u)dv)+B(u)\cdot dv\big)
$$
is uniformly invertible between these spaces if $\ell$ is sufficiently small and $a$ sufficiently late, by (21), $L^{p/2}\subset W^{-1,p}$ and a Neumann series. This small threshold is independent of the length of the block.

Suppose $\mu(S)>0$. Fix $\delta>0$, and use
$$
         \sigma=\frac{4\pi+2\delta\mathcal A}{\int M\,dA}.
$$
On a block to be chosen, for a given continuous $u$ taking values in it solve for a zero-mean $v$
$$
      \Pi L_u v=\Pi\big(\sigma M-K_a-\operatorname{div} Z_u-r_u\big).
                                                                    \tag{22}
$$
The inverse estimate gives $\|v\|_{W^{1,p}}\le C_0$ and $\|v\|_\infty\le C_2$ with constants independent of $c-a$ as long as the smallness holds. Indeed $\sigma$ is uniformly bounded, as are the $W^{-1,p}$ norms of $M,K_a$. The additive constant in the unprojected equation
$$
       L_u v=\sigma M-K_a-\operatorname{div} Z_u-r_u+C_u
$$
satisfies
$$
       C_u=-2\delta+\mathcal A^{-1}\int (r_u+B(u)\cdot dv)\,dA .
$$
By choosing the smallness threshold for $\ell$ smaller if necessary, and $a$ later, this is at most $-\delta$.

Take a fixed width $B_0>2C_2+2$. Every sufficiently late block $[a,c]=[a,a+B_0]$ has the required smallness by $\ell\le\sqrt{B_0}E(a)$. The map
$$
           u\longmapsto a+B_0/2+v
$$
is a compact continuous self-map of the closed convex set of continuous functions with values in $[a,c]$. For continuity on the individual block all coefficient fields in (20) are smooth on the compact product, so uniform convergence of $u$ suffices for convergence in the operator and source norms of (22). For compactness use $p>2$. Schauder's fixed point theorem gives a solution in the interior of this height range.

The solution is smooth. It is initially $C^{0,\theta}$ for some $\theta>0$. On this individual block $A(u)$ and $Z_u$ are Hölder, all lower coefficients are bounded, and $B(u)\cdot du$ belongs to $L^p$. One can write an $L^p$ function as its mean plus the divergence of a $W^{1,p}$ vector by a fixed smooth Poisson equation. The divergence Schauder estimate thus gives $C^{1,\theta'}$ for some $\theta'>0$. Ordinary elliptic bootstrap then applies since the coefficients depend smoothly on the value and position. No uniform estimate on the derivatives of $M$ is needed. At the fixed point $du=dv$, so (20) yields
$$
                b_u e^{-2u}y[u]=(\sigma-e^u)M+C_u\le-\delta
$$
for $a$ sufficiently large. This proves strict trapping, since $\theta_L=-2$ on the graph as well.

## 8. No bounded-oscillation trapped cuts at zero mass

Suppose $\mu=0$, so $M=0$. Let $u$ be any smooth graph with values in a late block $[a,c]$ where $\ell$ is small. We do **not** assume a bound on its gradient. For these frozen coefficients there is a function $\rho=1+\rho_0$, with $\rho_0$ of mean zero, solving
$$
            \operatorname{div}\big(A(u)d\rho-\rho B(u)\big)=0,\qquad
                 \|\rho_0\|_{W^{1,p}}\le C\ell+o_a(1) .             \tag{23}
$$
Indeed invert $\Delta_{q_a}$ on zero-mean functions, with right side
$$
          \operatorname{div}\big((Q_a-A(u))d\rho_0
                                            +(1+\rho_0)B(u)\big).
$$
This is a contraction by (21) and the embedding $W^{1,p}\subset C^0$. In particular $\rho\ge1/2$ for sufficiently small $\ell$ and large $a$. No differentiated coefficient bound for the composed fields is used.

By (23) and symmetry of $A(u)$ the pairing of $\rho$ with $L_u u$ vanishes exactly. Therefore
$$
 \begin{aligned}
 \int \rho b_u e^{-2u}y[u]\,dA
       &=\langle K_a,\rho\rangle-\int Z_u\cdot d\rho\,dA
                                      +\int \rho r_u\,dA\\
       &=4\pi+O(\ell)+o_a(1)>0 .
 \end{aligned}                                                       \tag{24}
$$
Here $K_a$ is only estimated by (10) in $W^{-1,p}$, using $W^{1,p}\subset W^{1,p'}$. This proves (5), taking the block exactly from minimum to maximum of the graph. For a constant graph one can enlarge the block by an arbitrarily small amount. In particular any putative sequence in assertion 3 of the theorem would violate (5), since $\ell\le\sqrt{c-a}E(a)$. This proves the converse.

To obtain strict untrapped cuts use (22) with the entire term $\sigma M$ omitted, including in the projected equation. All the uniform bounds on the projected solution and the fixed point argument are unchanged. This time
$$
    C_u=\mathcal A^{-1}\left(4\pi+\int(r_u+B(u)\cdot dv)\,dA\right)
                         \ge 2\pi/\mathcal A
$$
on every sufficiently late block of the required fixed width. At the smooth fixed point one has $b_u e^{-2u} y[u]=C_u>0$. These cuts are not asserted to form a foliation. This completes the theorem.

## 9. Checks and limits

For the one-ended Kruskal example of IncomingTrapping.md §10, $D=0$ and $K_s-z(s)=(2M_{\rm Sch}/R^3)e^s$ with entrance radius $R$. Formula (3) gives precisely $M_{\rm Sch}$ and the late round cuts are strictly trapped. A flat cone with regular vertex has zero limiting mass, and for the standard round cuts $K_s=z(s)$ for all $s$. Negative mass Schwarzschild on its vacuum region would give the opposite sign. It does not have the required smooth vacuum bounded sides, which enter in (8) and in eliminating the growing mode. This also explains why merely solving the formal null constraint equations would not suffice.

The theorem excludes neither a singularity with zero limiting mass nor a failure of (1). In particular highly twisted similarity cones can have persistent normalized shear, and the angular geometry of an arbitrary compact-trace terminal past need not be uniformly controlled in generator labels. The positive-mass result produces trapped cuts **on the given sheet**. It is distinct from a proof that some trapped surface elsewhere in the spacetime suffices for a specified initial footprint.
