# Sharp realization of a vacuum shear jump on smooth complete maximal data

**Paper theorem.** A sphere carrying the nonflat incoming data of CapConcentration.md (13) cannot bound a smooth vacuum ball. We prescribe its limiting shear with arbitrary smooth polarization on a round sphere. We realize both the thickness and amplitude exponents of the curvature cost in ImpulseTrace.md (1)–(3) simultaneously. The data are smooth complete vacuum data on $\mathbb R^3$, maximal and asymptotically flat. The construction is on a spacelike slice and solves the constraints exactly. It requires no existence theorem for an impulsive characteristic problem.

Compare [Luk–Rodnianski, §3.1](https://arxiv.org/abs/1209.1130) on regularized characteristic data and [Rodnianski–Shlapentokh-Rothman, §1.3](https://arxiv.org/abs/1705.09674) on a weak join across a cone. Here the pulse returns to nearly flat data on both sides. We first address sharpness for the sphere data alone. Maintaining an entire nonflat exterior is a separate gluing problem.

## 1. Statement

Fix a smooth nonzero symmetric trace-free tensor $N$ on $(S^2,\sigma)$. Write $D=\sigma^{-1}N$. For $0<e\le E$ and $0<\varepsilon\le\min(e,\varepsilon_0)$, there are data $(g,k)$ as above, with $k=-\mathbf g(\nabla T,\cdot)$ and the following properties. Constants, including the sufficiently small $\varepsilon_0$, may depend on $N$ and $E<\infty$. At the coordinate sphere $r=1$, use its original angles for the conformal marking and the incoming normalization of CapConcentration.md. With $b=e^2\varepsilon$,
$$
 \begin{split}
 h&=(1+O(b))\sigma,\qquad a=1+O(b),\qquad \omega=O(b),\\
 B_-&=-I+O(b),\qquad B_+=I+eD/2+O(b),\qquad y=1+O(b).
 \end{split}                                                        \tag{1}
$$
The errors have any prescribed finite number of angular derivatives, for instance four. The collar assumptions hold through a fixed positive depth. With the definitions of $d,\delta$ there,
$$
 \begin{split}
 d&\asymp e,\qquad \delta\asymp e^2\varepsilon,\qquad
         \sup |k|\le Ce,\qquad 0\le m_{\rm ADM}\le C e^2\varepsilon,\\
 \sup_{\rm cap}|W|_T&\asymp e/\varepsilon,\qquad
 \int_{\rm cap}|W|_T\,d\mu_g\asymp e,\qquad
 \int_{\rm cap}|W|_T^2\,d\mu_g\asymp e^2/\varepsilon .                \tag{2}
 \end{split}
$$
Here $m_{\rm ADM}$ denotes ADM energy in the displayed end. The cap is the unit ball. The three curvature lower bounds already hold within depth $C\varepsilon$ of its rim. In particular the upper counterparts to the forced lower bounds $d^3/\delta$ and $d^4/\delta$ hold with uniform constants. For fixed $e$ all of (6)–(7) of ImpulseTrace.md apply on any inward depths $h_1\to0$ with $\varepsilon=o(h_1)$.

## 2. A seed with no singular constraint terms

Write $g_0$ for the Euclidean metric. Choose $f\in C^\infty_c((-1,1))$ with $f(0)=0$, $f'(0)=1/2$, and put
$$
 s=(r-1)/\varepsilon,\qquad F=e\varepsilon f(s),\qquad
 h_r=\sigma\exp(FD),\qquad \bar g=dr^2+r^2 h_r .
$$
The matrix product defines a positive symmetric tensor. The sphere area form for $h_r$ is exactly the round one. Put
$$
       S_{rj}=0,\qquad S_{AB}=-\tfrac12 r^2 F'(h_rD)_{AB}.
$$
This is trace-free, and the spatial sphere shape for $\bar g$ is $r^{-1}I+F'D/2$. Set $J=\{|r-1|\le\varepsilon\}$. In this proof estimates of coefficient functions on a fixed annulus include any fixed finite number of angular derivatives, with order-dependent constants.

By the scalar Gauss and normal evolution equations, using $\bar H=2/r$,
$$
 R_{\bar g}=2r^{-2}(K_{h_r}-1)-|F'D/2|^2.
$$
It is supported in $J$ and bounded by $C(e\varepsilon+e^2)\le C e^2$. The radial momentum source is $-(\bar A:S)$, where $\bar A$ is the spatial second form, hence $O(e^2)$. The angular momentum source is
$$
         (\operatorname{div}_{\bar g}S)_A
           =-\tfrac12 F'(\operatorname{div}_\sigma N)_A
                                            +O(e^2\varepsilon).
                                                                    \tag{3}
$$
Neither source contains $F''$. The full Ricci tensor will contain it.

## 3. Solving the momentum constraint with a central cancellation

Use the conformal Killing operator $\mathcal L X=\mathcal L_X\bar g-\tfrac23(\operatorname{div}_{\bar g}X)\bar g$. We solve
$$
                \operatorname{div}_{\bar g}(S+\mathcal L X)=0 .
$$
Let $\chi$ be supported in $(2/3,3/2)$ and one near the shell, and set
$$
 X_0^r=0,\qquad X_0^A=\tfrac12(\operatorname{div}_\sigma N)^{\sharp A}
                         \chi(r)\int_0^r F(w)\,dw .
$$
Here $\sharp$ uses $\sigma$. This field is $O(e\varepsilon^2)$, with radial derivative $O(e\varepsilon)$ on the shell and $O(e\varepsilon^2)$ elsewhere. At its center $r=1$ the radial derivative vanishes. We claim
$$
 \begin{split}
 G&=\operatorname{div}_{\bar g}(S+\mathcal L X_0),\\
 |G|&\le C\left(e^2{\bf1}_{J}
                 +e\varepsilon^2{\bf1}_{[2/3,3/2]}(r)\right).
 \end{split}                                                        \tag{4}
$$
Indeed for a tangential field the mixed component of $\mathcal L X_0$ is $\bar g_{AB}\partial_r X_0^B$. Its radial derivative contributes $\frac12 F'\operatorname{div}_\sigma N+O(e\varepsilon)$ on $J$, canceling (3). The $rr$ component is $-\frac23\operatorname{div}_\sigma X_0$ by the area formula, so its radial derivative is $O(e\varepsilon)$. All other terms contain at most a first radial derivative of the field and bounded metric first derivatives, or only angular derivatives of these. This proves (4), including the angular estimates. The primitive in $X_0$ is useful when $e$ tends to zero.

For $Y=X-X_0$ use the variational form
$$
     \tfrac12\int \mathcal L Y:\mathcal L V\,d\mu_{\bar g}
                                      =\int G(V)\,d\mu_{\bar g} .
$$
The homogeneous energy space is the completion of smooth compactly supported Cartesian vector fields in $\|\partial V\|_{L^2(g_0)}$. Denote by $E_m$ the sum of these norms after up to $m$ Lie derivatives by the three rotations, including order zero. For Cartesian components
$$
            \|V(r,\cdot)\|_{H^m(S^2)}\le C_m r^{-1/2} E_m(V).
                                                                    \tag{5}
$$
Integrate a radial derivative from infinity and use Cauchy–Schwarz with weight $r^2$. Lie rotation derivatives differ from ordinary rotation derivatives by constant matrices, and the rotations span each tangent plane. The same estimate holds for scalars.

The Euclidean identity
$$
 \int|\mathcal L_0 V|^2=2\int|\partial V|^2
                              +\tfrac23\int|\operatorname{div}_0 V|^2
$$
follows by integration by parts. The perturbation in the form is $O_E(\sqrt\varepsilon)$ in energy operator norm, since the metric difference is $O_E(\varepsilon)$ and its first derivatives are bounded on $J$ and zero elsewhere. Use (5) for the undifferentiated fields. Thus Lax–Milgram applies. The source has dual norm $O(b)$ by (4)–(5), since $e\varepsilon^2\le b$. Also
$$
                           E_m(Y)\le C_m b .                         \tag{6}
$$
To justify the commutations without using a bound on the radial derivative of the Christoffel symbols, pull the equation back by finite rotations. The forms are differentiable to all orders as energy operators, uniformly bounded with all fixed-order rotation derivatives by the same argument. Their inverses have bounded derivatives by differentiating the inverse, since coercivity is uniform. The rotated sources have dual derivatives $O_m(b)$. By uniqueness the rotated solutions are the rotated fields, proving (6). For each fixed $\varepsilon$ all fields are smooth by local elliptic regularity.

On $1/2\le r\le2$ define $Z_j=(\mathcal L Y)_{rj}$. Its $L^2_r H^m$ norm is $O_m(b)$. In the divergence equation
$$
       \partial_r Z_j=-G_j-\bar g^{AB}\partial_A(\mathcal L Y)_{Bj}
                             +\text{bounded coefficients times }\mathcal L Y
$$
all terms on the right have $L^1_r H^m$ norm $O_m(b)$ by (4), (6) at one higher order and bounded angular derivatives of the coefficients. Consequently $\sup_r\|Z\|_{H^m}\le C_m b$. The algebraic identities
$$
 \begin{split}
 Z_r&=\tfrac43\partial_r Y^r
            -\tfrac23(2Y^r/r+\operatorname{div}_\sigma Y^A),\\
 Z_A&=\bar g_{AB}\partial_rY^B+\partial_A Y^r
 \end{split}
$$
and (5) give $\partial_rY=O(b)$. Here the divergence notation means the angular divergence of the tangential vector. Thus $\mathcal L Y=O(b)$. Differentiating once using the flux equation gives on the annulus
$$
 |\partial_r^2Y|+|\partial_r\mathcal L Y|
               \le C\left(e^2{\bf1}_J+b\right).
$$
In particular the derivative of a first metric derivative multiplied by $Y$ costs at most $C(e/\varepsilon)b\le C_E e^2$ on $J$. For $r<1/2$ the flat vector equation and interior estimates give $O(b)$ in every fixed order. For $r>2$ one has $\partial^jY=O_j(b r^{-1-j})$. For example cut off to zero on $r\le 8/5$ and to $Y$ on $r\ge 9/5$. The Euclidean vector operator on this product is supported on a fixed annulus with smooth norms $O_j(b)$ by interior estimates. Its inverse in the energy space has kernel homogeneous of degree $-1$, smooth away from zero, by the explicit Fourier inverse of $|\xi|^2 I+\xi\otimes\xi/3$ up to sign.

It follows that $\widetilde k=S+\mathcal L X$ is transverse trace-free and
$$
 \begin{array}{ll}
 \widetilde k-S=O(e\varepsilon),\quad
           \partial_r(\widetilde k-S)=O(e)&\text{on }J,\\
 \widetilde k-S=O(b)&\text{at }r=1,\\
 |\widetilde k|+(1+r)|\partial\widetilde k|
                      \le Cb(1+r)^{-2}&\text{off }J .
 \end{array}                                                        \tag{7}
$$
For the center bound use $F(1)=0$. The exterior bounds have the analogous higher-order versions in the truly flat end.


## 4. Scalar correction

Solve
$$
 -8\Delta_{\bar g}\phi=|\widetilde k|^2_{\bar g}\phi^{-7}
                                      -R_{\bar g}\phi,\qquad
                         \phi=1+\psi,\quad \psi\to0 .
$$
For $|\psi|\le1/2$ the right hand side and its Lipschitz constant in $\psi$ are bounded by $C q(r)$, where
$$
                  q=e^2{\bf1}_J+b^2(1+r)^{-4}.
$$
The inverse of $-8\Delta_{\bar g}$ with zero limit can first be taken in the energy space by (5) at $m=0$, since $\int_0^\infty r^{3/2}q\,dr=O(b)$. A radial function has precisely the Euclidean radial Laplacian, by the area identity. Thus comparison with the nonnegative Newton potential of $Cq$ bounds the solution by $C'b/(1+r)$. Indeed the radial potential is a constant times $r^{-1}\int_0^r s^2 q(s)\,ds+\int_r^\infty s q(s)\,ds$. Comparison holds by testing the weak inequalities with the positive parts in the energy space. The same estimate for differences gives a contraction in the uniform norm on the ball of radius $1/2$ when $\varepsilon_0$ is small. The resulting positive solution is smooth for fixed parameters by elliptic regularity.

Here are derivative details. Start the iteration at $\psi=0$. For each fixed $m$ the spherical $H^m$ norm of the source at radial value $r$ is at most
$$
                    C_m q(r)(1+\|\psi(r)\|_{H^m}).
$$
Use (7) and the ordinary composition estimate for the smooth scalar functions on $[1/2,3/2]$ with a uniform $L^\infty$ bound on their argument. Rotating the scalar variational form as in (6), the energy norm $E_m$ of the new iterate is bounded by
$$
 C_m\int_0^\infty r^{3/2}q(r)(1+r^{-1/2} E_m(\psi))\,dr
                                    \le C'_m b(1+ E_m(\psi)).
$$
For the required finite orders choose $\varepsilon_0$ sufficiently small, giving $E_m(\psi)\le C_m b$ in the limit by weak compactness. The radial equation on the annulus is
$$
 \partial_r(r^2\partial_r\psi)
   =-\Delta_{h_r}\psi-\tfrac18 r^2
           (|\widetilde k|^2_{\bar g}\phi^{-7}-R_{\bar g}\phi) .
$$
The right hand side is $O_m(b+e^2{\bf1}_J)$ in angular norms. The radial flux has norm $O_m(b)$ at some radius by the energy estimate, hence everywhere on the annulus. Thus
$$
        \psi,\partial_r\psi=O(b),\qquad
        \partial_r^2\psi=O(b+e^2{\bf1}_J).
                                                                    \tag{8}
$$
Interior and rescaled exterior estimates give $|\partial^j\psi|\le C_j b(1+r)^{-1-j}$ for $r\le1/2$ or $r\ge2$. Indeed there the metric is Euclidean and the scalar nonlinearity has smooth coefficients of size $O_j(b^2)$ on interior balls and $O_j(b^2 r^{-4})$ on rescaled exterior annuli before multiplying by $r^2$ in the rescaled equation. Start from the uniform bound and bootstrap the interior Poisson estimates.

Set $g=\phi^4\bar g$ and $k=\phi^{-2}\widetilde k$. The conformal scalar-curvature and divergence formulas give $R_g=|k|_g^2$, $\operatorname{div}_g k=0$ and $\operatorname{tr}_g k=0$. The data are complete by metric comparison. The end estimates give the stated ADM upper bound by the defining surface integral. The limit exists by integrability of $\Delta_0\phi$ in the end. Nonnegativity follows from the positive mass theorem, or just its Riemannian version here.

## 5. Reading the shape, curvature and depth

At $r=1$ the induced metric is exactly $\phi^4\sigma$. Before the conformal change the spatial shape and tangential seed endomorphism are $I+eD/4$ and $-eD/4$. The spatial shape changes to $\phi^{-2}(\bar A^\sharp+2\phi^{-1}\partial_r\phi\,I)$ and the tangential curvature endomorphism of the slice is $\phi^{-6}\bar g_{\rm tan}^{-1}\widetilde k_{\rm tan}$. Use (7)–(8). The two raw shapes are minus this last endomorphism plus or minus the spatial shape. The incoming trace is $-2+O(b)$, hence the rescaling has $a=1+O(b)$ and $\omega=d\log a+k(\nu,\cdot)=O(b)$. This proves (1), $d\asymp e$, and $\delta\le Cb$. In estimating $B_+^0-I$ use the explicit light-cone cut of CapConcentration.md, a smooth expression in the first two derivatives of the radius, which here is $1+O(b)$.

In a vacuum development the electric part of the Weyl tensor is, up to overall sign, $\operatorname{Ric}_g+(\operatorname{tr}k)k-k^2$ and the magnetic part is a spatial curl of $k$. These control all components in the $T$ frame algebraically. The above estimates give
$$
    |W|_T\le C\big((e/\varepsilon){\bf1}_J+b(1+r)^{-3}\big).
                                                                    \tag{9}
$$
For a direct lower bound on $J$, the angular block of $\operatorname{Ric}_g$ has leading term
$$
              -\tfrac12 r^2 F'' h_rD+O_E(e).
$$
Indeed the only large term before the conformal change is $-\partial_r\bar A_{AB}$ by the spatial Gauss formula in Gaussian coordinates. All other terms differ from the flat expression by $O_E(e)$, since they use first radial and up to second angular derivatives. Formula (8) gives only an $O_E(e)$ change from conformal derivatives. The sign of the electric convention does not affect the norm. The fixed profile has $|f''|$ bounded below on a subinterval in $(-1,0)$ since $f'(0)=1/2$. The tensor $N$ has magnitude bounded below on an angular patch. Thus $|W|_T\ge c e/\varepsilon$ on a substrip of volume at least $c\varepsilon$ on the bounded side. It lies within distance $C\varepsilon$ by radial paths. This proves the curvature bounds of (2).

We justify a collar of fixed depth despite (9). In the middle annulus the Cartesian first derivatives of $g$ are bounded and the full second derivatives are bounded by $C_E(1+\varepsilon^{-1}{\bf1}_J)$. The inward geodesics from the sphere start in the radial direction, with radial speed at most $-3/4$ for small $\varepsilon$. The coordinate acceleration is bounded, so they remain in the annulus with radial speed at most $-1/2$ for a fixed short time. Along them the spatial curvature has bounded integral by that speed. In spatial parallel frames the Jacobi integral equation shows the differential on angular directions differs from the initial one by $O_E(t)$, since the initial spatial shape is bounded, the integrated curvature is bounded, and the Jacobi fields are bounded by absorption on a fixed short interval. Parallel transport itself differs from the coordinate identification by $O_E(t)$ by the connection bound. This proves local comparability and nonfocality. On every nearby level $r=r_*$ the hitting time is smooth in the footpoint, with angular derivative $O_E(t)$ by the radial speed and the angular Jacobi estimate. The induced map from the initial unit sphere to the angular labels at $r_*$ is $C^1$ close to the identity. It is a degree one local diffeomorphism, hence a diffeomorphism. Use the common range of levels attained by all normals and then shorten the time uniformly to lie in that range. This proves embedding with uniform comparisons. A shorter path to the boundary would give a second minimizing normal in the same range, which is impossible. The integral of $|k|$ is bounded by (7).

Finally (1) of ImpulseTrace.md at depth $h_1=c_1\varepsilon$ gives
$$
            c e\le d\le C\left(\sqrt{\delta/(c_1\varepsilon)}
                                            +c_1 e\right)
$$
by (9). Choose $c_1>0$ sufficiently small independently of both parameters. This proves $\delta\ge c'e^2\varepsilon$, completing (2). In particular the scale of the small boundary defect is established on the corrected data, without assuming a nonvanishing coefficient in a formal expansion of the boundary energy.

The construction does not preserve the nonflat exterior off the sphere. For fixed $e$ the two sides outside the pulse tend locally smoothly to flat data. The unweighted impulse across the whole pulse can therefore cancel while the one-sided trace in ImpulseTrace.md has the prescribed nonzero limit. No naked singularity or incompleteness is inferred from these data.
