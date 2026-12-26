# Trapping or a positive shear cost on a collapsing incoming vacuum cone

**Paper proof.** We give a local alternative toward the trapped-surface conjecture of [Christodoulou, A34](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf), also [Luk, ICM §4.4, Conjecture 4.8](https://web.stanford.edu/~jluk/ICMcorrected.pdf). It is for smooth vacuum fillings, with no symmetry of the data. A one-sided spinor inequality on each cut eliminates a growing solution of the null constraints. The remaining alternative either makes a strict trapped cut or rigidly determines a flat filling. A finite-interval version allows nonzero incoming shear and makes no curvature assumption anywhere to the future of the starting cap.

## 1. Statement

Work in the smooth four-dimensional maximal globally hyperbolic vacuum development of data on $\mathbb R^3$. A *cap* is a marked smooth closed three-ball $B$ in a smooth spacelike Cauchy slice. Write $S=\partial B$, $T$ for the future unit normal, $\nu$ for the outward unit normal in that slice. Use $k=-\mathbf g(\nabla T,\cdot)$ on the slice. Assume the expansion along $T-\nu$ is strictly negative everywhere on $S$.

Follow the future inward normal null geodesics of $S$, as long as they form a smooth embedded **achronal** sheet $\mathcal N$ without degeneracy. The expansion stays negative by vacuum Raychaudhuri. Choose the unique positive scaling $L$ of the generator with
$$
          \theta_L=-2,\qquad Ls=1,\qquad s|_S=0 .
$$
Thus $s$ measures logarithmic area contraction, not affine distance. We use product regions $[0,b]\times S$ in these coordinates. Let $h_s$ be the induced cut metric pulled back by the generators, $B_L$ the null shape endomorphism, and write
$$
             q_s=e^{2s}h_s,\qquad B_L=-I+D,\qquad \mathrm{tr}\,D=0.
$$
The dimensionless shear $D$ uses one index raised. Use any fixed smooth background on the marked sphere for its angular $C^2$ norms.

**Theorem 1 (finite test).** Fix any compact set of smooth vacuum cap data in the smooth topology on a marked closed ball, with positive metric and strictly negative inward expansion. There are numbers $b<\infty,\ \epsilon>0$, depending only on that set and the marking, with the following property. For any such cap in any of the above developments admitting $\mathcal N$ through $s=b$, if
$$
              \int_0^b \|D(s)\|_{C^2(S)}^2\,ds\ \le\ \epsilon , \tag{1}
$$
then at least one of the following holds.

* $D^+(B)$ is compact **in the development**, using the closed initial ball.
* There is a smooth closed strictly future trapped spherical cut on $\mathcal N$ at $0<s<b$. The cut may have different $s$ on different generators.

The test is scale invariant on rescaling a cap to the prescribed set by a constant change of length unit. There is no bound on the exterior of the cap, on the later spacelike fillings of the cuts, on transverse curvature derivatives, or on any foliation of the future region. The compact set in the theorem is only for the **initial** cap. In particular it may consist of the one initial cap under consideration.

**Theorem 2 (zero shear).** If the sheet is smooth and achronal for every $s\ge0$ and $D=0$ there, then either it contains strictly future trapped cuts arbitrarily far down the sheet, or the original cap is a spacelike part of Minkowski space with boundary on a light cone, and $D^+(B)$ is compact. The first alternative requires no roundness of the initial metric, no self-similarity and no restriction on the conjugate shear or interior curvature.

For example, in a terminal-past test take $B$ with interior the trace of the terminal past on a Cauchy slice, and with a smooth inward boundary sheet as above. Then $D^+(B)$ is noncompact, since the generating timelike curve stays in it to the future. Every point of $\mathcal N$ lies in $D^+(B)$, as shown below. Thus in the zero shear case the conclusion of A34 holds for the trace on this slice, including the closure. In the finite test, absence of trapped surfaces in any open enlargement forces failure of (1) if such a sheet runs to $b$. More generally noncompactness holds if even one future-inextendible causal curve stays in $D^+(B)$. On repeated normalized caps from a common compact set this gives a **uniform cost on every available block**, rather than just the pointwise condition that the shear cannot vanish identically.

The theorem concerns the competition of focusing, the geometry on the bounded side and a generator reaching an end. It does not say that arbitrary terminal pasts have such regular boundary sheets or small shear. In particular the twisted self-similar constructions of [Shlapentokh-Rothman, arXiv:2204.09891, Theorem 1.3 and Remark 1.2](https://arxiv.org/abs/2204.09891) use different regularity and are not presumed to satisfy the hypotheses.

**Comparison with formation results.** [Klainerman–Luk–Rodnianski, arXiv:1302.5951, Theorem 3 and Proposition 2](https://arxiv.org/abs/1302.5951) obtain trapping from anisotropic short-pulse data with positive integrated outgoing shear somewhere, using distorted surfaces. [An–Luk, arXiv:1409.6270, Theorem 1.3, (1.4)–(1.5)](https://arxiv.org/abs/1409.6270) give characteristic existence and formation with a lower bound on the radiation integral and a flat initial incoming cone. Here existence of the incoming sheet to the specified contraction is assumed, and the finite test puts an **upper** bound on the normalized shear on that sheet. The bounded-side filling enters through a spinor estimate on every cut and through stability of the compact alternative. The comparison $1/3>1/4$ and the quantitative alternative form the main argument. We make no separate novelty claim for the Dirac boundary problem, the graph transformation or the flat rigidity implication.

## 2. Cuts and their bounded sides

Every smooth graph cut $s=u(x)>0$ inside the sheet is spacelike and acausal. Indeed on an achronal smooth null hypersurface any causal connection between two interior points must be along a generator. A direction other than the generator gives a timelike shortcut by extending slightly along the sheet and rounding a corner. We use cuts strictly inside the parametrized range, taking a limit for endpoint bounds when needed. Such a cut belongs to a smooth spacelike Cauchy surface by [Bernal–Sánchez, gr-qc/0512095, Theorem 1.1](https://arxiv.org/abs/gr-qc/0512095). It bounds a compact region there, and the future null direction $L$ is the inward one. To see the orientation, project the sheet to the starting Cauchy slice by any smooth timelike threading. The projection is injective, a local diffeomorphism away from its boundary. It leaves $S$ into the bounded side and cannot meet $S$ again. The cuts project to embedded spheres isotopic through the intervening cuts to $S$, moving to the bounded side, since the projected generator is transverse to each cut. Projection from the new Cauchy slice by the same threading preserves bounded sides, and the sign of that transverse component distinguishes the two future null directions.

Also each point of $\mathcal N$ is in $D^+(B)$. A timelike path to it from the exterior of $B$ would have to cross the threading over $S$, giving a strict chronological predecessor on $S$ in contradiction to achronality. The same argument works for a causal path from the exterior. At the crossing of the threading over $S$ it has a strict timelike predecessor on $S$ by the threading itself, and the remaining causal part gives the contradiction by push-up. We use the closed-domain convention that the entire causal shadow on the starting slice is contained in $B$.

The future normal on the new Cauchy slice can be prescribed at the cut to give $L=T-\nu$ exactly. Indeed this is a smooth finite boost of the original pair there. In Gaussian time of that slice use a spatial normal distance coordinate $r$ to the cut. A graph with value zero there and normal slope $a(x)$, $|a|\le a_0<1$, realizes the desired boost. Use time $a(x)\delta F(r/\delta)$ where $F$ is compactly supported, $F(0)=0$, $F'(0)=1$, $|F'|\le1$. The tangential derivatives are uniformly small and the change is spacelike for small $\delta$. A compact change of a spacelike graph with this threading is still Cauchy. It separates, all crossings are in one direction, and no inextendible causal curve remains in the compact region of change. This choice of slice is only used for the spinor test. On the initial cap itself we keep its actual normal when proving rigidity.

## 3. A one-sided boundary inequality

On a cut let $\underline L$ denote the *other* future null normal with $\mathbf g(L,\underline L)=-2$. Write
$$
        y=\tfrac12\theta_{\underline L},\qquad
        \nabla_X L=B_L X+\omega(X)L
$$
for tangential $X$. Choose the filling slice of §2 with $L=T-\nu$ on this cut. For any smooth negative-chirality surface spinor $\varphi$ in the conventions below,
$$
             \int_S y |\varphi|^2\,dA_h
           \ \le\ \int_S
             |(\mathscr D+\tfrac12 T\!\cdot\!\omega^\sharp\!\cdot)\varphi|^2\,dA_h .
                                                               \tag{2}
$$
Here and below the sphere is identified by the generator labels. The key point is the coefficient **one quarter** on the square of $\omega$ after expansion. There is no sign requirement on $y$.

We give the proof and the equality information used later. Use the complex four-dimensional spacetime spin representation on the compact cap, spatial Clifford multiplication skew-adjoint and $T\cdot$ self-adjoint with square one in the positive hypersurface inner product. Put
$$
 \Gamma=T\!\cdot\!\nu\!\cdot,\quad P_\pm=(1\pm\Gamma)/2,\quad
 p=-k,\quad P=\mathrm{tr}_S p,\quad
 \mathscr D=\nu\!\cdot\! e_A\!\cdot\,\nabla^S_A .
$$
The sum uses an orthonormal tangent pair. The product spin connection $\nabla^S$ keeps the two normal symbols fixed. Let $\mathcal W$ be the Dirac–Witten operator using the spacetime spin connection $\widetilde\nabla$ along the filling. The vacuum integrated identity in [X. Zhang, *A new quasi-local mass and positivity*, equations (2.3)–(2.9)](https://arxiv.org/abs/gr-qc/0603004) is
$$
 \int_B (|\widetilde\nabla\psi|^2-|\mathcal W\psi|^2)=
 \int_S \mathrm{Re}\left\langle\psi,
     \left(\mathscr A-\tfrac12 H+\tfrac12 P\Gamma\right)\psi\right\rangle,
 \qquad \mathscr A=\mathscr D-\tfrac12 p_{\nu A}T\!\cdot\!e_A\!\cdot . \tag{3}
$$
Use the appropriate cap at the cut on the left. Here $H=\mathrm{div}_S\nu$. This is the Dirac–Witten Weitzenböck formula with the vacuum constraint terms zero. The compact orientable three-ball has a spin structure. On $S^2$ the induced spin structure is unique. The self-adjoint surface operator $\mathscr A$ exchanges $P_+$ and $P_-$, since $\Gamma$ is parallel for the product connection and anticommutes with both displayed terms. In the chosen normalization $\omega_A=-p_{\nu A}$.

For clarity, the homogeneous boundary condition $P_-\psi=0$ for $\mathcal W$ is elliptic and self-adjoint. Its allowed subspace is its own annihilator for the normal Green pairing since $\nu\cdot$ exchanges the two equal halves. The tangential principal symbol anticommutes with $\Gamma$ and has square $|\xi|^2$ in the self-adjoint symbol convention, so its decaying half-space data project isomorphically by $P_-$ for every $\xi\ne0$. This is the local elliptic boundary condition recalled immediately before Proposition 1 of Zhang. The zeroth order trace term of $\mathcal W$ is self-adjoint. Hence the smooth compact problem is Fredholm of index zero with smooth kernel by elliptic boundary theory. A kernel element with this homogeneous condition has in (3) only the boundary term $-(H-P)|\psi|^2/2$, with $H-P=-\theta_{T-\nu}>0$. It follows that it vanishes identically. Thus arbitrary smooth $P_-$ values admit a unique smooth solution of $\mathcal W\psi=0$, by lifting the boundary values and solving the homogeneous-boundary problem. Strict inward negativity removes any need for a sign assumption on the interior trace of $p$ in this argument. This use of a strict boundary sign to eliminate the kernel is already in [Zhang, arXiv:0905.2728, Proposition 1(c), (2.5) and its proof](https://arxiv.org/abs/0905.2728). For a related spinorial inequality involving the mean curvature vector compare [Hijazi–Montiel–Raulot, arXiv:1502.04087, Theorem 1](https://arxiv.org/abs/1502.04087), which uses an outer untrapped boundary and excludes interior apparent horizons.

For $\varphi=P_-\psi$ and $\eta=P_+\psi$, (3) now gives
$$
 0\le\int_B|\widetilde\nabla\psi|^2
 =\int_S \left(2\mathrm{Re}\langle\eta,\mathscr A\varphi\rangle
             -\tfrac{H-P}{2}|\eta|^2-\tfrac{H+P}{2}|\varphi|^2\right).
                                                               \tag{4}
$$
Here $H-P=2$ and $(H+P)/2=y$. Completing the square proves (2). Formula (4) also holds before this boost, with the actual $H,P$ of the cap and $H-P>0$. Equality after completing its square forces a spacetime-parallel spinor along the entire filling, with $\eta=2\mathscr A\varphi/(H-P)$ on the boundary.

## 4. The transported constraints

Set $\alpha=\frac12\mathrm{tr}(D^2)$, $z=e^{-2s}y$, and use the Gauss curvature $K_q$ of $q_s$. All angular fields below use the flow coordinates of $L$. The vacuum equations on $\mathcal N$ give
$$
 \begin{split}
 q'&=2q D, \qquad \nabla_L L=-(1+\alpha)L,\\
 \omega'&=2\omega-d\alpha-\mathrm{div}_{q}D,\\
 z'&=(1+\alpha)z-K_{q}+\mathrm{div}_{q}\omega+|\omega|_{q}^2 .
 \end{split}                                                    \tag{5}
$$
The prime denotes Lie transport, so for a covector it differentiates components in the transported coordinates. In particular $dA_q$ is constant along the flow.

Here is a check with $R(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}$. The normalization and nonaffine Raychaudhuri give the first line. For transported tangent fields $[L,X]=0$ one has
$$
       \nabla_L X=B_L X+\omega(X)L,\qquad
       \nabla_L\underline L=(1+\alpha)\underline L+2\omega^{\sharp_h}.
$$
In $\mathrm{Ric}(X,L)$ the $L$ component of $R(L,X)L$ is
$\omega(B_L X)+\omega'(X)+d\alpha(X)$. The two tangential components traced in $R(\cdot,X)L$ give $(\mathrm{div}B_L)(X)-d\theta_L(X)+\omega(X)\theta_L-\omega(B_LX)$. This proves the second line. For the last, put $\bar B$ for the conjugate null shape endomorphism and $K_{\rm amb}$ for the ambient sectional curvature on the tangent plane. Differentiation of the conjugate second form using the two displayed identities gives
$$
       \theta_{\underline L}'=(1+\alpha)\theta_{\underline L}
              +2\mathrm{div}_h\omega+2|\omega|_h^2
              -2K_{\rm amb}-\mathrm{tr}(B_L\bar B).
$$
In fact the curvature trace is $\sum_A\mathbf g(R(L,e_A)\underline L,e_A)=-2K_{\rm amb}$ by the tangential vacuum equations. The shape product from the transported second slot and the two inverse-metric derivatives give the negative product shown. The Gauss identity is
$$
 K_h=K_{\rm amb}-\tfrac12\theta_L\theta_{\underline L}
                                      +\tfrac12\mathrm{tr}(B_L\bar B).
$$
This yields the last line of (5) after scaling. The absence of conjugate shear from that line will be important.

For comparison see the graph formula immediately after (2.5) in [Roesch–Scheuer, arXiv:2103.16402](https://arxiv.org/abs/2103.16402), with a different choice of null normalization. For a new cut $s=u(x)$ the generator normalization $L$ is unchanged. If $X$ is tangent on a constant cut its new representative is $X+X(u)L$. Writing $W=\mathrm{grad}_h u$, the new conjugate normal is $\underline L+2W+|W|_h^2 L$. Its half expansion $y[u]$ satisfies
$$
 e^{-2u} y[u] =
 z+\Delta_q u+2\omega(\mathrm{grad}_q u)-\alpha|du|_q^2
                -2q(D\,\mathrm{grad}_q u,\mathrm{grad}_q u)
                                \quad\text{at }s=u(x).         \tag{6}
$$
All operators on the right use the **constant-$s$** angular metrics, evaluated afterwards at $s=u(x)$. To verify it, extend $u$ constantly along $L$. The derivative of $\underline L$ contributes to the unscaled half trace $y+2\omega(W)-(1+\alpha)|W|_h^2$. The term $2W$ contributes $\Delta_h u-2h(B_L W,W)$ since the tangential part of $\nabla_L W$ is $-B_LW$. The last term contributes $-|W|_h^2$. Combining gives (6). In particular for $D=0$, the quadratic slope terms exactly cancel.

After constant rescaling on each cut, (2) becomes
$$
       \int_S z|\varphi|^2\,dA_q
       \le \int_S|(\mathscr D_q+\tfrac12 T\!\cdot\!\omega^{\sharp_q}\!\cdot)
                                                    \varphi|^2\,dA_q. \tag{7}
$$
This just uses that the two first-order or one-form terms acquire the same factor $e^s$ when the metric is $h=e^{-2s}q$. The normal symbols in this expression are fixed abstract Clifford symbols. Test spinors can in particular be chosen in one local oriented orthonormal frame with compact support in its patch, with the same components for a smoothly varying metric.

## 5. The zero-shear calculation, including formal limits

It suffices here that the transported quantities obey (5) with $D=0$ for every finite $s\ge0$, and (7) on each such sphere. They need not arise from a limiting smooth spacetime. Use $q=q_0$, $K=K_q$, $\omega_0=\omega(0)$ and $z_0=z(0)$. Then
$$
 \begin{split}
    \omega(s)&=e^{2s}\omega_0,\\
    z(s)&=K+e^s(z_0-K)
            +(e^{2s}-e^s)\mathrm{div}_q\omega_0
            +\tfrac13(e^{4s}-e^s)|\omega_0|_q^2 .
 \end{split}                                                    \tag{8}
$$
Divide (7) by $e^{4s}$ and let $s\to\infty$ with a fixed test spinor. The two sides have respective limits
$$
       \tfrac13\int |\omega_0|^2|\varphi|^2,\qquad
       \tfrac14\int |\omega_0|^2|\varphi|^2 .
$$
The Clifford action appearing in the second has norm exactly $|\omega_0|$ on each unit spinor. Thus $\omega_0=0$ by localization. Dividing instead by $e^s$ now gives $z_0\le K$ everywhere. This argument would fail with an unspecified constant in (7).

Put $m=K-z_0\ge0$. If $m$ is positive somewhere, choose a smooth nonnegative bump $a$ compactly supported in $\{m>0\}$ with integral $4\pi$. Solve on the sphere
$$
                         \Delta_q v=a-K
$$
by Gauss–Bonnet. The exact log-cut substitution $u=c+v$ in (6) gives
$$
                          e^{-2u}y[u]=a-e^u m .                 \tag{9}
$$
At a zero of $m$ this would still be zero. To obtain **strict** negativity everywhere, replace the equation for $v$ by
$$
                  \Delta_q v=(1+\delta |S|_q/(4\pi))a-K-\delta
$$
for any fixed $\delta>0$. Its integral is still zero. Outside the support the resulting right side of (9) is at most $-\delta$, and on the support $m$ has a positive minimum. Thus $y[u]<0$ for all sufficiently large $c$. The other expansion remains $-2$. This proves the trapped alternative arbitrarily far down the sheet.

The only remaining entrance data are
$$
                         \omega_0=0,\qquad y_0=K_{h_0}.         \tag{10}
$$
We next show that these two identities alone imply flat filling rigidity.

## 6. Rigidity at the entrance, without any outgoing shear hypothesis

Use the original normal $T$ of the cap, and write $L=a(T-\nu)$ with $a>0$. By uniformization write $h_0=R^2\gamma_{\mathbb S^2}$ in a smooth sphere marking. In Minkowski space consider the embedding
$$
                  \xi\longmapsto (-R(\xi),\,R(\xi)\xi).
$$
Its induced metric is $h_0$ and $L_0=R(\partial_t-\partial_r)$ satisfies $\nabla_X L_0=-X$. The incoming expansion is $-2$ and $\omega_0^{\rm ref}=0$. Its conjugate expansion is $2K_{h_0}$ by the Gauss identity in §4. Choose the reference normal pair $T_0,\nu_0$ with $L_0=a(T_0-\nu_0)$ and $T_0+\nu_0=a\underline L_0$. Thus both expansions in the original normalization agree by (10), so $H,P$ in (3) agree. Also $p_{\nu A}$ agrees since $\omega_A=\partial_A\log a-p_{\nu A}$ with this scaling. This comparison uses a reference normal pair along the sphere only.

Identify the boundary spin bundles by the tangent isometry and this normal identification, choosing orientation consistently. The lift exists since the sphere is simply connected. In particular the product connection and all the boundary symbols in (3) agree. Any constant ambient Minkowski spinor restricts to a spinor $\psi_0$ satisfying on the boundary
$$
        (\mathscr A-H/2+P\Gamma/2)\psi_0=0.                     \tag{11}
$$
This follows pointwise by contracting the tangential spin Gauss formula with $\nu\cdot e_A\cdot$, equivalently Zhang (2.8). The reference second forms enter the contraction only through the indicated traces and normal connection. Now solve the Dirac–Witten problem in the actual cap with datum $\varphi=P_-\psi_0$. Equation (11) gives $P_+\psi_0=2\mathscr A\varphi/(H-P)$, the maximizing component in (4), and the integral at that component is zero by (11). Hence the solution is parallel for the spacetime spin connection on the cap and has **full** boundary value $\psi_0$.

Using a basis of four constant spinors gives a parallel frame on the cap. The four restrictions are a pointwise basis up to and on the boundary. In the identified boundary bundles both tangential spacetime connections annihilate this very same basis. Thus their difference as a matrix-valued tangential one-form vanishes, including the parts from the second fundamental forms that dropped out on contraction in (11). In ordinary vector terms the Lorentz bundle $\mathbb RT\oplus TB$ with its spacetime connection along $B$ is flat, since the Lorentz Lie algebra acts faithfully on Dirac spinors. Its parallel trivialization agrees along the entire boundary with the reference one after fixing it at one point. Indeed parallel transport of the four spinors along boundary paths agrees with that of the constant reference spinors, so the induced transport of vectors agrees by Clifford compatibility. In this trivialization the Minkowski-vector-valued one-form sending $X\in TB$ to its spacetime vector is closed by zero torsion. Integration on the ball gives a spacelike immersion with the original first and second forms and exactly the prescribed boundary embedding, up to one common translation. All of this uses only the cap data, also when the data are smooth limits of constrained caps. The spin connection and the vacuum identity (3) only require the initial constraints, or can be obtained by inserting the data into a smooth Gaussian metric germ.

For the orientation, $\mathbf g(L_0,\nu_0)=-a$ and $\mathbf g(L_0,\cdot)=-R\,d(t+r)$ on the boundary, so $d(t+r)(\nu_0)=a/R>0$. In a spacelike graph the spatial radial derivative of $t+r$ is positive. The projected outward normal therefore points to the side exterior to the star-shaped sphere. Spatial projection is a local diffeomorphism and maps the boundary diffeomorphically to the star-shaped sphere of radius $R(\xi)$. It is a diffeomorphism of the closed ball onto its bounded side. In fact the degree is zero outside and has absolute value one inside by the boundary map, and all local signs coincide. No interior point can map to the boundary by openness. Thus the cap is a spacelike graph over that closed star-shaped ball. It extends to a smooth uniformly spacelike graph on Euclidean space equal to a constant near infinity. Here are details accounting for possible nonconvexity. The boundary time values have a global Lipschitz constant strictly less than one in ambient spatial distance, since distinct points of the cut are spacelike separated and the tangent slopes are uniformly subluminal. Together with the interior gradient bound this gives the strict Lipschitz bound on the ball by splitting line segments at their first and last boundary points. Extend smoothly to a small collar. The strict bound persists after shrinking the collar, by compactness for pairs separated by a fixed distance and the local gradient bound for close pairs. Prescribe constant values outside a sufficiently large ball, retain the strict Lipschitz bound, and extend across the intervening gap by the scalar Lipschitz extension theorem. Smooth by small convolution, using fixed cutoffs to preserve the original graph on the cap and the exterior constant. The cutoff error tends to zero in first derivative since the two functions tend uniformly to one another, and the strict margin suffices.

**Alternative proof input and priority.** The flat rigidity implication is also obtainable from [Kazaras–Khuri–Lin, arXiv:2508.17585, Definition 1.2 and Theorem 1.5](https://arxiv.org/abs/2508.17585). Before knowing anything about the interior, use the Minkowski reference cut and pair above to prescribe on its spatial projection the time function and its full spatial gradient corresponding to $T_0$. The first jet is compatible because $T_0$ is orthogonal to the cut, and the gradient has norm strictly less than one. Extend smoothly in a thin collar, preserving a uniform spacelike margin. The same separated-pairs and small-distance argument as above gives a strict ambient Lipschitz bound on that collar. The extension and smoothing argument gives a spacelike Minkowski graph on the **exterior** with this jet and constant time near infinity. Its inward-to-the-exterior normal coincides with $\nu_0$ by the sign just checked. Join this exterior to the actual cap. With the convention for second forms used on both pieces fixed alike, the induced metric, $H$, tangential trace and normal connection agree, so their (1.7) holds with equality for the normal identification without a boost. The glued three-manifold is spin, each piece is vacuum, and their decay and density assumptions hold since the end is exactly Euclidean and time symmetric. The ADM mass is zero. Their theorem gives a piecewise Minkowski realization, agreeing with the specified exterior up to an ambient isometry by the fundamental theorem of hypersurfaces. This already gives the flat interior and the boundary position. The direct argument above explains the equality case in the same boundary problem used for the coefficient comparison. It does not invoke a separate positive mass theorem.

## 7. Closed-domain stability from the bounded side alone

We need the following elementary one-sided stability fact. If smooth cap data converge smoothly up to the boundary to a spacelike Minkowski graph as in §6, the closed domains $D^+(B)$ in their original maximal developments are compact for all sufficiently close members. No convergence on a fixed exterior collar is required.

Use the spatial marking of the limiting graph and its extension, written as time $t=f(x)$. In Minkowski space $\tau=t-f(x)$ is temporal and all the $\tau$ slices are uniformly spacelike. Coordinate lines are timelike. Extend the spatial marking of each actual cap slightly past the closed ball by a collar, separately for each member. On the cap the original data are close to the Minkowski graph data through any fixed finite number of derivatives, say ten. By smoothness on a possibly shrinking outer collar the difference remains small to that order there. One may require that the supremum error on the enlarged set is at most twice the error on the cap plus a number tending to zero.

Extend this difference smoothly with support in a fixed ball, retaining uniform smallness through a sufficiently high fixed order, and leaving it unchanged on an open neighborhood of the closed cap. For instance use the smooth half-space extension operator of Seeley in boundary coordinates on the enlarged ball and fixed cutoffs. Its estimates at each finite order are uniform here, since the parallel collars serving as extension boundaries have charts with uniformly bounded derivatives and inverses on fixed widths. Only values on the inner side are used for extension. Equivalently a finite reflection matching ten derivatives suffices at the finite energy stage, with smooth propagation on the unchanged domain. We have **not** extended the constraints in this operation.

Solve the reduced vacuum wave equations in wave-map gauge relative to the Minkowski background in these coordinates, with the background initial lapse and shift and the initial gauge equations determining the remaining first time derivatives. The background is smooth, uniformly hyperbolic and standard outside a compact set. On any fixed slab $|\tau|<A$ the extended data produce a solution uniformly close to the background for sufficiently close members, by finite-time quasilinear hyperbolic stability about the smooth solution. In detail the compactly supported initial differences are small in $H^8\times H^7$, the gauge initial values use at most the indicated first derivatives, and one can cover the finite background time interval by the local existence steps with a fixed hyperbolicity margin. No smallness at infinitely many orders is used. The slab with the resulting metric is globally hyperbolic with $\tau$ Cauchy by uniform spatial speed bounds and uniform spacelikeness. The vacuum constraints and gauge propagate on the open domain of the unchanged data neighborhood. That domain is a smooth vacuum Cauchy development of the open data there.

There is a uniform $v>0$ such that every spatial coordinate speed smaller than $v$ in $\tau$ is timelike in the slab. Choose $A$ once so large that at times $\tau\ge A/2$ every point has a timelike predecessor outside the closed starting ball, using a straight line of speed below $v$ or the vertical line. This is possible first with a fixed cone margin on the background, then with a smaller common margin on the perturbed metrics. At any positive time points of the closed dependence domain project inside the ball since the vertical lines are timelike. Thus the closed domain in this slab is compact and contained in the open vacuum development just obtained.

For precision about returning to the maximal development, the open domain of any open subset $U$ of a Cauchy surface in a maximal globally hyperbolic vacuum development is itself the maximal development of the open data. The gluing argument is recalled in MaximalGraphRestart.md §4. Potential distinct limit points of the common future piece in the two developments are excluded by taking the compact shadow on $U$ of a slightly later point in the development of $U$. That shadow contains all initial strict predecessors of the full-space limit, hence by closure and spacelike variation all its causal shadow. This puts it already in the common domain. The past argument is identical. The common Cauchy piece is past saturated down to its initial surface in the future direction, since an earlier exit would contradict its own Cauchy property. This also gives the Cauchy property on the glued space. It follows that the auxiliary vacuum domain embeds in the original development and shadows agree there.

Finally a future timelike path from the base to a point of the original $D^+(B)$ stays in $D^+(B)$ above the base. Write $W_i$ for the image of the auxiliary open domain and $K_i$ for the image of its compact closed-ball dependence domain. Then $W_i\cap D^+_M(B)\subset K_i$. Indeed a future-side point in $W_i$ outside $K_i$ has a past causal curve in that same open development to the unchanged initial neighborhood outside $B$, by the shadow characterization there. Its image contradicts membership in $D^+_M(B)$. Thus the path while in $W_i$ stays in $K_i$. It cannot have a first exit from the open domain. This proves compactness in the original development by closedness. In particular it applies to the single exactly flat cap, finishing Theorem 2.

## 8. The finite test by contradiction

If Theorem 1 failed, choose counterexamples for $b_i\to\infty$, $\epsilon_i\downarrow0$, with caps tending smoothly to a cap in the prescribed compact set. All their closed domains are noncompact and none of their indicated cuts is strictly future trapped. The entrance values $q_0,\omega_0,z_0$ converge smoothly, since the strict inward sign survives and the normalization uses the smooth cap data.

On each fixed interval $[0,b_*]$ the shear endomorphisms go to zero in $L^2_s C^2_x$, hence also $L^1_s C^2_x$. By the first equation of (5), $q_i(s)$ converge uniformly in $C^2$ to the constant limiting $q_0$, with uniform inverse bounds. This follows by the integral equation and Gronwall, differentiating in the angular coordinates or using the $C^2$ product norm. Then $\alpha_i$ tend to zero in $L^1_s C^2_x$. The second and third transport equations in (5) give convergence uniformly in $s$ in $C^1_x$ for $\omega_i$ and in $C^0_x$ for $z_i$ to (8). In particular (7) passes to this formal limit at every finite $s$ by local frame tests. There is no need to pass the interior spinors or a later filling to a limit.

There is a point about evaluating (6) on variable cuts. Smallness in (1) alone does **not** bound the values of $D_i$ on the graphs of a predetermined nonconstant $u$.

Here is a reparametrization which resolves that issue without taking a supremum of shear in time. Suppose $m$ in §5 is positive somewhere. Choose a fixed strict cut $u$ by the modified equation after (9) with range in a compact subinterval of $(0,b_*)$, choosing the finite $b_*$ sufficiently large. On $[0,b_*]$ choose a smooth nonnegative majorant $\beta_i(s)$ of $2\sup_x|D_i(s,x)|_{\mathrm{op},q_i}$ with integral tending to zero. This is possible by uniform metric comparison, the $L^1_s C^0_x$ estimate and smooth approximation of a continuous function. Define
$$
 \tau_i(s)=\int_0^s \exp\left(\int_0^t\beta_i(\ell)\,d\ell\right)\,dt,
 \qquad \psi_i=\tau_i^{-1},\qquad u_i=\psi_i(u).
$$
On the required interval $\psi_i$ tends to the identity in $C^1$ and satisfies
$$
                       \psi_i''=-\beta_i(\psi_i)(\psi_i')^2 .    \tag{12}
$$
In (6) for $u_i$ the Laplacian is $\psi_i'\Delta_{q_i}u+\psi_i''|du|_{q_i}^2$, all metrics evaluated at $s=u_i(x)$ after taking the angular derivatives. The second term of this expression absorbs **every positive contribution** from $-2q_i(D_i\,\mathrm{grad}_{q_i}u_i,\mathrm{grad}_{q_i}u_i)$ by (12). The term with $-\alpha_i$ is nonpositive. The remaining upper bound converges uniformly to the strict expression in §5 because only $C^1$ convergence of $\psi_i$ and the uniform transport estimates are needed there. Thus the $u_i$ are strictly trapped cuts for large $i$, a contradiction.

The only remaining alternative from §§5–6 is the flat limiting cap. Section 7 then contradicts noncompactness for the approximating caps. This proves Theorem 1.

## 9. Consequences and limits

* For a smooth achronal shrinking cone based on a single cap available through the required $s=b$, if $D^+(B)$ is noncompact and the cone has no strict trapped cut, some finite block has the positive cost in Theorem 1. If arbitrarily late cuts bound caps in a common compact class after normalization, the same statement applies starting at **each** such cut for which noncompactness and a further sheet of length $b$ persist. In particular on every infinite sequence of disjoint such blocks the **sum of the individual restarted costs** $\sum_j\int_0^b\|D_j(t)\|_{C^2(S)}^2\,dt$ diverges. Here each $D_j$ uses its own starting cut, marking and logarithmic parameter. For constant-$s$ restarts with uniformly comparable angular norms and markings this implies divergence also in the common foliation. A nonconstant start $s=u_j(x)$ replaces $D(s,x)$ by $D(t+u_j(x),x)$ even before a change of marking. Its angular derivatives contain time derivatives, through $\partial_s^2D$, uncontrolled by (1). No common-foliation divergence is inferred in that case. This is a quantitative alternative about shear on an incoming sheet. It is not the assertion that small radiation in the initial data alone forces collapse.
* In particular a smooth homothetic past cone with homothety tangent to its generators and inducing strict contraction on the cuts has zero normalized shear. If it is available to unbounded logarithmic contraction, Theorem 2 applies without any causal assumption on that vector field in the interior. In fact a homothety also shifts cuts by a similarity preserving the normalized boundary data. For a homothety with Lie derivative $-2\mathbf g$, its restriction is exactly $L$ by the trace. Then $z$ in (5) is constant along the flow, so (8) gives $m=0$ and the cap must be flat. One cannot drop the generator condition for a twisted homothety.
* The area normalization is geometric, and no time derivatives of shear or estimates of its values along variable graphs are assumed. Replacing (12) by convergence of shear on a variable graph from a time-integral bound would be unjustified. Replacing the strict cut by a uniform-parameter cut would also miss (9) when $m$ vanishes somewhere.
* The hypotheses isolate a mechanism at the boundary of a compact past. A general compact-trace terminal past may have creases, generator endpoints, persistent shear on all scales, or no precompact family of normalized caps. The argument gives no unconditional control of those alternatives and does not settle generic completeness of future null infinity.

## 10. A nonflat one-ended witness and its terminal-trace check

Use the smooth scalar-flat caps of ExteriorAffine.md §6 on $\mathbb R^3$, with $k=0$ and observed mass $M>0$. The Schwarzschild region runs all the way from the observed end through the bifurcation sphere and a collar on its other side. In Kruskal null coordinates
$$
      U=\mathcal T-\mathcal X,\quad V=\mathcal T+\mathcal X,\qquad
                UV=(1-r/(2M))e^{r/(2M)}
$$
the initial matching region contains $\mathcal T=0,\ \mathcal X>-a$ for some $a>0$. Both $U,V$ are nondecreasing on future causal paths. Take a positive label $b_0$ with $b_0^{-1}<a$, and let $S$ be the right initial sphere $\mathcal X=b_0$, of areal radius $R>2M$. The compact side $B$ is the rest of the initial manifold up to this sphere.

The entire incoming sheet
$$
                V=b_0,\qquad -b_0\le U<1/b_0
$$
is in the matched open domain. Indeed the initial shadow of any such point has $-U\le\mathcal X\le b_0$, inside the matching, and the open data lemma embeds the relevant Kruskal region. The shadow and achronality checks are in the original development. A causal path to any such point from the initial slice or a later point stays in the matched domain down to the initial slice by past saturation. The shadow lies in $B$ and equality of $V$ along any such causal path forces a single incoming generator. Thus the sheet stays smooth embedded achronal down to $r\downarrow0$. Its curvature scalar $\mathbf R_{abcd}\mathbf R^{abcd}=48M^2/r^6$ diverges there, so $D^+(B)$ is noncompact in the development.

Here $s=\log(R/r)$, $D=\omega=0$ and $q=R^2\gamma_{\mathbb S^2}$. Initially $L=(R/\sqrt{1-2M/R})(T-\nu)$, so $z_0=(1-2M/R)/R^2$ and $m=K_q-z_0=2M/R^3$. By (5),
$$
        z(s)=R^{-2}-(2M/R^3)e^s,\qquad
        y(s)=r^{-2}(1-2M/r).
$$
The strict trapped cuts are present for every $s>\log(R/(2M))$. This tests the sign, the coefficient multiplying the growing mass term, the unbounded logarithmic domain and the one-ended filling. A singleton compact class of these cap data already exhibits the noncompact alternative with zero shear. Euclidean balls in flat data instead have $m=0$ and compact dependence.

**Why this specific ball is not the trace of one terminal past.** Choose $1/a<b'<b_0$ and $1/b'<a'<a$. Take two initial points at $\mathcal X=b'$ and $\mathcal X=-a'$ inside $B$. Every future causal path from the first stays in the matched region for its entire extent in the original development. To check a proposed first exit, while inside one has $V\ge b'$, $U<1/V\le1/b'<a$ when $U\ge0$, and $U\ge-b'$. If $V$ escapes to infinity at this exit, the points have incoming initial predecessors at $\mathcal X=V$ escaping to infinity, impossible for a path approaching an event by compactness of the shadow of a compact final segment. If $UV\to1$ the curvature diverges, also impossible. Otherwise a subsequence has a limit inside a compact Kruskal coordinate region away from $r=0$ with $U<a$, in the open domain by the same initial-shadow check. This excludes an exit. The two points therefore have no common future even in the full spacetime. Such a future would be in that matched region, and past saturation would force $U\ge a'$ and $V\ge b'$, contradicting $UV<1$. An indecomposable chronological past is directed to the future within itself. In particular two initial points in the past of a single timelike curve have a common future. Thus this ball tests Theorems 1 and 2 and cannot be used as a single terminal trace for A34.
