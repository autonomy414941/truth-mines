# Strict decrease of both expansions by exact vacuum perturbations

**Paper proof.** This addresses the persistence and perturbation issue in [Chruściel–Galloway, *Outer trapped surfaces are dense near MOTSs*, pp. 3–4, Theorem 1.2 and footnote 1](https://arxiv.org/abs/1308.6057). Their local perturbation theorem assumes absence of local Killing initial data (KIDs) near the surface. Here we work with smooth one-ended data on $\mathbb R^3$, allow the asymptotic charges to change, and obtain simultaneous strict improvement on **any** one fixed surface, including at data with KIDs. We give up localization in a prescribed neighborhood. The proof uses a quadratic direction of the constraint equations. Linear perturbation theory alone would require ruling out more adjoint solutions.

[Lee–Lesourd–Unger, Theorem 1.1 and Remark 1.2](https://arxiv.org/abs/2112.12017) already allow a prescribed smaller expansion on a compact boundary, including for vacuum data and without the KID restriction. Our surface is in the interior. We retain smooth vacuum data **through** it on the whole manifold, control both future expansions simultaneously, and work in the smooth weighted topology. For multiphase high-frequency solutions including oscillatory vacuum constraint data see [Touati](https://arxiv.org/abs/2402.17530). Our realization on the slice starts at arbitrary vacuum data. It uses vanishing amplitudes, with a strong limit for the scaled expansion change and convergence of the data in every prescribed weighted seminorm.

## 1. Statement

Use the smooth asymptotically flat vacuum data space $\mathcal D_\lambda$, $1/2<\lambda\le1$, of GenericVacuum.md §1. Thus each coordinate derivative of order $j$ of $(g-I,k)$ is $O(\langle x\rangle^{-\lambda-j})$, $O(\langle x\rangle^{-1-\lambda-j})$, respectively, with the corresponding weighted supremum topology of all orders. We use future normal $T$, $k=-\frac12\mathcal L_Tg$ and the vacuum constraints
$$
 \Phi(d)=(R_g+\tau^2-|k|^2,\ \mathrm{div}_g k-d_{\mathrm{ext}}\tau)=0,\qquad
 d=(g,k),\quad \tau=\mathrm{tr}_g k,
$$
where $d_{\mathrm{ext}}$ denotes exterior differentiation. Let $S$ be any smooth closed connected embedded two-surface, $\Omega$ the bounded component of its complement and $\nu$ the unit normal pointing out of $\Omega$. Write $H=\mathrm{div}_S\nu$. The expansions in the null normals $T\pm\nu$ are
$$
             \theta_\pm(d)=-\mathrm{tr}_S k\ \pm H . \tag{1}
$$

**Theorem 1.** For every $d\in\mathcal D_\lambda$ there are smooth vacuum data $d_j\to d$ in $\mathcal D_\lambda$ such that on the **same marked surface** $S$
$$
       \theta_+(d_j)<\theta_+(d),\qquad
       \theta_-(d_j)<\theta_-(d) \qquad\text{everywhere}. \tag{2}
$$
The differences converge to zero even in the seminorms of weights $1,2$ for the two fields. There is no sign, stability, symmetry, curvature, topology of $S$, or KID condition. In particular every weakly future trapped surface becomes strictly future trapped. Every marginally outer trapped surface (MOTS) becomes strictly outer trapped, with no sign required on the other expansion. Time reversal gives simultaneous increase.

**Theorem 2.** In the relative space of data containing an outward MOTS there is a relatively open dense subset whose developments are future null geodesically incomplete. In fact the subset can be taken open in the ambient space, with a strictly outer trapped surface and a stable MOTS on the slice. Every ambient residual property holds residually in the relative space. The same open dense incompleteness and restriction of residual properties hold with any of the following definitions of the relative space.

* Data containing a weakly future trapped surface.
* Data admitting an outward MOTS on a smooth spacelike Cauchy slice equal to the initial one off a compact set.
* Data with some closed acausal weakly future trapped surface in the maximal development.

Here and below existence only requires one connected surface. For the last case one can also require the surface to lie strictly to the future of the initial slice. For weak trapping the open dense assertion uses a strictly future trapped surface. Null geodesic incompleteness in these statements is compatible with complete future null infinity.

**Dependencies and applications.** The proofs use GenericVacuum.md §§1–3, with §3 needed only to compare slices. As applications of Theorem 2 one may restrict the geodesic generic condition in GenericVacuum.md and the initial-slice nondegeneracy and shear conclusions in StrictTrapping.md to these relative spaces.

## 2. Exact directions, and a cone of effective sources

Set $P=D\Phi_d$ and $B=D(\theta_+,\theta_-)_d$, with $S$ fixed. We use the actual linear right inverse $\mathcal R$ of $P$ constructed in GenericVacuum.md §2. Briefly, solve the elliptic system obtained by putting a scalar metric change and a trace-modified symmetrized gradient into $P$, augmenting by finitely many compact columns. Absence of **decaying** KIDs on the end gives the requisite surjectivity there. In the little weighted Hölder spaces defined in that section, for $1/2<\delta<\lambda$, $0<\gamma<1$, the same inverse works for every integer $j\ge0$,
$$
 \mathcal R: E_j=c^{j,\gamma}_{2+\delta}\longrightarrow
            X_j=c^{j+2,\gamma}_\delta\oplus c^{j+1,\gamma}_{1+\delta}.
$$
Bundles in $E_j$ are the scalar and covector bundles, and those in $X_j$ are spatial symmetric two-tensors. In particular $B\mathcal R$ is bounded from $E_0$ to $C(S)^2$. We also use the nonlinear correction from that section, with an explicit smallness estimate in §6 below.

For each compactly supported smooth real $b$ in a small coordinate ball in $\Omega$, each smooth real phase $\phi$ with $d_{\mathrm{ext}}\phi\ne0$ there, and $\epsilon=\pm1$, take the profile
$$
       F_i=b^2(1,\epsilon n/2),\qquad
       n=\frac{d_{\mathrm{ext}}\phi}{|d_{\mathrm{ext}}\phi|_g}. \tag{3}
$$
Shrink the balls to allow smooth orthonormal frames transverse to $n$. Let $F$ run over finite sums including zero. Consider the convex cone in $C(S)^2$
$$
  \mathcal C=\{ B[(I-\mathcal R P)w+\mathcal R F]:
                         w\ \text{a compact smooth pair},\ F\ \text{as above}\}. \tag{4}
$$
Here $w$ may be supported anywhere on the slice. We prove that $\mathcal C$ intersects the open strictly negative quadrant. We then realize each member of (4) as a scaled limit of expansion changes in exact data. The profiles in (3) are produced by vacuum waves, with no matter field or change of equations.

## 3. Separation would give a causal KID on the entire interior

Suppose the intersection is empty. By separation from an open convex set and homogeneity there would be a nonzero pair of nonnegative Radon measures $\mu=(\mu_+,\mu_-)$ on $S$ annihilating the linear part in (4) and nonnegative on $\mathcal C$. The continuous functional
$$
   U(f)=\langle\mu,B\mathcal R f\rangle,\qquad f\in E_0,
$$
then satisfies $P^*U=B^*\mu$ as distributions on the slice, using the background volume and metric identifications.

Off $S$, $U=(N,Y)$ is a smooth KID and is zero on the exterior. Indeed the finite-type equations, weighted test bound on large annuli and integration back along rays in GenericVacuum.md §2.1 apply on that end alone. First-order uniqueness propagates the vanishing over the connected exterior. On $\Omega$ the KID extends smoothly up to $S$ by transport of $(N,Y,DN,DY)$ from a parallel surface along the normal collar, with smooth coefficients up to the edge. There is no further distribution on $S$. Subtract this smooth interior field times $\mathbf1_\Omega$. Its adjoint image, like $B^*\mu$, has normal order at most one on metric tests and zero on second form tests. For the remaining distribution on $S$, let $r,q$ be its scalar and vector normal orders, respectively, counting an absent component as $-\infty$. If $q\ge r$ and the vector part is present, its second form adjoint image has order $q+1$ by injectivity of the trace-reversed symmetric gradient symbol on a conormal. If $r>q$ the metric part has order $r+2$ by the nonzero scalar adjoint symbol $\xi\otimes\xi-|\xi|^2g$. These contradictions apply also to distributional tangential coefficients by smooth left inverses of the symbols. For a unit conormal $\xi$, the trace of $-\mathrm{sym}(\xi\otimes v)+(\xi\cdot v)g$ recovers $2\xi\cdot v$, and contraction with $\xi$ recovers the orthogonal part of $-v/2$. The scalar symbol has trace $-2$. These inverses use no tangential derivatives.

Thus for every compact smooth pair $(h,p)$
$$
    \int_\Omega (N,Y)\cdot P(h,p)\,dV_g
       =\langle\mu,B(h,p)\rangle . \tag{5}
$$
Test first with $h=0$ and free $p$ at $S$, then with $p=0$ and $h=0$ in value at $S$ but arbitrary normal derivative. The boundary terms on the left in these two tests are
$$
  Y^A p_{\nu A}-Y_\nu\mathrm{tr}_S p,\qquad
                  -N\mathrm{tr}_S D_\nu h
$$
integrated against $dA_g$. They follow from the divergence and the twice differentiated terms $D^iD^jh_{ij}-\Delta\mathrm{tr}_g h$. On the right the corresponding terms in the two rows are $-\mathrm{tr}_S p$ and $\pm\frac12\mathrm{tr}_S D_\nu h$. Thus the measures have smooth densities, denoted by the same letters, and
$$
   Y^\top=0,\qquad Y_\nu=\mu_++\mu_-,\qquad
                 N=(\mu_--\mu_+)/2\qquad\text{on }S. \tag{6}
$$

**Shortcut for the outward row alone.** Separate only in $C(S)$ for $\theta_+$ and set $\mu_-=0$. It suffices to take scalar profiles $(b^2,0)$, obtained by averaging opposite signs in (3). They force $N\ge0$ throughout $\Omega$, whereas (6) gives $N=-\mu_+/2$ on $S$. Thus the separating functional vanishes. This proof of the one-sided version requires neither the stationary cylinder argument nor directional separation of momentum.

For the simultaneous result, nonnegativity on every (3) implies $N\ge|Y|/2$ on $\Omega$ by localization and the free choice of the phase differential at a point. The inequality extends to the boundary. Hence $\mu_+=0$ and $\mu_-=2N$. With physical shift $Z=-Y/2$ we obtain
$$
   |Z|\le N,\qquad Z|_S=-N\nu . \tag{7}
$$
The vacuum adjoint equations with this normalization are
$$
 \mathcal L_Z g=2Nk,\qquad
 D^2 N = N(\mathrm{Ric}_g+\tau k-2k\circ k)+\mathcal L_Z k. \tag{8}
$$
For the first, the $p$ coefficient is $2N(\tau g-k)-\mathrm{sym}\,DY+(\mathrm{div}Y)g$, with averaged symmetrization. For the second one can use the vacuum KID equations of [Beig–Chruściel, §2, (2.6), (2.13)](https://arxiv.org/abs/gr-qc/9604040) with their second form $-k$. Equivalently, insert the first identity and the constraints into the metric adjoint and undo trace reversal.

In fact $N>0$ on $\overline\Omega$. An interior zero forces the full first jet of $(N,Z)$ to vanish by (7) and nonnegativity, contradicting nontriviality and finite-type uniqueness. At a boundary zero the values and first tangential derivatives vanish by (6)–(7), and $DZ=0$ by the first equation of (8).

To check the remaining normal derivative, test (5) with $h=ug,p=0$. In dimension three
$$
 P(ug,0)=\left(-2\Delta u+R_g u,\ \tfrac12(k+\tau g)(Du,\cdot)\right),
 \quad B_\pm(ug,0)=u\,\mathrm{tr}_S k\pm(\nu u-uH/2).
$$
Indeed $\delta R=-2\Delta u-R_g u$, and $\delta\Gamma^a_{bc}=(u_b\delta^a_c+u_c\delta^a_b-u^a g_{bc})/2$ gives the momentum identity after using the constraints. The surface formula follows from the conformal transformation of $H$. Integrate by parts and take $\nu u=0$ on $S$. The boundary value coefficient on the left is
$$
                 2D_\nu N+\tfrac12(k+\tau g)(\nu,Y).
$$
The right side has coefficient $(\mu_++\mu_-)\mathrm{tr}_S k$. At the zero, $Y=\mu_+=\mu_-=0$, hence $D_\nu N=0$. Transport in the collar and then the interior would again give the identically zero solution. This proves strict positivity including the boundary.

## 4. A stationary compact interior with a pure exit boundary is impossible

We isolate the global step. Consider a connected precompact spatial domain with smooth nonempty boundary and smooth stationary metric on its closed cylinder
$$
       G=-N^2dt^2+g_{ij}(dx^i+Z^i dt)(dx^j+Z^j dt),\qquad N>0 .
$$
Suppose $Z=-N\nu$ on the entire boundary. The open cylinder $M=\mathbb R\times\Omega$ cannot satisfy timelike convergence $\mathrm{Ric}_G(V,V)\ge0$ on timelike vectors. No strict timelikeness assumption on $\partial_t$ in the interior is needed.

First, $t$ is temporal, with time orientation of increasing $t$. Every future causal velocity with time speed one has spatial part $-Z+Ne$, $|e|_g\le1$. At the edge its outward normal component is nonnegative, strictly positive for timelike velocities. In an inner collar, writing $r$ for distance to the edge, one has
$$
                 \frac{dr}{dt}\le C r . \tag{9}
$$
Indeed the maximum over the allowed velocities is $-dr(Z)+N$, smooth and zero at the edge. A causal curve ending at a given interior point in a bounded time interval must therefore stay uniformly away from the edge, integrating (9) backwards from the endpoint or from its first exit from the collar. Diamonds are compact. More explicitly, connecting curves have uniformly bounded spatial speeds, with images in a compact subcylinder, so their uniform limits are causal and give closedness of the diamonds. Temporal causality gives strong causality. Thus $M$ is globally hyperbolic. It is timelike geodesically incomplete, by continuing a transverse timelike geodesic a short way back from the edge in a smooth local metric extension. It reaches the missing edge in finite proper time.

We now construct a **complete timelike line in the open cylinder**. Fix an interior event at time zero. Follow $dx/dt=-Z$ backwards to time $-j$ for each integer $j>0$. The backwards spatial field $Z$ is strictly inward at the boundary, so it remains inside for every such interval. This timelike path has length at least $cj$, $c=\min N>0$. By global hyperbolicity there is a maximizing unit timelike geodesic $\eta_j:[0,L_j]\to M$ between these endpoints, with $L_j\ge cj$. For
$$
          f_j(s)=(t\circ\eta_j)'(s),\qquad \int_0^{L_j}f_j\,ds=j ,
$$
extend by zero and use the weak $(1,1)$ inequality for the centered Hardy–Littlewood maximal operator on the line. There is $s_j\in [L_j/3,2L_j/3]$ with maximal function at most $A$ independent of $j$, by taking $A$ larger than three times the weak bound divided by $c$. Translate the stationary time so $t(\eta_j(s_j))=0$. Then on the translated segments
$$
   |t(\eta_j(s_j+\sigma))|\le 2A|\sigma|,\qquad f_j(s_j)\le A. \tag{10}
$$
This centering controls **all** bounded proper-time windows, not just the velocity at the center.

For the slice unit normal $T=N^{-1}(\partial_t-Z)$ and a unit timelike geodesic with velocity $v$, the energy $E=-G(T,v)=N\,dt/ds$ satisfies $|dE/ds|\le C E^2$. This follows by differentiating and using the bounded components of $\nabla T$ on the stationary closed cylinder and $|v|$ in a positive frame bounded by a constant times $E$. Hence $|d\log E/dt|\le C'$. From (10) we get uniform velocity bounds on every fixed proper-time window. The geodesic equation, compactness of the closed spatial domain and diagonal extraction yield a unit timelike geodesic on all of $\mathbb R$ with values in the closed cylinder. One may smoothly extend the coefficients locally at the edge for this argument. The uniform velocity bounds bound coordinate accelerations on each such window. Thus convergence is $C^1_{\mathrm{loc}}$, preserving $G(v,v)=-1$ and $E\ge1$ and excluding a null limit. A finite-parameter contact with the edge would have strictly positive outward velocity, contradicting containment on both sides of the parameter. Thus the whole limit is in $M$. Continuity of Lorentzian distance on $M$ and maximality of every approximating subsegment prove that every closed subsegment maximizes.

The globally hyperbolic case of the Lorentzian splitting theorem (Galloway, J. Differential Geom. 29, 373–387, 1989) now gives the contradiction. For a precise statement see [Braun–Gigli–McCann–Ohanyan–Sämann, Theorem 1 and its historical discussion](https://arxiv.org/abs/2410.12632). Timelike convergence, global hyperbolicity and a complete timelike line give a metric product of real time with a complete Riemannian manifold. This product is timelike geodesically complete. The ambient completeness alternative in the splitting theorem is unnecessary here.

Apply this result to (7)–(8). The stationary cylinder has second form $k$ by the first equation of (8), and the second is the stationary vacuum evolution equation. Together with the constraints these imply $\mathrm{Ric}_G=0$ by the lapse-shift decomposition, equivalently the transversal Killing development of Beig–Chruściel §2. This is impossible. The separation assumed in §3 fails, proving that some element of (4) is strictly negative in both rows.

## 5. Vacuum realization of the profiles to quadratic order

Write $Q(v,v)=\frac12D^2\Phi_d[v,v]$. Fix a finite sum $F$ in (4). We construct compact smooth real pairs $v_\omega,u_\omega$ supported in a fixed compact subset of $\Omega$ for arbitrarily large $\omega$. For any prescribed integer $L$ we will have
$$
 \begin{split}
       P v_\omega&=O(\omega^{-L})\quad\text{in }E_0,\\
       P u_\omega+Q(v_\omega,v_\omega)&=-F+O(\omega^{-1+\gamma})
                                                    \quad\text{in }E_0,\\
       \|v_\omega\|_{X_j}&=O_j(\omega^{j+1+\gamma}),\qquad
       \|u_\omega\|_{X_j}=O_j(\omega^{j+\gamma}).
 \end{split} \tag{11}
$$
The constants may depend on $L$ and the finite family. We work on the slice only.

### 5.1. One leading wave and linear corrections

For (3) write $s=|d_{\mathrm{ext}}\phi|$, and choose real orthonormal smooth polarizations $H_1,H_2$ in the two-dimensional bundle of symmetric trace-free tensors transverse to $n$. Put
$$
 \begin{split}
 A&=\frac b{\sqrt2}(H_1\cos(\omega\phi)+H_2\sin(\omega\phi)),\\
 C&=\frac b{\sqrt2}(H_1\sin(\omega\phi)-H_2\cos(\omega\phi)),\\
               h&=\frac{2}{\omega s} C,\qquad p=\epsilon A.
 \end{split} \tag{12}
$$
Thus $|A|^2=|C|^2=b^2/2$ and $A:C=0$ pointwise, not just on average.

For complex amplitudes $(a,q)$ of $(\omega^{-1}a,q)e^{i\omega\phi}$ the coefficient in $P$ at order $\omega$ is
$$
 \mathscr P_\xi(a,q)=
  \left(|\xi|^2\mathrm{tr}\,a-a(\xi^\sharp,\xi^\sharp),\
           i(q(\xi^\sharp,\cdot)-\xi\,\mathrm{tr}\,q)\right),
                    \qquad \xi=d_{\mathrm{ext}}\phi . \tag{13}
$$
All terms from a first metric derivative in the momentum row or an undifferentiated $p$ in the scalar row are lower order in this scaling. The symbol is surjective with smooth right inverse for $\xi\ne0$. In a frame along $\xi$ use the transverse trace of $a$, the mixed entries of $q$ and its transverse trace. Equivalently take the adjoint times the inverse of symbol times adjoint. The leading wave (12) kills (13). Successively add real parts of
$$
                   (\omega^{-1-j}a_j,\omega^{-j}q_j)e^{i\omega\phi}
                         \qquad (j=1,2,\ldots)
$$
to kill the coefficient of $\omega^{1-j}$ in the residual, using (13) each time. For $j\ge2$ this cancels the sum of the order-zero operator on amplitude $j-1$ and the order-minus-one operator on amplitude $j-2$, where orders refer to powers after taking out the exponential and the metric scaling. All amplitudes remain smooth and supported in the original compact support. The operator is differential of the stated orders, so after $J$ steps the residual is a finite sum of terms of order at most $\omega^{-J}$ in supremum norm, costing at most $\omega^\gamma$ more in the Hölder norm. Take $J>L+1$ and sum the corrected waves to obtain $v_\omega$.

### 5.2. The diagonal quadratic computation

Use Riemannian normal coordinates at a point with last covector $n=dz$. Thus $\partial_A\phi=0$ there and terms such as $h\,\partial_A\partial_B h$ are $O(\omega^{-1})$. In the terms of order one at quadratic degree, spatial derivatives act only in the $z$ direction and only on the fast factor. Background derivatives and connections contribute lower orders. In the scalar curvature the only leading terms are of types $hD^2h$ and $(Dh)^2$. In the algebraic part only the $p^2$ terms remain. In the momentum the leading terms are $hDp$ and $(Dh)p$. All linear corrections in §5.1 change these quadratic expressions by $O(\omega^{-1})$ in supremum norm with an extra cost $\omega^\gamma$ in the Hölder norm.

To calculate the curvature terms use $dz^2+\gamma_{AB}(z)dx^Adx^B$ with $\gamma=I+h$ frozen to its transverse wave. Here temporarily $\gamma$ denotes a matrix. For $B_0=\gamma'/2$, $H_0=\mathrm{tr}_\gamma B_0$ one has
$$
 R=-2H_0'-H_0^2-|B_0|_\gamma^2.
$$
For trace-free $h$, the coefficient quadratic in $h$ is therefore
$$
              h:h''+\tfrac34|h'|^2.
$$
The fast derivatives of (12) are $h'=2A$, $h''=-2\omega s C$. Thus the curvature contribution is $-4|C|^2+3|A|^2=-b^2/2$. The $p$ contribution is also $-b^2/2$.

For momentum the tangential components vanish at this order. The normal quadratic expression is
$$
             -\tfrac12 h':p+(h:p)'=-\epsilon b^2/2.
$$
Indeed the normal divergence term is $-\langle B_0,p\rangle_\gamma$ and the normal trace derivative enters negatively. The second term vanishes since $h:p=0$ holds throughout the ball by pointwise orthonormality in (12). Together these calculations give precisely $-F_i$ to leading order. The use of both polarizations eliminates self-interaction oscillations at that order.

### 5.3. Overlapping profiles

The balls need not be disjoint. Before constructing the waves multiply each successive phase by a positive constant so that the minimum size of its differential on the support exceeds twice the maximum of all previous ones. This leaves every profile unchanged. The mixed terms of order one in $Q$ are then real parts of smooth compact amplitudes times $e^{i\omega\psi}$ with $\psi=\phi_i\pm\phi_j$ and nonzero differential on a neighborhood of the common support. Use a pair $(\omega^{-2}a,\omega^{-1}q)e^{i\omega\psi}$ for each, solving (13) with the negative of that amplitude at order one. Here the canonical right inverse $\mathscr P_\xi^*(\mathscr P_\xi\mathscr P_\xi^*)^{-1}$ in (13) needs no compatibility of the transverse frames. Add their real parts to make $u_\omega$. This cancels all leading mixed terms, with error $O(\omega^{-1+\gamma})$ in $E_0$. Differentiation gives the last two bounds of (11). This proves (11), including the case of overlapping supports, without assuming an exchange between weak convergence and a boundary trace.

## 6. Exact data and return to the topology of all orders

Choose $w,F$ giving the strict inequalities in (4). Fix a desired seminorm order $m\ge0$, choose $p_0>m+12$, $L>p_0+2$, and take
$$
       a=\omega^{-p_0},\qquad
       y_\omega=a v_\omega+a^2(w+u_\omega).
$$
In the weak correction spaces $X_j$ this tends to zero at least through $j=m+2$. The smooth constraint map $y\mapsto\Phi(d+y)$ from $X_0$ near zero to $E_0$ and (11) give
$$
          \Phi(d+y_\omega)=a^2(Pw-F)+o(a^2)\quad\text{in }E_0. \tag{14}
$$
Indeed $a\omega^{-L}=o(a^2)$. The low norm of $y_\omega$ is $O(a\omega^{1+\gamma})$, so the cubic Taylor remainder divided by $a^2$ is $O(a\omega^{3+3\gamma})=o(1)$. The mixed and higher terms of the quadratic expression involving $a^2(w+u_\omega)$ obey the same smallness.

In particular the normalized error in (14) is bounded by
$$
 C\left(\omega^{p_0-L}+\omega^{-1+\gamma}+\omega^{-p_0+3+3\gamma}\right).
$$
The finite family of profiles and $w$ stay fixed even as $m$ increases. The number of correcting amplitudes and the constant may depend on $m$.

For small $y$ solve $\Phi(d+y+\mathcal R z)=0$ for $z\in E_0$ by the implicit function theorem, since $P\mathcal R=I$. The identity
$$
       0=\Phi(d+y)+
         \left(\int_0^1 D\Phi_{d+y+t\mathcal R z}\mathcal R\,dt\right)z
$$
has an operator tending to the identity in norm. Hence for the solution with $y=y_\omega$
$$
                    z=a^2(F-Pw)+o(a^2)\quad\text{in }E_0. \tag{15}
$$
The data $d_\omega=d+y_\omega+\mathcal R z$ are smooth. For precision about changing families, the implicit theorem at each $j\le m+2$ gives smallness in the corresponding norm by uniqueness at order zero. At fixed $\omega$ interior elliptic regularity and the rescaled estimates of GenericVacuum.md §2.2 give smoothness and all orders of weak weighted decay, without requiring a common implicit-function radius at infinitely many orders. Outside one fixed ball all seed terms and all finite correcting columns vanish. The flat Laplacians of the scalar and vector potentials of $\mathcal R z$ have weight at least $2+2\delta>3$, since the linear coefficient errors gain $\lambda$ and the other terms are at least quadratic. To count derivatives, $z\to0$ in $E_{m+2}$ gives potentials tending to zero in $c^{m+4,\gamma}_\delta$. The flat Laplacians tend to zero in $c^{m+2,\gamma}_{2+2\delta}$ by the exterior gain and directly on the ball. Newton potentials and scaled Schauder estimates as in that section give convergence through order $m$ at weights $1,2$ for the data differences and finiteness at every order for each fixed member. In particular these are complete data on the same manifold.

On a neighborhood of $S$ there is no $v_\omega$ or $u_\omega$. By (15) and smoothness of the surface operator on $X_0$ there,
$$
     a^{-2}(\theta(d_\omega)-\theta(d))\ \longrightarrow\
            B[(I-\mathcal R P)w+\mathcal R F]\qquad\text{in } C(S)^2 .
$$
This gives both strict signs on the whole surface for all sufficiently large $\omega$. For increasing $m$ choose one such frequency making the weight-$1,2$ seminorm of order $m$ less than $1/(m+1)$. The diagonal sequence proves Theorem 1. No claim of uniform positivity as $a\to0$ is necessary.

## 7. Relative density and causal consequences

For a strictly outer trapped $S$, the region between it and a large coordinate sphere has the strict inner and outer barriers of [Andersson–Metzger, *The area of horizons and the trapped region*, Theorems 3.1 and 4.1](https://arxiv.org/abs/0708.4252), with the second form converted to their sign. Indeed the outer sphere has $\theta_+=2/R+O(R^{-1-\lambda})$. Thus there is a smooth embedded stable MOTS homologous to the outer sphere. In particular an outward component separates the inner surface from infinity. To see the orientation, each component separates in $\mathbb R^3$. Those enclosing the connected inner surface have signed homology coefficients $\pm1$ according to whether the prescribed normal is outward or inward, and the others contribute zero. Their sum is $+1$. Strict outer trapping is open, and Theorem 1 shows that every datum with an outward MOTS belongs to the closure of this open subset of the MOTS-containing data. This proves the relative density, including when the original MOTS was degenerate. This argument asserts existence of a possibly different MOTS.

Here is the one-sided incompleteness argument. If all the outward null generators were future complete, Raychaudhuri and compactness of $S$ would bound their affine time to a focal point by $2/\min_S(-\theta_+)$ in the normalization (1). The achronal boundary $\partial J^+(\overline\Omega)$ in the maximal development consists of $\overline\Omega$ and points reached by outward null normals from $S$ before or at their cuts. Indeed $J^+(\overline\Omega)$ is closed by compactness and global hyperbolicity. A generator outside the slice must depart normally from its edge on the outward side, since an initial point in the interior, a nonnormal direction or an inward component admits a timelike shortcut from the region. A focal point before the endpoint also gives a shortcut. The boundary would therefore be compact, being closed in the union of $\overline\Omega$ and the image of a compact generator parameter set. This is impossible. The achronal boundary is an edgeless topological hypersurface, and projection along a timelike threading to the noncompact connected Cauchy slice is injective and open by invariance of domain. This proves future null geodesic incompleteness.

For weakly trapped surfaces apply Theorem 1 directly to both expansions. For a surface on a compactly changed Cauchy slice, perturb there, and transfer the original slice back as in GenericVacuum.md §3. Compact Cauchy stability needs only finitely many higher norms for each seminorm on the original marking. Outside the compact comparison the slices coincide. The same comparison transports an existing strict witness to nearby data, proving openness. A compact connected acausal spacelike surface always lies on such a slice by that section. Strict location to the future of the original slice persists by compactness and openness of the chronological future, using finitely many timelike paths. Thus the other versions of Theorem 2 follow.

Finally if $O\subset A\subset\overline O$ with $O$ ambient open, each ambient open dense set restricts to an open dense set in $A$ by first intersecting with $O$. Their countable intersection is dense there since $O$ is Baire. Apply this with the strict witnesses for $O$ and the corresponding relative space for $A$. This gives the stated restriction of ambient genericity. In particular it would be insufficient just to start with generic absence of local KIDs and pass to a limit of data containing a MOTS.

## 8. Scope and checks

* A prescribed thin support or unchanged charges would change the adjoint problem. In particular one cannot expect arbitrary compactly supported changes of flat vacuum data to produce radiation while keeping zero ADM mass. The weighted end in §2 is essential to this proof.
* If a separating annulus farther out admits no KIDs, one may also paste the perturbed data to the original data there by the local vacuum gluing theorem, as in FixedExterior.md §4. Choose the annulus outside $S$ and let the perturbation be sufficiently small for each desired order. The expansion change survives because the inner region is preserved exactly. The unrestricted statement does not require this extra hypothesis.
* The sign $-F$ in (11) matters. With our momentum normalization the extremal ratio for the wave profiles is $1/2$, and the physical shift is $-Y/2$. The two factors in §3 give a causal Killing field with an exit boundary, rather than an inequality with a free constant.
* The strict witnesses are produced from given surfaces, not from the mere existence of a singular endpoint. No statement limits the area or exterior visibility of a possible black hole. The argument neither proves a version of weak cosmic censorship nor constructs a naked singularity.
