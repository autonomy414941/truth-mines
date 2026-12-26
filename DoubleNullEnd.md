# Removing the rest-frame condition from the exterior affine test

Paper theorem. This replaces the initial comparison construction in both ExteriorAffine.md and RadiatingEnd.md by a double-null one. It uses [Dawei Shen, *Exterior stability of Minkowski spacetime with borderline decay*, arXiv:2405.00735v2, Theorem 3.3](https://arxiv.org/abs/2405.00735v2). The conclusion is still the cut-sensitive affine test in [Christodoulou, A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf). The evolution hypotheses below are not proved to be generic.

## Statement

Let smooth complete initial data on $\mathbb R^3$ satisfy the vacuum constraints. In an exterior Cartesian chart assume
$$
 g-I=O_8(|x|^{-\lambda}),\qquad k=O_7(|x|^{-1-\lambda}),\qquad \lambda>1/2, \tag{1}
$$
with an extra inverse power for each spatial derivative indicated by the subscript. In particular general $1/|x|$ metric and $1/|x|^2$ second-form terms are allowed. There is no equality with a stationary solution, parity condition, or zero momentum requirement.

In the future of the slice in its maximal globally hyperbolic vacuum development take a smooth Cauchy temporal foliation $0\le t<\infty$, with the given slice at $t=0$, lapse $n>0$, future normal $T$ and normal transport of the initial labels $x$. Assume on each compact time strip $g-I=O_5(|x|^{-\lambda})$, $k=O_4(|x|^{-1-\lambda})$, $n-1=O_5(|x|^{-\lambda})$, with strip-dependent constants. One may lower $\lambda$ in these conditions, retaining $\lambda>1/2$. Write
$$
 X_t=\{|x|\ge a(1+t)^{3/4}\},\quad
 G=\mathbf g+2 T^\flat\otimes T^\flat,\quad H(t)=\sup_{X_t}|\nabla T|_G,\quad
 B(t)=1+\|\mathbf{Rm}\|_{L^2(X_t,G)}+\|\nabla^2\mathbf{Rm}\|_{L^2(X_t,G)}
$$
where $a>0$, $\mathbf g$ is the spacetime metric, and $\nabla$ its covariant derivative. Only on $X_t$ assume eventually
$$
 b_0\le n\le b_0^{-1},\qquad H(t)\le K/t,\qquad b_0>0,\quad K<\infty. \tag{2}
$$

**Theorem.** The original development has complete future null infinity provided either

* $\int_1^\infty H(t)\,dt<\infty$, with no growth assumption on $B$, or
* $B(s)\le C s^M$ for arbitrarily large $s$ and fixed $M\ge0$, and $\limsup_{t\to\infty}(\int_1^t H)/\log t$ is sufficiently small in terms of $b_0,K,M$.

One fixed large initial coordinate ball $B_0$ and larger initial coordinate balls suffice. The affine lengths remaining on **every** incoming generator after crossing the outgoing reference boundary are at least $s^{1/16}$ for suitable choices at arbitrarily large allowed $s$, with $T-N$ normalization at the initial larger sphere. This retains the absence of any late assumption on the interior, including on a compact trapped region. Sections 2–5 of ExteriorAffine.md supply the common PDE and short-strip arguments. We verify the geometric inputs and all changes here.

## 1. Exterior initial foliation and precise estimates used

For an initial coordinate sphere let $w$ be its area radius. On the far end $w=|x|(1+O(|x|^{-\lambda}))$, the radial derivative is $1+O(|x|^{-\lambda})$ and $N(w)$ has the same asymptotic, where $N$ is the outward unit normal in the initial surface. Use these leaves in Shen §2.1, taking the inner one with $w=w_0$ sufficiently large. Lengths may be measured in units of this initial $w_0$ for the application, so the initial inner area radius is 1. The hypotheses in Definition 1.2 for $(s,q)=(1,3)$ hold. Here $s$ in that definition is a decay index, distinct from the selected late time.

We detail initial smallness for Shen §3.1.4. On every annulus of large radius $l$ rescale length by $l$. In a fixed slightly smaller annulus the rescaled data are $O(l^{-\lambda})$ close in $C^8\times C^7$ to Euclidean time-symmetric data, and $w/l$ is equally close to the unit-scale radial function. The initial null frame and the required finite jets can be evaluated **on the initial surface**. In Gaussian proper time the equations $\partial_tg=-2k$ and $\partial_t k=\mathrm{Ric}+(\operatorname{tr} k)k-2k^2$ determine the time jets. The eikonal equations for the two optical functions solve for their first time derivatives by the positive square root of the spatial norm squared. This root is uniformly away from zero in the rescaled annulus, so differentiation determines the successive time jets as well. The area radius on nearby sections is obtained by differentiating the integral of their area form in the two optical variables, which is smooth in these jets by transversality. Thus the normalized connection errors and three scaled derivatives, and normalized curvature and two scaled derivatives used in that initial norm, differ from their Minkowski values by $O(l^{-\lambda})$. This uses at most five derivatives of the spacetime fields, including the optical functions, within the indicated margin. The Minkowski errors vanish in the normalization below. In unscaled notation the connection errors are $O(l^{-1-\lambda})$, and curvature is $O(l^{-2-\lambda})$, with the same bounds under the scaled derivatives. The sphere norms in Definition 2.10 are normalized. The initial discrepancy of radius with the optical radius is zero. Taking the supremum for $w\ge w_0$ gives (3.3) of Shen for sufficiently large $w_0$.

Use $u,v$ for Shen's outgoing and incoming optical functions, so $u=-w$, $v=w$ initially. Define
$$
 L=-\nabla u,\quad \underline L=-\nabla v,\quad
 \mathbf g(L,\underline L)=-1/(2\Omega^2),\quad
 e_3=2\underline L,\quad e_4=2\Omega^2 L,\quad T_0=e_4+\tfrac14 e_3 .
$$
Both gradient fields are affinely geodesic. On the initial slice they are $N(w)(T+N)$ and $N(w)(T-N)$ respectively. We have $\mathbf g(e_3,e_4)=-2$, $T_0$ is future unit timelike, $e_4(v)=1$, $e_3(u)=\Omega^{-2}$. The region is foliated by compact spheres $S(u,v)$ with $v\ge |u|\ge w_0$. The radius $r$ is the area radius of $S(u,v)$. Write $G_0$ for the positive observer metric of $T_0$.

Theorem 3.3, (2.13)–(2.14), §3.1.3, (4.2)–(4.3), Lemma 4.2 and Proposition 4.11 of Shen give, for a fixed $0<\xi<1/10$ chosen larger than the small losses in those bounds,
$$
 r\asymp v,\qquad (2\Omega)^{\pm 2}\le C(v/|u|)^\xi,\qquad
 |\nabla e_3|_{G_0}+|\nabla e_4|_{G_0}
       \le C v^{-1}(v/|u|)^\xi. \tag{3}
$$
Indeed the lapse bound follows from the logarithmic term in $\mathcal O_\gamma$. For the angular, mixed and normal derivatives of the frame use the Ricci formulas, with the angular-trace main terms $1/r$ and $-4/r$. The three classes of connection errors have scale-invariant $L^4$ bounds together with one scaled angular derivative of at most $C r^{-1}(r/|u|)^\xi$. Proposition 4.11 upgrades them to pointwise bounds. No estimate for derivatives of an angular coordinate shift is needed. In particular
$$
 \int_{\text{one incoming ray in the exterior}}
     |\nabla_{e_3} T_0|_{G_0}\,d\ell_3
 \le C\int_{-v}^{-w_0} v^{-1}(v/|u|)^{2\xi}\,du\le C, \tag{4}
$$
where $d\ell_3=\Omega^2du$ is the parameter of $e_3$. This uniform bound along the **incoming** direction is used instead of integrating the worst pointwise bound along an outgoing generator.


## 2. The reference side stays outside the uncontrolled tube

By the initial-subset maximality argument of ExteriorAffine.md §1 we work inside the original maximal development. For $w_b>w_0$ choose the closed reference side
$$
 \mathcal S=\{u\le -w_b,\quad v\ge |u|\},\qquad C_0=\{u=-w_b\}.
$$
It is past saturated down to the initial slice by optical monotonicity. Every sphere on the incoming side has initial feet of radius $w=v$ along $\underline L$. Thus a sequence in $\mathcal S$ with $v\to\infty$ has no limit point in the full development, by compactness of initial shadows. Finite optical triangles are compact with their initial edges by the smooth foliation and the matching margin. These facts give closedness and exclude paths entering through a missing exterior edge. The outgoing generators on $C_0$ are complete and cross all positive Cauchy times. Its sections are embedded spheres. They bound the unbounded side $\mathcal S$ with its boundary, since the sheet on each finite time strip is compact, and sufficiently far normal labels cannot cross that sheet. Past containment and extension of the generator directions by a causal field as in ExteriorAffine.md §1 identify it with the future boundary from the initial ball $B_0$ bounded by $w=w_b$.

Fix the small parameter $\eta$ of ExteriorAffine.md. Its alternatives give both
$$
 \int_1^t H\le C_{\rm data}+\eta\log(2+t)
 \quad\text{and}\quad
 \int_1^{R^2} H\le\eta\log s \tag{5}
$$
at the selected scales $s,R$ there, where $R\ge s^{1/\kappa}$, $\kappa=10^{-4}/(1+M)$ and $B(s)\le R^{1/1000}$. In the finite-integral case $R$ is allowed to be arbitrarily large in comparison with $s$. We use $s^{O(\eta)}$ with precisely the data-factor convention of that proof.

In fact one can choose $w_b$ **once** so that $\mathcal S$ lies in $X$ from time zero onwards. To see this, suppose a first contact with the tube occurs, the initial cut having been taken strictly farther out. Up to this time every preceding generator segment in $\mathcal S$ is in $X$. For any affinely parametrized future null geodesic of velocity $K$,
$$
 |d\log(-\mathbf g(T,K))/dt|\le C n|\nabla T|_G .
$$
Apply this to both $L$ and $\underline L$, from the initial sphere of each ray. Their initial energies $N(w)$ are uniformly comparable to one, independently of $w_b$. By (5) and early compact-strip bounds their energies and reciprocals are bounded by $C_{\rm data}(1+t)^{C\eta}$. The constants are independent of $w_b$. On the normal line backwards from a putative contact,
$$
 du/dt=n(-\mathbf g(T,L))\ge c_{\rm data}(1+t)^{-C\eta}.
$$
Its initial label therefore has $w\ge w_b+c_{\rm data}\int_0^t(1+t')^{-C\eta}dt'$. As $w\asymp |x|$ and $1-C\eta>3/4$, this is impossible at $|x|=a(1+t)^{3/4}$ for all $t$ upon making $w_b$ large. First contact is justified on any finite strip by compactness of the sphere evolution and its separation of the unbounded side. This proves the assertion.

On the selected range $0\le t\le R^2$ the same energy argument now gives bounds $s^{O(\eta)}$ for both energies and reciprocals. To compare the entire null frame with $T$, let $b=-\mathbf g(T,T_0)$. Along each incoming $e_3$ ray the contribution from differentiating $T$ to $|d\log b|$ is at most $C n H\,dt$, and from differentiating $T_0$ it is at most $C|\nabla_{e_3} T_0|_{G_0}\,d\ell_3$. Indeed $|T_0|_G,|T|_{G_0}\le \sqrt 2 b$ and $|e_3|_G=\sqrt2 n\,dt/d\ell_3$. The initial comparison is uniform. Thus (4) and (5) imply
$$
 b\le s^{O(\eta)},\qquad \Omega+\Omega^{-1}\le s^{O(\eta)}. \tag{6}
$$
For the lapse use $2\Omega^2=(-\mathbf g(T,e_4))/(-\mathbf g(T,L))$ and the observer comparisons. The crude $v^\xi$ bound from (3) alone in place of (6) would not suffice when $R$ is superpolynomial in $s$.

Use $w'=(u+v)/2$ as auxiliary time, zero initially. On future causal directions in $\mathcal S$ in the selected range we have
$$
 s^{-O(\eta)}\le dw'/dt\le s^{O(\eta)},\qquad
 |V|_{G_0}\le s^{O(\eta)}dw'(V). \tag{7}
$$
Indeed write $V=a_4 e_4+a_3 e_3+V_\perp$, where $a_i\ge0$ and $|V_\perp|^2\le4a_3 a_4$. Then $2dw'(V)=a_4+a_3/\Omega^2$. Use (6) and the lapse bounds. As before on the selected range $|x|\ge c t s^{-O(\eta)}$ throughout $\mathcal S$, by the normal line estimate for $u$.

## 3. Initial incoming test sphere and the comparison cut

Set $V_R=2R+w_b$, and use the initial coordinate ball $B$ bounded by $w=V_R$. All its incoming null normals meet $C_0$ on $S_R=S(-w_b,V_R)$, at $w'=R$. The affine velocity normalized on the initial slice is $e_3/(2N(w)_{\rm initial})$, with both conversion factors uniformly bounded. Use $e_3$ at the cut for the subsequent local analysis, converting back with this bounded factor. By the foliation there are no crossovers or focal points before or at the cut. Past containment and monotonicity of $v$ imply that the incoming sheet is actually on the dependence boundary up to the cut. A timelike path from the initial exterior would have to increase $v$ strictly. Every label of $S_R$ belongs to the sheet. From (7) we get
$$
 R s^{-O(\eta)}\le t|_{S_R}\le R s^{O(\eta)}
$$
by integrating on the known incoming rays and excluding a first stopping time $R^2$. The lower bound here has a small power loss compared with the static proof.

Apply §§2–3 of ExteriorAffine.md. The closure estimates there use only the transported coordinate comparison on $X$, the location and transversality of $C_0$, and (2), (5) and the initial bound at $s$. The weaker compact-strip falloff here still gives finite curvature energies and vanishing spatial boundary terms by Codazzi, Gauss and vacuum Bianchi. In the uniform estimate (11) allow the lower time range $R s^{-O(\eta)}$. In detail the block bound used there is $C d^{-3} M_I^2$ with $M_I\le R^{1/200}$. Hence on the modified range it is at most $C R^{-3+1/100}s^{O(\eta)}$, for example at most $R^{-3+1/50}$ by taking $\eta$ smaller. The averaging over length $R^{-3/7}$ and spatial interpolation still yield $F_0\le R^{-1/8}$ on the stated inner strip, with strict slack. The controlled neighborhood of the cut is still far from the tube and contains all the coordinate boxes of side $s^{1/5}$ used in §§4–5 there.

## 4. Angular distance without coordinates on the cut

The competitor argument needs an intrinsic bound on the distance of two starting labels. Neither a Euclidean chord nor a coordinate derivative of the optical shift is needed. First use the past shift of ExteriorAffine.md §4. Namely take the short increment at most $s^{1/15}$ and the longer trial interval through $s^{1/8}$. Displacements on the latter are bounded by $s^{1/8+O(\eta)}$ in the transported coordinates, by the geodesic energy comparison and the tube margin. For a causal path from $p\in S_R$ to a point reached on the short ray from $p'\in S_R$, shift its terminal portion backwards along $T$ by proper time $s^{3/40}(t_{\rm end}/t)^{C_*}$. This is bounded by $s^{3/40+O(\eta)}$ by the time bounds above. The variational proof of causality there works without change, and the shifted endpoint is strictly timelike before $p'$. The shifted path is in $\mathcal S$ and cannot have come from the tube, by the same-label radius estimate. Thus the shift works along the entire path.

Write $p^-$ for the shifted start. We have a future causal path from $p^-$ to $p'$ (including the final timelike segment) and the short normal segment from $p^-$ to $p$, both in $\mathcal S$. By (7) and equality of $w'$ at $p,p'$, their $w'$ lengths are at most $s^{3/40+O(\eta)}$. Their $t$ lengths have this same bound. The original competitor thus has elapsed $t$ at most $s^{3/40+O(\eta)}$ after restoring the endpoint displacements, and for a competing incoming normal its affine increment is strictly less than $s^{1/8}$ by the energy inequality. This proves exclusion of long competitors once the short sheet is known to be free of crossovers.

For both comparison paths $u,v$ are nondecreasing and lie within $s^{3/40+O(\eta)}$ of $-w_b,V_R$, respectively. Project these paths first by the $e_4$ flow to $v=V_R$, then along the incoming null hypersurface by $\Omega^2 e_3$ to $u=-w_b$. We check the length of the projected paths on $S_R$.

* The differential of the first projection acts by subtracting $dv(Y)e_4$ from a tangent $Y$ and then applying the differential of the $e_4$ flow, since $e_4(v)=1$. The subtraction has bounded $G_0$ norm cost since $dv=-\mathbf g(e_3,\cdot)/2$. The flow cost is bounded by $\exp(C R^{-1+\xi}s^{3/40+O(\eta)})$ by (3), using both the variational equation and the derivative of $G_0$. In particular it is bounded by 2 eventually.
* For the second projection the input is tangent to $v=V_R$. Subtract $du(Y)\Omega^2 e_3$ first to give a sphere tangent. This has bounded $G_0$ cost since $du=-\mathbf g(e_4,\cdot)/(2\Omega^2)$. Under the remaining flow this tangent stays angular. Its norm has logarithmic variation bounded by $C\Omega^2|\underline\chi|$ per unit $u$, where $\underline\chi$ is the second form of $e_3$. Differentiating the coefficient $\Omega^2$ contributes zero to this length equation by angular orthogonality. The crude (3) bounds the growth factor by $\exp(C R^{-1+2\xi}s^{3/40+O(\eta)})$, again bounded by 2.

The two projected paths have a common starting point and end at $p,p'$ respectively. By (7) their lengths are at most $s^{3/40+O(\eta)}$, giving the same bound on the intrinsic distance on $S_R$. This projection argument only used the auxiliary geometry on the known side.

## 5. Focal points and the last boundary point

Join the two labels by a shortest intrinsic geodesic in the compact sphere $S_R$. Its unit tangent has spacetime covariant derivative of size $O(R^{-1+\xi})$ in $G_0$, by the two null second forms in (3). Similarly $\nabla_e e_3$ has that bound. The initial observer norm of $e_3$ and its reciprocal are bounded, and the tangent is orthogonal to its null plane in the observer frame. The Jacobi estimate (12) of ExteriorAffine.md applies with $C s^{1/8}R^{-1+\xi}$ for the initial derivative error. All errors remain $o(1)$ after the finite losses $s^{O(\eta)}$. The closed-loop Stokes argument there now gives no intersection involving a short increment, since the projected-path bound controls the initial connecting arc length. It needs no injectivity radius of this sphere. Smooth changes in affine origin and scale with the initial label are invertible triangular changes of parameters and do not affect immersion. The graph argument at the last boundary point gives the actual dependence boundary, so all incoming generators meet the required test. Since $1/15>1/16$, the fixed conversion to initial unit energy costs less than the exponent margin eventually.

**Scope audit.** The complete outgoing generators in the input theorem are only the reference side. They supply neither long incoming segments beyond it nor absence of late cuts. Those conclusions used the exterior deformation hypothesis, the signed cutoff energy and the global comparison of a possible long competitor. In particular the ordinary exterior stability theorem by itself does not prove weak cosmic censorship. The first-contact proof and the incoming-frame integral avoid assuming bounded Schwarzschild boost, or a prescribed comparison of the null coordinates to the transported chart at arbitrarily late times.
