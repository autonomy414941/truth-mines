# Horizon area from a normalized gradient on the initial slice

**Research argument for audit, 29 December 2026.** This note treats the infinite-height branch of the compact-trace problem. It gives an exact area formula, including at cuts through creases, and a strict necessary inequality in the generic vacuum setting. It does not exclude that branch for general data. A related application is to the question following (23) in [Minguzzi, *Volume and area theorems for cosmological spacetimes via the Cauchy Busemann function*, v1, §7.3](https://arxiv.org/abs/2611.38933v1). The proof below gives that equality on almost every smooth time slice under the timelike convergence condition. It specifies the multiplicity relevant on exceptional slices.

## 1. The area formula

Use a smooth time-oriented globally hyperbolic spacetime of dimension $n+1$, $n\ge2$, with $\operatorname{Ric}(v,v)\ge0$ for timelike $v$. Let $Q$ be an open past set with future-generated null boundary $N$. By this we mean that every boundary point starts a future-inextendible null geodesic staying on the boundary. Let $b:Q\to\mathbb R$ satisfy the following.

* It is continuous, locally semiconcave, and tends to $+\infty$ on approach from $Q$ to $N$.
* It is rushing, meaning $b(y)-b(x)\ge d(x,y)$ for $x\le y$ in $Q$.
* Every $x\in Q$ starts a future complete unit timelike geodesic $\gamma$ in $Q$ with $b(\gamma(t))=b(x)+t$.

Let $Y$ be a smooth spacelike Cauchy hypersurface, with future unit normal $T$, induced metric $h$ and $k(X,Z)=-\mathbf g(\nabla_XT,Z)$. Suppose $B=Y\cap Q$ is relatively compact in $Y$. Write $E=Y\cap N$. In fact $E=\partial_Y B$, as follows from the local null supports in §4. Let $m(q)$ be the number of distinct future generators at $q\in E$, counting initial directions, without any continuation beyond their spacetime ends. Definitions at exceptional points of infinite multiplicity are immaterial. Use the induced Riemannian Hausdorff measures, with ordinary Euclidean normalization.

Write $f=b|_B$,
$$
      \nu=(1+|Df|_h^2)^{1/2},\quad V=D^h f/\nu,\quad
      P=h^{-1}-V\otimes V,\qquad \mu=\operatorname{div}_h V\quad\text{in }B .
$$
All first derivatives here are almost everywhere derivatives. For $s$ real set
$$
       N_Y(s)=\int_{\{f\le s\}}\nu\,d\mu_h,\qquad
       L_Y(s)=\mathcal H^{n-1}(\{f=s\}).
$$
The ambient calibrated field at a differentiability point on $Y$ is $U=\nu T-D^h f$, so $N_Y$ is the truncated volume measured by the calibrated observers.

**Theorem 1.** The signed measure $\mu$ has finite total variation on $B$, the cut $E$ is countably rectifiable of finite area, and $m$ is one or two almost everywhere there. For every continuous test $\varphi$ on $Y$,
$$
\begin{split}
  \underset{s\to\infty}{\operatorname{ess\,lim}}
       \int_{\{f=s\}}\varphi\,d\mathcal H^{n-1}
   &=\lim_{s\to\infty}\frac1s\int_{\{f\le s\}}\varphi\,\nu\,d\mu_h\\
   &=\int_E \varphi\,m\,d\mathcal H^{n-1}.                          \tag{1}
\end{split}
$$
For smooth tests the common value is
$$
              \int_B\varphi\,d\mu+\int_B V(\varphi)\,d\mu_h .          \tag{2}
$$
In particular
$$
 A_*(Y):=\int_E m\,d\mathcal H^{n-1}
        =\mu(B)\ \le\ -\int_B P:k\,d\mu_h
        \ \le\ \int_B[-\operatorname{tr}_h k+\max(0,\lambda_{\max}(h^{-1}k))]\,d\mu_h.  \tag{3}
$$
When the tidal operator is nonzero on some part of every short future prefix for every causal direction based on $\overline B$ (screen operator in a null direction), one may subtract $\eta\operatorname{vol}_h(B)$ from both upper bounds in (3), for a constant $\eta>0$ from a regular compact collar. We use this strict version in vacuum.

The essential limit in (1) is convergence outside a null set of heights, with no averaging. In particular $L_Y$ has an essentially bounded tail. At a cut where the horizon is differentiable almost everywhere in cut area, the right side has multiplicity one. This holds for almost every time of a smooth Cauchy temporal foliation by the coarea formula on the locally Lipschitz horizon. The result applies to the Cauchy Busemann function in the setting of [Minguzzi, §§2.2–2.5 and 7.3](https://arxiv.org/abs/2611.38933v1). Those hypotheses give all three bulleted properties in its finiteness domain and give the future-generated boundary. In that application (1) implies (23) on the indicated slices and identifies the slope in Theorem 7.7(a). Below we will also construct a $b$ for a single minimal terminal past in a spacetime which may be timelike incomplete elsewhere and whose Cauchy surface is noncompact.

## 2. A one-sided divergence bound at arbitrarily large boosts

The sign and the normalization in
$$
                       \mu\ \le\ -(P:k)\,\mu_h                         \tag{4}
$$
are important. Here is a direct proof. The restriction $f$ is locally semiconcave. At a point of differentiability, a calibrated geodesic has initial velocity $U=\nu T-D^h f$ by first variation against the upper support $b(\gamma(a))-d(\cdot,\gamma(a))$ for a small positive $a$. The segment realizes distance by calibration. At an Alexandrov point of $f$, take a smooth lower support $u$ on $Y$ with the same value and differential, with Hessian $D^2 f-\epsilon h$ at the point. This exists by the second order expansion.

Lift the ray to the null ray $(\gamma(t),f(x)+t)$ in the product with a Euclidean line. It generates from the local graph $z=u(y)$ for **all** positive times. Indeed for $y$ in this graph patch the rushing inequality bounds $d(y,\gamma(t))$ by $f(x)+t-f(y)$ whenever $y\le\gamma(t)$. This is at most the upward height difference from $u(y)$. A timelike shortcut in the product is impossible. The affine initial direction
$$
                   K=T-V+\nu^{-1}\partial_z
$$
has expansion
$$
       -\mathcal J_k(u)=-\operatorname{div}_h
       \left(\frac{D^h u}{\sqrt{1+|Du|^2}}\right)-P:k
$$
at the point. Indeed the induced metric of the graph is $h+du^2$ with inverse $P$ and the second form in this null normal is $-k-D^2u/\nu$. The product satisfies null convergence. Each proper prefix is prior to a focal point, and Raychaudhuri or the index test with $Y(t)=(1-t/L)I$ gives $\mathcal J_k(u)\le n/L$ for every $L>0$. Send $L$ to infinity and then $\epsilon$ to zero. This proves (4) for the absolutely continuous part.

Under the local tidal condition, the same test with a compactly supported perturbation gives $\mathcal J_k(u)\le-\eta$. To see the uniformity, the product directions $T+v+w\partial_z$, $|v|^2+w^2=1$, $w\ge0$, over $\overline B$ form a compact normalized set. At $w=0$ the screen has the original null screen plus the vertical line. At $w>0$ the horizontal rest space identifies isometrically with the screen. In vacuum the product tidal operator is trace-free. On a fixed short regular collar use parallel screen frames on finitely many direction patches. In the trace index form add $\delta Z$ to the linear test, with $Z$ supported strictly in the collar. The derivative cross term integrates to zero. At a given direction take a nonnegative bump times the tidal matrix there for $Z$. The curvature cross term is then strictly negative of order $\delta$, uniformly on a neighborhood for all sufficiently large $L$, and the quadratic cost is bounded by $C\delta^2$. A finite cover gives a common gain. For timelike convergence alone the unperturbed curvature trace term is still nonpositive and the same argument works when the full screen tide is nonzero. See also [terminal Jang, §2](terminal-jang.md).

For the distributional step, in coordinates the Hessian of a semiconcave function is a Radon measure whose singular part is negative semidefinite. The derivative of $p\mapsto h^{-1}p/\sqrt{1+|p|_h^2}$ in $p$ is the positive definite matrix $P/\nu$. Thus the singular part of the divergence is nonpositive. More explicitly, locally mollify $f$ after restricting to a slightly larger coordinate patch. The convolutions of its singular second derivative remain negative semidefinite and contribute nonpositively to each smooth divergence. The absolutely continuous Hessian convolutions converge in $L^1$ on compact subsets, and the coefficients are bounded and converge almost everywhere. The lower order metric terms converge by local boundedness of the gradients. Passing to distributions against nonnegative tests proves (4), including its strict version. This argument uses only local semiconcavity and the usual Hessian measure and Alexandrov differentiability facts for convex functions. It needs no smoothness of the level sets at infinity.

## 3. The limiting boundary measure

Shift $f$ by a constant to be nonnegative. Its sublevels are compact in $B$ and $f$ is bounded from below, by the blow-up at the boundary and relative compactness. The shift does not affect any limiting statement. In the weak divergence identity compactly supported Lipschitz tests are allowed by uniform approximation with gradients converging in $L^1$. For $\phi_s=(1-f/s)_+$ this gives
$$
    0\le \frac1s\int_{\{f<s\}}\frac{|Df|^2}{\nu}\,d\mu_h
                     =\int_B\phi_s\,d\mu .                          \tag{5}
$$
The positive part $\mu^+$ has finite mass by (4). Monotone convergence applied separately to the positive and negative parts now gives finite total variation and $\mu(B)\ge0$. Testing by $\varphi\phi_s$ instead proves that
$$
             \frac1s{\bf1}_{f\le s}\nu\,\mu_h\ \rightharpoonup\ \lambda,
         \qquad \lambda(\varphi)=\int_B\varphi\,d\mu+\int_B V(\varphi)\,d\mu_h
                                                                         \tag{6}
$$
for smooth $\varphi$. Indeed $\nu-|Df|^2/\nu=1/\nu\le1$, and on an equality level the gradient vanishes almost everywhere in volume. There are uniform mass bounds for large $s$. Hence (6) defines a positive measure on $\overline B$ and convergence holds for continuous tests. It is supported on $E$ since $f$ is locally Lipschitz in $B$. For a ball of radius $r$ centered at $q\in E$, use a cutoff equal to one there, supported on the doubled ball with gradient bounded by $C/r$. Equation (4) implies
$$
                 \lambda(B_r(q))\le C r^{n-1}                         \tag{7}
$$
uniformly for small $r$. In particular $\lambda\ll\mathcal H^{n-1}|_E$.

There is also a pointwise-in-height formula. For almost every $s$,
$$
 \int_{\{f=s\}}\varphi\,\frac{|Df|}{\nu}\,d\mathcal H^{n-1}
       =\int_{\{f<s\}}\varphi\,d\mu+
                 \int_{\{f<s\}} V(\varphi)\,d\mu_h .                  \tag{8}
$$
Use $(s-f)_+$ times $\varphi$ as test. Apply coarea to the term with the gradient of $f$ and differentiate the resulting identity in $s$, or integrate (8) in $s$ first using Fubini. The right side tends to $\lambda(\varphi)$.

At differentiability points of $f$ with $f\to\infty$ one has $|Df|\to\infty$ uniformly in the sense of sequences. Otherwise take a sequence converging to $q\in E$ with bounded calibrated initial velocities. A subsequential timelike limit moves in a short fixed time into $I^+(q)$, which is disjoint from $\overline Q$. This contradicts persistence of the calibrated segments in $Q$. The nondifferentiability set is negligible on almost every level by coarea. Thus $|Df|/\nu\to1$ uniformly on these levels up to null sets. With $\varphi=1$ in (8) we get the essential bound for the unweighted areas. The weight can therefore be removed in (8) when taking the limit. A countable dense family of smooth tests on a fixed compact neighborhood, followed by uniform approximation, gives weak convergence of the unweighted level measures outside one null set of heights. It remains to identify $\lambda$.

## 4. Geometry and multiplicity at the cut

Use local Gaussian coordinates $(t,x)$ near the slice, with future $\partial_t$ and $Y=\{t=0\}$. The boundary of the open past set is locally a Lipschitz graph $t=g(x)$ with $Q$ below it. To see the graph, use timelike segments through a boundary point, whose lower and upper endpoints are strictly in the past set and strictly outside its closure. The same holds for nearby segments. Achronality and a local cone bound then give the assertion.

Each generator direction at a graph point gives a smooth lower support for $g$ by the small past cone of a short future point of the generator. The cone lies below the graph since the chronological past of that generator point is in $Q$. The supporting functions have locally common second derivative bounds. Indeed take a fixed small positive affine length in a convex normal neighborhood, normalizing at the start by $dt(K)=1$. Smooth cone coordinates away from the vertex and compactness of the local null directions give these bounds on a common smaller neighborhood. At a point $q\in E$, with spatial unit direction $n_q$ of a future generator, the differential of the support in the slice is $h(n_q,\cdot)$. In particular $q\in\partial_Y B$. For points $q,q'\in E$ close in the chart, using covectors in the chart,
$$
          h_q(n_q,q'-q)\le C|q'-q|^2.                                \tag{9}
$$
Here $q'-q$ is the coordinate displacement. At a point of $\partial_Y B$ the same spacetime boundary follows from the definitions, so $E$ is compact.

Cover a sufficiently small compact chart piece of $E$ by finitely many sets by asking for at least one such supporting covector within a small angle of a fixed Euclidean unit covector, after normalization. The directions are closed under limits. Indeed each finite regular initial segment stays on the horizon under a limit, through the existence interval of the limiting geodesic. For two points in one angular piece, use (9) at **both** points. The component of their displacement along the fixed direction is bounded in absolute value by half their Euclidean separation, given small patches and angles. Orthogonal projection to the transverse plane on that piece thus has a Lipschitz inverse. A finite collection of these graphs covers $E$. This proves rectifiability and finiteness of its induced area.

At $\mathcal H^{n-1}$-almost every point $q$ of $E$ there is an approximate tangent plane $\Pi$ of density one. At such a point **every** supporting generator direction is perpendicular to $\Pi$. Indeed (9) excludes a positive tangential component by the presence of cut points in each tangent cone of positive opening at arbitrarily small scales. Work in spatial coordinates with $q=0$ and $h_q=I$. Choose the last axis $e_n$ to be one available direction. There are now just two possibilities, one direction or both $\pm e_n$, since a direction determines the geodesic. The first order expansion of the graph under rescaling is
$$
  \frac{g(r z)}r\longrightarrow
    G(z)=
    \begin{cases} z_n &\text{one direction},\\
                  |z_n| &\text{two directions}.
    \end{cases}                                                      \tag{10}
$$
The lower bound follows from the supports at $q$. For the upper bound use a lower support at $(g(rz),rz)$ evaluated back at $q$. Any limiting slope of these supports is among the covectors at $q$ just identified, by compactness of the directions and geodesic flow. The common quadratic error proves (10), locally uniformly by Lipschitz continuity.

We record also the limit of $V$ under this rescaling. For $G(z)>0$ take any sequence $z_r\to z$ with $f$ differentiable at $rz_r$. The normalized calibrated initial vectors $U/\nu=T-V$ have limiting null directions since $f(rz_r)\to\infty$. Any such limit is a generator at $q$. Indeed a short segment remains in $\overline Q$ and to the causal future of $q$, hence on $N$, and the same holds on each proper prefix. In the two-direction case with $z_n>0$ the limiting direction must be $+e_n$. If it were $-e_n$, travel by parameter $r z_n$ along the normalized geodesic. Smoothness of the flow gives arrival time $r z_n+o(r)$ and spatial coordinate with last component $o(r)$, the other components $O(r)$. By (10) that event would be strictly above the graph, which is impossible. For $z_n<0$ the reflected argument applies. This proves convergence, off null sets, of the scaled field $\mathbf 1_B V$ to
$$
          -{\bf1}_{z_n>0}e_n \quad\text{or}\quad
          -\operatorname{sgn}(z_n)e_n                              \tag{11}
$$
respectively. More precisely boundedness and the sequential conclusion give local $L^1$ convergence by dominated convergence along each sequence of radii. The plane itself has zero spatial volume.

Now take $\varphi(x)=\psi(x/r)$ for a smooth test of compact support in rescaled coordinates. Divide (6)'s expression for $\lambda(\varphi)$ by $r^{n-1}$. The first term tends to zero for $\mathcal H^{n-1}$-almost every $q\in E$ by differentiation of measures, since $|\mu|$ extended by zero gives no mass to $E$. By (11) the second term tends to one or two times $\int_{\Pi}\psi\,d\mathcal H^{n-1}$, respectively. This follows simply by integrating the last derivative on each side of the plane. The smooth Riemannian density tends to one in these coordinates. On the other hand (7) and rectifiable differentiation give the density of $\lambda$ with respect to $\mathcal H^{n-1}|_E$ times that same plane integral. Thus the density is precisely $m(q)$. This proves (1)–(3). $\square$

## 5. Constructing the function in a minimal terminal past of infinite height

Now let $Q$ be a minimal terminal indecomposable past with compact trace on the marked slice $\Sigma$. Assume $H(Q)=\infty$. Put $\tau=d(\Sigma,\cdot)$ on the future of $\Sigma$. We claim that **all** the assumptions of Theorem 1 hold for a suitable $b$ on $Q$. No completeness away from this past is required.

We use [minimal limits, Lemma 2](minimal-limits.md). Every escaping sequence in $\overline Q\cap J^+(\Sigma)$ eventually lies strictly to the future of each compact subset of $Q$, and its $\tau$ tends to infinity. The boundary is future generated, also by that argument. First construct a future unit timelike ray $\gamma$ starting normally from the slice with
$$
                  \tau(\gamma(t))=t,\qquad I^-(\gamma)=Q.
$$
This calibration is also in the [normal-ray argument, §3](main-finite-cone-large-shear-nonexhausting-calibrated-sky-alt2-generic.md). Maximize to an escaping timelike chain in $Q$ from the slice. Starting feet lie in a common compact set, and the unit initial directions are the future normals. A limit geodesic on its maximal future domain is in $\overline Q$, is timelike, and satisfies $\tau=t$ by continuity at every proper prefix. It is inside $Q$ because it has later points in $\overline Q$. This maximal future geodesic escapes all compact sets by strong causality and inextendibility. For clarity, a geodesic with a future point limit has in local time coordinates bounded causal spatial speeds and a bounded derivative of the logarithm of its affine time component with respect to that coordinate time. It would extend by the ordinary differential equation. A causal curve recurrent in a compact set without a point limit violates strong causality. Cofinality now rules out finite duration and gives the stated past. The same cofinality and the long segments of $\gamma$ give
$$
              d(p,y_i)\longrightarrow\infty
       \quad(p\in Q,\quad y_i\text{ escaping in }\overline Q^+).       \tag{12}
$$
Indeed $p$ precedes one point of $\gamma$ and all sufficiently late $y_i$ follow each prescribed later point.

For $p\in Q$ use
$$
              b(p)=\lim_{j\to\infty}\big(j-d(p,\gamma(j))\big).
$$
The sequence is eventually decreasing at each point and bounded below by signed distance from $\Sigma$ by concatenation. The limit is finite and rushing. We give details of regularity since completeness of other timelike rays is unavailable.

On any compact subset of $Q$, all sufficiently late targets lie strictly to its future. The initial velocities of **all** maximizing segments from that compact to those targets are bounded in the unit timelike bundle. Otherwise normalize by a local timelike frame and extract a limit null geodesic. The normalized affine durations tend to infinity by (12), uniformly for starting points on the compact by a finite cover of chronological comparisons. Every proper prefix of the limiting geodesic is maximizing by continuity, with length zero, and remains in $\overline Q$. The null geodesic is endless on its maximal domain. Cofinality would put the starting point strictly before a later point on it, a contradiction. This proves the velocity bound. It implies local uniform semiconcavity and Lipschitz bounds for the functions in the limit. Use for an upper support at $p$ the smooth distance with negative sign to a point a common small proper time along a maximizing segment from $p$, adding the appropriate constant. The compact timelike directions ensure a common normal neighborhood with bounded first and second derivatives of the supporting functions on smaller neighborhoods. Thus convergence is locally uniform and $b$ has the asserted regularity.

From any given $p$ take a limit of the maximizing velocities. Its proper-prefix geodesic points lie in $Q$ by timelike continuation in $\overline Q$, and $b$ increases at unit rate by local uniform convergence. The geodesic is complete by (12), since it realizes $d(p,\cdot)$ on every prefix. Finally suppose $p_i\to q\in N$ from inside with $b(p_i)$ bounded above. Take calibrated geodesics from $p_i$. Their velocities have unbounded boost tending to infinity by the same short timelike exit argument as in §3. Normalize by that boost. The limiting future null geodesic from $q$ stays in $N$, and every proper prefix endpoint in the future of the slice has $\tau$ at most the common upper bound on $b(p_i)$. Indeed at fixed normalized affine parameter the calibrated increase of $b$ tends to zero. This contradicts cofinality along that geodesic. Hence $b\to\infty$ at the side. The construction of Theorem 1 is valid on $\Sigma$, and also on any later smooth Cauchy hypersurface, since its section in $\overline Q$ lies in the compact causal shadow of the initial trace.

## 6. Interpretation and an explicit double cut

For the marked vacuum problem, (3) tests the actual footprint of the infinite-height past. For comparison, the Jang construction produces smooth past outer trapped enclosures near that footprint. Formula (3) uses all of the cut, including any positive-area double locus, and the gradient of the calibrated clocks in the interior. On an asymptotically flat slice with induced isoperimetric constant $I_h>0$, define
$$
              \kappa=(-\operatorname{tr}_h k+\max(0,\lambda_{\max}))_+ .
$$
If a nonempty infinite-height past as above exists, then
$$
              \|\kappa\|_{L^n(B)}\ge I_h,\qquad
        I_h=\inf_\Omega\frac{\operatorname{Per}_h(\Omega)}
                                  {\operatorname{vol}_h(\Omega)^{(n-1)/n}}.  \tag{13}
$$
The infimum is over nonempty bounded smooth regions and extends to finite perimeter by approximation. Indeed $\operatorname{Per}_h(B)\le A_*(Y)$, by the cut rectifiability or coarea and lower semicontinuity, and (3) gives (13) by Hölder. Under the tidal hypothesis the inequality is strict. The constant is positive for the given global marked metric by uniform comparison to Euclidean space.

Here is a check of the multiplicity in the analytic calculation. On a flat product slice $(\mathbb R/2\mathbb Z)\times\mathbb T^{n-1}$ with transverse volume one, use $-1<x<1$ and $f=-\log(1-x^2)$. The excluded hypersurface $x=1$ has area one. Directly
$$
 \nu=\frac{1+x^2}{1-x^2},\qquad V^x=\frac{2x}{1+x^2},\qquad
 \operatorname{div}V=\frac{2(1-x^2)}{(1+x^2)^2}.
$$
Thus $\mu(B)=2$ and for $s>0$, $a=\sqrt{1-e^{-s}}$,
$$
      L_Y(s)=2,\qquad N_Y(s)=-2a+2\log\frac{1+a}{1-a},
      \qquad N_Y(s)-2s\longrightarrow 4\log2-2.
$$
The two sides give the two terms. A local spacetime model for this trace and crease is $-dt^2+e^{2t}dx^2+dy^2$ on the corresponding torus, with future limit at $x=0$ and the slice $t=0$. The limiting past has $e^t\operatorname{dist}(x,0)<1$. Its graph near the cut is $t=-\log\operatorname{dist}(x,0)$, with the two opposite generator directions. The time separation to $(T,0,y)$ from $(0,x,y)$ obeys $\cosh d=\cosh T-e^T x^2/2$ at sufficiently late $T$ by the flat slicing of two-dimensional de Sitter, so $T-d\to f$. The transverse variable can be held constant. The model violates timelike convergence. It illustrates the geometric counting and the finite-divergence calculation only. It is not a vacuum counterexample. A constant time shift of an ordinary flat level, giving no horizon at all, instead has slope zero.

Further consequences of the infinite-height assumption on the whole null side are given in [the area budget](horizon-budget.md).
