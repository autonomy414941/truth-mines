# Selecting the longest normal by changing the marked Cauchy surface

**Paper argument for audit, 30 December 2026.** In one smooth globally hyperbolic spacetime we keep the terminal region fixed and vary the marked hypersurface in the interior of a compact set. At almost every small parameter in a four-parameter family there is a unique maximizing normal, and it runs for the entire limiting proper time. The full-time conclusion is important. A maximizing sequence of longer geodesics can in principle converge to a geodesic which ends earlier. The [application to the constraint manifold](generic-normals.md) uses the category conclusion of this result.

## 1. Setup

In a smooth globally hyperbolic four-dimensional spacetime with timelike convergence let $Q$ be a nonempty union of terminal indecomposable pasts with bounded height and compact initial shadow on the spacelike Cauchy surface $\Sigma$. Write
$$
              v(p)=\sup_{y\in Q}d(p,y),\qquad
              H_S=\sup_{p\in S}v(p)
$$
for time separation $d$ and a spacelike Cauchy surface $S$ agreeing with $\Sigma$ off a compact set. We use $S$ close to $\Sigma$. For a point $x\in S$ let $e_S(x)$ denote the **actual maximal future proper lifetime** of the future unit normal geodesic, without stopping at cuts. Let
$$
                 M_S=\{x\in S:v(x)=H_S\}.
$$
For graph changes we identify these sets by their marked spatial coordinates.

**Theorem 1.** $M_\Sigma$ is nonempty and compact in $Q\cap\Sigma$. In marked coordinates $x\in\mathbb R^3$ on $\Sigma$, choose $\chi\in C^\infty_c$ equal to one on a neighborhood of $M_\Sigma$. It may be supported inside any given open neighborhood of $M_\Sigma$. Use the Gaussian normal graphs
$$
      S_\lambda:\quad t=f_\lambda(x)=\chi(x)(c+a\cdot x),
        \qquad\lambda=(c,a)\in\mathbb R^4.                         \tag{1}
$$
Here $t$ is signed proper time along the original future normals. For **almost every** $\lambda$ in a sufficiently small ball about zero, $M_{S_\lambda}$ is a singleton $\{p\}$, its normal $\gamma$ satisfies
$$
   \begin{gathered}
        e_{S_\lambda}(p)=H_{S_\lambda},\qquad
        d(S_\lambda,\gamma(s))=s,\qquad
        v(\gamma(s))=H_{S_\lambda}-s
                       \quad(0\le s<H_{S_\lambda}),                 \tag{2}
   \end{gathered}
$$
and the maximum on $S_\lambda$ is quadratically separated. That is, on a neighborhood in the marking $v(f_\lambda(x),x)\le H_{S_\lambda}-c_\lambda |x-x_p|^2$ with some $c_\lambda>0$. The singleton and (2) also hold on a dense $G_\delta$ of parameters. We do not claim this last assertion for the quadratic modulus.

We take the spacetime to be the full development in the marked problem. The proof also works locally near the possible maximizing feet with finitely many chart functions in place of the three coordinates. Only the stated marked version is needed.

## 2. Regular lower supports at maxima

On $S$ close to $\Sigma$, $0<H_S<\infty$. A compact collar suffices for any extra time below the old surface, by compact causal comparison to the old surface. The feet in $Q$ have compact closure there, using the old shadow off the changed region. Nonemptiness follows by using an inextendible curve generating a TIP in $Q$ and its chronological predecessors.

Take $y_j\in Q$ with $d(S,y_j)\to H_S$ and maximizing normal segments to them from $p_j\in S$. The normal initial conditions over the compact set of possible feet have uniformly defined timelike prefixes. Pass to $p_j\to p$. On any sufficiently short positive proper prefix of length $b$ the endpoints $z_j$ converge to $z$ strictly to the future of $p$. Then $d(p,y_j)\ge d(p,z_j)+d(z_j,y_j)$ for large $j$ and $d(p,z_j)\to b$. Thus $v(p)=H_S$. This proves attainment.

For **every** maximum $p$, use segments starting at $p$ to $y_j$ with lengths tending to $H_S$. Their initial velocities converge to the future unit normal. Indeed after normalization by temporal component a fixed short step exists uniformly up to the null directions. An unbounded boost would give a nonzero null step to a point of positive separation from $S$, at vanishing proper cost. This would improve the maximum. A limiting timelike step must be normal, by the first variation of its short distance with starting point free on $S$. These arguments are local and uniform under small smooth changes of the cut and movement of the foot over a compact set. In particular the same assertion applies to near-maximizing feet converging to a point on a fixed cut.

For the normal geodesic $\gamma$ at the maximum, at any $0<b<\min(e_S(p),H_S)$ compare to the approaching segments on a slightly longer proper prefix. It follows directly that
$$
                v(\gamma(b))=H_S-b,\qquad d(S,\gamma(b))=b.
                                                                    \tag{3}
$$
For the lower bound on $v$ use the strict comparison from $\gamma(b)$ to the approaching point of the longer prefix. The upper bounds follow by concatenation. If $e_S(p)>H_S$ then the targets stay in a compact set by smooth dependence up to and a little beyond $H_S$. This is impossible. Indeed their limit in $\overline Q$ would attain $d(S,\cdot)=H_S$ and one can advance along an endless causal curve in $\overline Q$ and improve that positive distance, including by a corner improvement for a null step. Existence of such curves follows from the union property and the limit-curve argument of [terminal space, §2](terminal-space.md). Thus $e_S(p)\le H_S$.

Choosing $b$ short in (3) gives a smooth lower support on an entire spacetime neighborhood of $p$ by $d(\cdot,\gamma(b))+H_S-b$. In a Gaussian coordinate patch let $\xi_p$ denote the metric covector of the future unit normal to $S$ at $p$. For all nearby $z$,
$$
         v(z)\ge H_S+\xi_p(z-p)-C|z-p|^2 .                         \tag{4}
$$
The constants and neighborhood sizes may be taken uniform for the small graphs in (1). The height stays bounded below by evaluation against one fixed timelike arrival. The local spacetime coordinates on compact patches give the other bounds.

## 3. Four parameters and the exceptional feet

The sets $M_S$ have closed graph for the small variations of $S$. To see this, the height is lower semicontinuous by fixed arrivals. In the opposite direction use (4) for a sequence of maximizers $p_i\to p$ and evaluate the support at $p$ itself. It follows that $v(p)$ is at least the limsup of their heights. This gives continuity of the height, the closed graph, and compactness of $M_S$. It permits us to restrict to a sufficiently small ball of parameters so all possible maximizers are in the open region where $\chi=1$.

In that region write $g=-dt^2+g_t$ for the spacetime metric in Gaussian coordinates. At $p=(c+a\cdot x_p,x_p)$,
$$
         \xi_p=\nu_p(-dt+a\cdot dx),\qquad
               \nu_p=(1-|a|^2_{g_{t}^{-1}})^{-1/2}.
$$
The point $p$ determines the parameters among the maximizing pairs, and this inverse is Lipschitz. Here is the estimate. Suppose $p,p'$ are close and maximize for $\lambda=(c,a),\lambda'=(c',a')$. On $S_\lambda$ use $z=p+(a\cdot X,X)$ in (4) centered at $p'$. Then
$$
       H_{S_\lambda}\ge H_{S_{\lambda'}}+
         \xi_{p'}(p-p')+\nu_{p'}(a'-a)\cdot X
                         -C_1(|p-p'|^2+|X|^2).
$$
Take $X$ a sufficiently small fixed multiple of $a'-a$, with the multiple chosen uniformly so as to stay in the patches. Add the result with the points and parameters exchanged. Since the covectors depend smoothly on the position and slope, this gives
$$
       c_0|a-a'|^2\le C_2 |p-p'|^2+C_2 |p-p'||a-a'|.
$$
Thus $|a-a'|\le C_3|p-p'|$, and the graph equations give the same for $|c-c'|$. This argument includes coincident points. For separated points bounded parameters suffice.

By [terminal space](terminal-space.md), for almost every positive point of $v$ in a spacetime collar of these graphs there is a future-inextendible maximizing timelike geodesic with full proper lifetime $v(p)$ and calibration by $v$. To apply the result on a collar including negative times first take a slightly earlier smooth compact graph below the relevant patches. Its trace closure is still compact and height finite by the compact change. Apply the theorem on the strictly later slices through the patches and Fubini, or use the spacetime proof there. More explicitly the full-measure set can be described using the measurable approximate gradient in spacetime, existence of all rational proper prefixes for its geodesic, calibration at those parameters, and the lifetime bound. Monotonicity on timelike lines gives calibration between them. At a maximizing point any such geodesic starts normally by comparison with its short lower support. Hence failures of the full-time assertion at maximizing points occur in an ambient spacetime null set. The inverse estimate just proved maps this subset of the maximizing points to a Lebesgue-null set of parameters, since domain and range both have dimension four. It follows that **every** maximum at almost every parameter has the full lifetime.

## 4. Uniqueness, separation and category

Write $F(\lambda)=H_{S_\lambda}$. Evaluate (4) at fixed spatial label on the graph with parameters $\lambda+\eta$. This gives
$$
         F(\lambda+\eta)\ge F(\lambda)
             -\nu_p(1,x_p)\cdot\eta-C_4|\eta|^2.                    \tag{5}
$$
Every maximizer gives such a lower support with the same constant. Consequently $F$ is locally semiconvex, by adding a fixed quadratic and taking the supremum of supporting affine functions. Wherever $F$ is differentiable the displayed linear part is its differential, determining $\nu_p$ and $x_p$ uniquely. This proves the singleton assertion almost everywhere.

At an Alexandrov point of $F$ the error in the upper estimate with this differential is at most $C_\lambda|\eta|^2$ for small $\eta$. Fix a nearby label $x\ne x_p$ and use the parameter change
$$
             \eta=(s\,e\cdot x_p,-s e),\qquad
                         e=(x-x_p)/|x-x_p|.
$$
Its linear contribution vanishes. The new point at label $x$ precedes the old one along the Gaussian thread by proper time $s|x-x_p|$. If the old point belongs to $Q$, this gives
$$
      v(f_\lambda(x),x)+s|x-x_p|
          \le F(\lambda+\eta)\le F(\lambda)+C'_\lambda s^2 .
$$
Choosing $s$ a small positive multiple of $|x-x_p|$ proves the quadratic separation. Off $Q$ the assertion follows after shrinking the patch since $v=0$ and the maximum is positive.

For the category conclusion, both
$$
    \operatorname{diam}M_{S_\lambda}<1/n,\qquad
        e_{S_\lambda}(p)>F(\lambda)-1/n
                              \quad\text{for all }p\in M_{S_\lambda}
                                                                    \tag{6}
$$
are open in the small parameter ball, for each positive integer $n$. This follows by the compact closed graph, continuity of $F$ and lower semicontinuity of geodesic lifetime. They hold almost everywhere, hence densely. Intersect to obtain the dense $G_\delta$ for the first two assertions, using the upper bound on $e$ in §2. This proves Theorem 1. $\square$

The graph parameters in (1) include a constant displacement. Three slopes alone would not give the four-dimensional null-set argument in §3. We have not asserted any almost-everywhere statement using a measure on the infinite-dimensional space of data.
