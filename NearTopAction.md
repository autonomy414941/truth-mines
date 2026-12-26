# Timelike comparison at vanishing distance from the top of a vacuum flow box

**Paper estimate for audit.** The lower action bound of NullAction.md controls how much a causal path can approach a null sheet. To propagate **existence** of timelike probes from sparse late cuts we also need to construct a causal path with very small increase in delay. At a first failure of a proposed duration bound there is no fixed buffer on the future side of the path, even as a fraction of the delay. We prove the needed upper estimate using moving translations, an inward displacement of angular disks and a smoothing radius decreasing to the top.

## 1. Local result

Use the smooth four-dimensional vacuum setting and uniform constants of NullAction.md §1 in coordinates near a null graph $\mathcal N$. In particular $g,g^{-1}$ are bounded, $\|\partial g\|_{L^p}\le C$, and an affine generator field $V$ on the graph has uniform $C^{0,\gamma}$ bound, with its length bounded below in the positive metric of a unit timelike observer $T$. We take
$$
   0<e<10^{-4},\quad p=4/e,\quad \gamma=1-e,\qquad 200e<\kappa<1/2 .
$$
The coordinate region now has a **top**. It is the image of a uniform flow chart by a smooth uniformly bi-Lipschitz change of coordinates, up to that top. The graph is $h=0$ in the original chart, $h$ proper time, $\partial_h=T$, and the new chart has a fixed margin on the sides and negative side of the smaller graph used below. The flow chart has a uniformly Lipschitz top $h=h_{\rm top}(y)$ over its label disk. We use uniform $C^{0,\gamma}$ bounds for $g,T$ up to it and uniform comparisons of the observer metric to the coordinate metric. The graph is uniformly $C^{1,\gamma}$ in the new chart. All regularity assumptions are quantitative at these orders only. Use $q$ for a graph point or label,
$$
       \chi(q)=-g_q(V,T),\qquad H=\chi(q)h,\qquad
       H_{\rm top}(q)=\chi(q)h_{\rm top}(q).
$$
Assume $c\le\chi\le C$ and a uniform Lipschitz bound for $\chi$ in the original labels. Use a uniformly Lipschitz function $\zeta$ of the labels with $\zeta(q_0)=0$ and $V\zeta\ge c$ on the reference generator through $q_0$.

For sufficiently small $b>0$ set
$$
                m=b^{2-50e},\qquad d=b^\kappa .
$$
Assume throughout the label patch
$$
       H_{\rm top}(q)\ge b-m/8-C b(-\zeta(q))_+,\qquad
                  H_{\rm top}(q)\ge c b .                           \tag{1}
$$
The estimate will be used when $b$ is the inverse of a large spacetime scale times a bounded positive physical delay. The second bound follows on a sufficiently small patch from the first.

**Lemma.** There is a smooth future timelike path $P(t)$, $0\le t\le d$, starting exactly on the $q_0$ line at delay $b-m$. Writing $\Gamma$ for the affine generator of $V$ starting at $q_0$ and $q(t)$ for the observer label of $P(t)$, it has
$$
\begin{aligned}
 |P(t)-\Gamma(t)| &\le C b,\qquad |P'(t)|\le C,\\
 |H(P(t))-(b-m)| &\le C b^{2-25e},\\
 \zeta(q(t)) &\ge c t-C b,\qquad
           g_P(P',P')\le - b^{2-65e}.                               \tag{2}
\end{aligned}
$$
The last margin will permit a constant upward shift of the path in the original observer coordinate, testing availability of the shifted points by global hyperbolicity.

Here and below $C,c$ may change between uses, staying independent of $b$. When testing whether a proposed new coordinate point $Q+Y$, $Q\in\mathcal N$, $|Y|\le C b$, lies in the chart, we use
$$
     H(Q+Y)=-g_Q(V(Q),Y)+O(b^{1+\gamma}),\qquad
        |q(Q+Y)-q(Q)|\le C b .                                     \tag{3}
$$
These apply up to a first exit. The second follows from the inverse Lipschitz bound. The first follows by integrating $T$ from the actual label and applying the graph tangency estimate, as in NullAction.md (21). In particular if the predicted height is below the lower bound for the top by more than these errors, including the $O(b^2)$ change of the last term of (1), the point is inside. To test the segment from $Q$ use the same inequalities for all fractions of $Y$, with positive lower bound $cb$ for the top. The coordinate domain need not contain a ball of fixed radius on the positive side.

## 2. The line to be translated

Put $N(t)=T(\Gamma(t))/\chi(\Gamma(t))$ and choose $N_b$ by smooth averaging in $t$ at radius $b^2$, using constant continuation through the endpoints if necessary. Then
$$
  |N_b-N|\le C b^{2\gamma},\quad |N_b'|\le C b^{-2e},\qquad
                   -g_\Gamma(V,N)=1 .                              \tag{4}
$$
This vector is used to move the point of observation of a curvature, independently of the vectors contracted against the curvature. We use
$$
       Z(t)=zN_b(t),\quad 0\le z\le b-m,\qquad
                  \rho=c_1(b-z)                                    \tag{5}
$$
for a sufficiently small constant $c_1>0$. In particular $\rho\ge c_1 m$. The center $Q=\Gamma(t)+Z(t)$ and its $2\rho$ neighborhood are within the chart by (1), (3), (4), since $\zeta(\Gamma(t))\ge0$. The gap $b-z$ is at least $m$, much larger than $b^{1+\gamma}$.

For any one of a fixed finite number of smooth kernels $K$ supported in the Euclidean unit ball let
$$
          g_K^\rho(Q)=\int K(a)g(Q+\rho a)\,da .
$$
Mass one and positivity are unnecessary for a Hessian estimate. For every prefix $0\le l\le d$, and scalar weight $w$ satisfying $|w|\le C$, $|w'|\le C\rho^{-2e}$, we claim
$$
 \left|\int_0^l w(t)
       (\partial_i\partial_j g_K^\rho)_{\Gamma+Z}(V,V)\,dt\right|
                 \le C\rho^{-12e}(1+b/\rho)                         \tag{6}
$$
for every pair of coordinate indices. At $z=0$, for $0<\rho\le c_1 b$ the corresponding bound is $C\rho^{-12e}$ with **no** $b/\rho$. Here the coordinate derivatives treat the smoothing radius as fixed. We give the details of the changes to NullAction.md §§2–5.

## 3. Moving the angular tests into the domain

The convolution estimates there are local. On the support in the chart,
$$
       |\partial^j g_K^\rho|\le C\rho^{1-j-e}\quad(1\le j\le3).
$$
For the linear second derivative curvature $R$ of $g_K^\rho$ as in (8) there,
$$
                        |g^{ij}(P)R_{iajb}(P)|\le C\rho^{-2e}.       \tag{7}
$$
Indeed convolve the equation with $K$ and integrate by parts once in the contraction difference with the inverse at $P$. The derivative on the kernel has absolute mass $O(1/\rho)$ compensated by $O(\rho^\gamma)$ from the difference. The remaining first derivative convolved against the absolute scaled kernel costs $C\rho^{-e}$ by Hölder, and products of first derivatives cost $C\rho^{-2e}$. The same estimates apply to derivatives of compact kernels with their indicated scaling. These arguments include signed kernels and use no extension of the vacuum equation past the top.

Fix one of the constant spacelike transverse directions $U$ of NullAction.md §3 with the uniform spacelike and transversality margins there. Take its **untranslated** moving disk $F(t,x)$ of (10)–(11) there, $|x|\le 2r_*$, $r_*=\rho^{2e}$. Thus $F$ belongs to the smoothed null graph and is within $C\rho^{1+\gamma}$ of the graph. Its center differs from $\Gamma(t)$ by at most that amount. Its derivatives $D_t=F_t,D_A=F_A$ together with $D_u=U$ are a uniformly conditioned basis, with derivatives bounded by $C\rho^{-e}$. At $x=0$, $D_t=V+O(\rho^\gamma)$ and the $D_A$ are within $C\rho^\gamma$ of the orthonormal pair perpendicular to $V,U$. We continue to use this basis **without adding any translation derivatives to it**.

Choose a constant future timelike vector $E$ at the center of the patch, with $-g(V,E)\ge c>0$ on the small graph patch. Evaluate (7) in this basis at
$$
    P(t,x)=F(t,x)+Z(t)-C_2 b(\rho^2+|x|^2)^{\gamma/2} E .           \tag{8}
$$
Here $C_2$ is a sufficiently large fixed constant chosen before decreasing the scale threshold. For clarity, if $Q$ denotes the nearby graph point obtained by correcting $F$ along $U$, then $|Q-\Gamma(t)|\le C(|x|+\rho^{1+\gamma})$. Thus $\zeta(Q)\ge-C(|x|+\rho^{1+\gamma})$ and
$$
  -g_Q(V(Q),Z(t))
       \le z+C b\big(|x|^\gamma+\rho^{(1+\gamma)\gamma}
                              +b^{2\gamma}\big).
$$
The inward shift in (8) reduces this prediction by at least $c C_2 b(\rho^2+|x|^2)^{\gamma/2}$. Choose $C_2$ large enough to pay for both the height and the top variations proportional to $b|x|^\gamma$ or $b|x|$. The size of the shift is $o(b)$ uniformly as $b\to0$. The remaining errors for (3), the correction from $F$ to $Q$, and the $2\rho$ convolution margin are at most
$$
               C b^{1+\gamma}+ C \rho^{1+\gamma}+C\rho .
$$
Use $c_1$ small and $b-z\ge m$ to absorb these and $m/8$ in the available gap $b-z$. Thus the entire test, including its smoothing support, is within the chart. This is why the radius $r_*$ need not fit in the gap.

At $z=0$ for the improved estimate we instead take $P=F$ with **no shift**. The uniform top lower bound in (1) gives the support claim directly for every $0<\rho\le c_1 b$.

## 4. Integrated Hessian estimate

We specify the errors of this displaced test. In this section let $b_1=b$ in (8) and $b_1=0$ in the unshifted test at $z=0$. The comparison metric in the basis $D_t,D_u,D_A$ is the smoothing of $g$ at $F$ with an ordinary unit-mass kernel at radius $\rho$, independent of the chosen signed kernel. Write $a^{ij}$ for its inverse in that basis. The conormal calculation of NullAction.md (12)–(13) gives
$$
\begin{aligned}
 |a^{uu}|&\le C\rho^\gamma,\qquad
  |a^{AB}-\delta^{AB}|+|a^{uA}|\le C(\rho^\gamma+|x|\rho^{-e}),\\
 |a|&\le C,\qquad |\partial_{t,x}a|\le C\rho^{-e}.
\end{aligned}
$$
In fact the dual of $U$ is the normalized conormal of the smoothed graph. Its squared norm is $O(\rho^\gamma)$ on the **whole** disk for the comparison metric, using the true null graph, its $C^{1,\gamma}$ estimate and the $C^{0,\gamma}$ metric comparison. At $P$ the actual inverse differs from $a$ by at most $C(\rho^\gamma+b_1^\gamma)$, which is at most $C\rho^\gamma(1+b_1/\rho)$. With (7) this gives
$$
     a^{ij} R_{i A j B}(P)=O\big(\rho^{-2e}(1+b_1/\rho)\big).        \tag{9}
$$

When moving one derivative outside a contraction in $t,x$ as in (17) there, the new point derivative differs from $D_t,D_A$ by at most $C b_1\rho^{-2e}$, using (4) and $\rho\le b$. The extra error against a second derivative is bounded by $C b_1\rho^{-1-3e}$. Derivatives falling on the basis cost $C\rho^{-2e}$ against a first derivative. Thus every conversion to a derivative of a first derivative contraction has error
$$
                         C\rho^{-3e}(1+b_1/\rho).                   \tag{10}
$$
There is no second derivative of the translation in this calculation.

Here is the angular integration in detail. Use the symmetric divergence-free test $Q_{AB}$ of NullAction.md (15) on the plane, of trace $\eta_{\rho^3}-\eta_{r_*}$ for the rescalings of a fixed radial bump of mass one. It is supported in $|x|\le r_*$ and
$$
              \int (|Q|+|x|\,|\partial Q|)\le C(1+|\log\rho|).
$$
Pair (9) with $wQ_{AB}$ in the disk and on the prefix.

* The $uu$ term is bounded by the small coefficient and the pointwise second derivative bound. In the angular block $\delta^{CD}R_{C A D B}=\delta_{AB}R_{1212}$ by the curvature symmetries. For the differences $a^{CD}-\delta^{CD}$ and $a^{uC}$ split off their center values. These values are $O(\rho^\gamma)$ while the remainders are $O(|x|\rho^{-e})$. Each associated term has an angular derivative. Move it outside by (10) and integrate by parts for the remainder. The derivative on $Q$ is paid for by $|x|$, all others by the coefficient bounds.
* For each contracted pair containing $t$, each term of the linear curvature has a $t$ derivative or a derivative in the free angular index $A$ or $B$ with that index absent elsewhere in the contraction except in $Q$. In the second case move it out by (10) and use the angular divergence cancellation. In the first case integrate by parts in $t$, including the two endpoints and $|w'|\le C\rho^{-2e}$. The cost in all these integrations is at most $C(1+|\log\rho|)\rho^{-3e}(1+b_1/\rho)$.
* To replace the trace test by the center value, the coarse average at $r_*$ costs $C(\rho^{-e}/r_*+\rho^{-3e}(1+b_1/\rho))$ by one angular integration by parts using (10). Replacing the $\rho^3$ average by the center costs $C\rho^3(\rho^{-2-e}+\rho^{-1-2e})$ by differentiation, since in the shifted case $b\rho^{-2e}$ is bounded by (5).

It follows that the integral of $w R_{1212}(P(t,0))$ is bounded by $C\rho^{-6e}(1+b_1/\rho)$. In the reference basis $V,U,E_1,E_2$ on $\Gamma$, where $E_A$ denotes the indicated orthonormal pair, the two-plane complement identity of NullAction.md (18) gives
$$
     R_{utut}=-g_\Gamma(V,U)^2 R_{1212}
                       +O\big(\rho^{-2e}(1+b_1/\rho)\big)
$$
for the array in the moving basis at the center. Indeed the metric comparison to that reference at the center is $O(\rho^\gamma+b_1^\gamma)$ and (7) applies. Multiply $w$ by the scalar coefficient after averaging that coefficient at scale $\rho$ in $t$, at value error $O(\rho^\gamma)$ and derivative cost $O(\rho^{-e})$. The preceding integral bound therefore applies to $R_{utut}$ as well. Except for $-\tfrac12(\partial_U^2g_K^\rho)(D_t,D_t)$ all terms have a $t$ derivative, controlled after (10) by integration by parts.

Finally $P(t,0)-(\Gamma(t)+Z(t))=O(\rho^{1+\gamma}+b_1\rho^\gamma)$. This displacement is $o(\rho)$ in the shifted case since $\rho\ge c_1 m$, and the intervening points have the convolution margin by the same test as in §3. It costs at most $C\rho^{-2e}(1+b_1/\rho)$ against the third derivative bound. Replacing $D_t$ by $V$ costs $C\rho^{-2e}$. This proves (6) and its improved centered version first in direction $U,U$, then in all entries by selecting ten transverse spacelike directions whose symmetric squares span, using a different disk for each as in NullAction.md §5. The scalar weights and the actual center $\Gamma+Z$ being tested are independent of the choice of disk.

## 5. Descending smoothing radius

Let $\eta$ be an even smooth kernel of mass one supported in the unit ball. On any prefix form the scalar function
$$
 I(z)=\int_0^l\int \eta(a)
    g_{\Gamma(t)+z N_b(t)+c_1(b-z)a}(V(t),V(t))\,da\,dt ,
                 \qquad 0\le z\le b-m .
$$
The point of evaluation is affine in $z$. Consequently each term of $I''(z)$ is of the form (6) with kernel $\eta$, $a_i\eta$ or $a_i a_j\eta$ and weights products of at most two components of $N_b$ or constants. These weights obey the indicated bounds by (4). Thus
$$
 \begin{split}
 |I''(z)|&\le C (b-z)^{-12e}(1+b/(b-z)),\\
 |I(z)-I(0)-z I'(0)|
 &\le C\int_0^z (z-r)(b-r)^{-12e}(1+b/(b-r))\,dr
       \le C b^{2-12e}.                                             \tag{11}
 \end{split}
$$
In particular the integration weight pays for the loss in (6) all the way up to the small gap. Holding the radius at its final value in the whole Taylor formula would lose this estimate.

At $z=0$, vary only the radius $s$ in the average over $\Gamma+s a$. The second derivative of the average in $s$ is bounded by $C s^{-12e}$ by the centered (6) for $0<s\le c_1 b$, and its first derivative vanishes at zero by evenness. Similarly the first derivative in $s$ of the average of the spatial translation derivative in direction $N_b-c_1 a$ is bounded by $C s^{-12e}$ by the centered estimate. The word translation here includes all four coordinates. Thus
$$
   I(0)=O(b^{2-12e}),\qquad
   I'(0)=\int_0^l (\partial_{N_b}g)_\Gamma(V,V)\,dt+O(b^{1-12e}).   \tag{12}
$$
For the latter formula, at radius zero the $a$ term integrates to zero. Smoothness justifies the zero-radius limits for the individual metrics, and no uniform derivative estimate of the original metric on the line is needed.

Set $z_0=b-m$. At this endpoint undoing the smoothing costs $C d m^\gamma$ by the Hölder bound. Allow also a constant translation $r_0$ of size $O(b^{1+\gamma})$ of that final curve, staying in the chart by (1)–(4). This costs at most $C d b^{(1+\gamma)\gamma}$, and in the integrated first derivative at $\Gamma$ costs $O(|r_0|)$ by the affine momentum identity
$$
              (\partial_i g)_\Gamma(V,V)
                            =2\,\tfrac{d}{dt} g_\Gamma(V,\partial_i).
$$
With $Y=z_0 N_b+r_0$ and $W=\Gamma+Y$, (11)–(12) give
$$
  \left|\int_0^l (g_W-g_\Gamma-\partial_Yg_\Gamma)(V,V)\,dt\right|
          \le C(b^{2-12e}+d m^\gamma+d b^{(1+\gamma)\gamma}).       \tag{13}
$$
Take $r_0$ to make $W(0)$ exactly the point of delay $b-m$ on the $q_0$ line. It has the required size by integrating $T$ and using (4). From (3)–(4) the height of $W(t)$ is $b-m+O(b^{1+\gamma})$ and its label satisfies $\zeta\ge c t-C b$.

## 6. Correcting the path to timelike

Define $F_0(t)=g_W(W',W')$. Then
$$
     |F_0|\le C b^{1-2e},\qquad
     \sup_{l\le d}\left|\int_0^l F_0(t)\,dt\right|
                        \le C b^{2-20e}.                            \tag{14}
$$
Indeed $|Y'|\le C b^{1-2e}$ gives the first bound. For the second use (13). All terms with two velocity errors or one velocity error times the metric change cost $C d b^{2-4e}$. The integrated first variation is $2[g_\Gamma(V,Y)]_0^l$. Its size is $O(b^{1+\gamma})$ by (4) and the bound for $r_0$, since the main pairing is the constant $-z_0$. The other terms in (13) satisfy (14) because $\kappa>200e$.

Put
$$
    a(t)=\int_0^t (F_0(s)/2+b^{2-65e})\,ds,\qquad
                         P=W+a N_b .
$$
Then $|a|\le C b^{2-20e}$ and $|a'|\le C b^{1-2e}$. This stays inside the chart by (1) and (3), since $|a|=o(m)$. It changes the height prediction by $O(b^{2-20e})$. In the new squared speed the extra terms beyond $F_0-2a'$ are bounded by
$$
 C\big(|a|^\gamma+|a| b^{-2e}
               +|a'|(b^\gamma+b^{1-2e})+|a'|^2\big)
                        =o(b^{2-65e}).
$$
Indeed $g_W(W',N_b)=-1+O(b^\gamma+b^{1-2e})$, and the metric changes by $O(|a|^\gamma)$. The result is at most $-b^{2-65e}$, with the future orientation since $P'$ is close to $V$ at the graph in the same coordinates. This proves (2).

The construction gives a path below a variable top. No metric, vacuum equation or smoothing across the boundary was used. The path can be shifted further only with additional information about the observer-coordinate metric and existence of the shifted points.
