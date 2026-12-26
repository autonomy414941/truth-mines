# Almost monotonicity on the open domain of free-fall observers

**Paper theorem for audit.** A late observer segment can be present even at heights for which no full neighborhood of fixed size survives. In four-dimensional vacuum, with a signed tidal bound of exponent above $2/3$ we prove an asymptotically vanishing bound for the backward gain in proper height along **any** causal path on existing prefixes of bounded height. No uniform survival time of that size, smoothness of the locus of missing points, or curvature bound beyond the prefixes is assumed. The distinction from VisibleInterior.md is that an arc may pass arbitrarily close to the actual upper boundary, even closer than any given radial error function. The application in ObserverExtension.md is to extension across incomplete endpoints.

## 1. Statement and scales

Use the smooth four-dimensional asymptotically flat vacuum setup and fixed reference cone $C_0$ of ObliqueExterior.md §1 with a margin. Use the marked coordinates and observers of FreeFall.md §1 and write
$$
 \begin{gathered}
      F(h,q)=\exp_q(h T_o(q)),\qquad 0\le h<L(q),\quad
                        \bar v=v(q),\qquad \tau=h+\bar v/2,\\
   V=-\nabla u,\quad e_4=2\Omega^2 V,\quad
   e_3=-2\nabla v,\quad T_o=e_4+e_3/4,\quad
                     \chi=-\mathbf g(V,T_o).
 \end{gathered}
$$
Use a fixed angular open set $U$ in the marking $\Theta$ on $C_0$, possibly the whole sphere. Assume the local bound (3) of DirectionalObstruction.md on $U$ through a fixed $D>0$, with exponent $\beta>2/3$ and uniform constants there. Thus the signed electric tidal primitive in parallel rest frames is $O(\bar v^{-\beta})$ on the existing prefixes of length at most $D$.

**Theorem.** Fix a compact angular subset of $U$ and $0<h_-<h_+<D$. On the abstract space of existing observers with its pullback metric, for any future causal path in these angles and $h_-\le h\le h_+$, with $\tau\ge\tau_0$ and $\tau_0$ sufficiently large,
$$
                  h_{\rm end}\ge h_{\rm start}-C\tau_0^{-\epsilon}
                                                                    \tag{1}
$$
for some $\epsilon>0$ independent of the path and its duration. It suffices to take finite paths. No injectivity of $F$ on this space has been used to state the result.

Take a fixed exponent
$$
             2/3<\lambda<\min(\beta,1-\xi),\qquad
                    0<10c<3\lambda/2-1,
$$
decreasing $c$ further so $10c<\lambda/2$. The fixed exterior loss $\xi$ can for example be less than $1/10$. By FreeFall.md §2, uniformly on the prefixes considered, we have
$$
        T=\partial_h,\qquad -T^\flat=d\tau,\qquad
                  |\nabla T|_{G_T}\le C \bar v^{-\lambda},\qquad
                   G_T=\mathbf g+2T^\flat\otimes T^\flat .          \tag{2}
$$
This includes local invertibility and assumes only the signed bound on existing prefixes. In boxes at $\bar v\asymp R$ and $\bar v$ increments of order at most $R^\lambda$, use $e_4$-transported physical angular labels $y$ based on the section where the box starts. The section metrics $\gamma$ are uniformly comparable to the Euclidean one, by ExteriorDelay.md §2 and $\lambda<1-\xi$. In the pullback we have
$$
 \mathbf g=-d\tau^2+\tfrac14 d\bar v^2+\gamma_{AB}(\bar v,y)dy^A dy^B
                      +O(R^{-\lambda})(d\bar v,dy)^2                \tag{3}
$$
in quadratic form notation. Indeed at $h=0$ this is exact, and the change in label components follows from the Lie derivative along $T$. Speeds in these coordinates are bounded per unit $\tau$ on causal paths. From (3), using $\bar v'/2=1-h'$ in this time,
$$
            h'\ge c_1(|y'|^2+|h'|^2)-C R^{-\lambda}.                \tag{4}
$$
The adverse loss here alone is not summable to infinity.

Work on $\tau\in[R,2R]$ and define the physical scales
$$
        M=R^{\lambda-c},\qquad S=R^{\lambda/2-2c},\qquad
        b=S^{-1},\quad \eta=R^{-\lambda/2+3c},\quad a=S R^{-\lambda}.
                                                                    \tag{5}
$$
Thus $b^3\le a\le b=o(\eta)$ for large $R$. In the proof $M$ is a look-ahead time and $S$ is the size of the actual geometric box. In units $S$, height is of order $b$, and the observer derivative has size $O(a)$. The proportional dependence of a bound on $a$ will matter.

## 2. A local domain from the future of the arc

Start at a maximum of $h$ over the remaining arc in the dyadic strip. We can skip to such a maximum without any loss and later repeat the procedure. Write $h_0,\bar v_0,y=0$ for this point and set time offset $t=\tau-\tau_{\rm start}$. Suppose there is at least $M$ time left. For $0\le t\le M$, integrating (4) and using $h(t)\le h_0$ gives
$$
 \begin{aligned}
        h_0-C R^{-\lambda}t&\le h(t)\le h_0,\qquad
            |y(t)|\le C R^{-\lambda/2}t,\\
         2t&\le\bar v(t)-\bar v_0\le(2+C R^{-\lambda})t .
 \end{aligned}                                                       \tag{6}
$$
All comparisons persist over this range by first exit, since $M=o(R^\lambda)$ and the marked angular displacement is $o(1)$ by ObliqueExterior.md (5).

We claim that for labels within $|\bar v-\bar v_0|\le C_2 S$, $|y|\le C_2 S$, for any fixed large $C_2$, the entire smooth top
$$
             h_{\rm top}(y)=h_0-C_3 b\sqrt{1+|y|^2}                 \tag{7}
$$
is available with a strict margin, wherever it is positive. For using a chart replace this function smoothly from below in height by a positive floor as specified just below. To prove availability take the future point in (6) with
$$
                 t=C_4(S+R^{\lambda/2}|y|)
$$
using $C_4$ sufficiently large depending on $C_2$. This is at most $M$ for large $R$. Interpolate backwards to the desired angular label with $\bar v$ as parameter. The available $\bar v$ increment is comparable to $t$ and the angular speed costs at most $C R^{-\lambda/2}$. A slope $dh/d\bar v=C_5 R^{-\lambda}$ makes this prescribed path future timelike wherever defined by (3). Starting from the actual future point it continues backwards to the proposed label by the compact-diamond argument of FreeFall.md §2. All heights remain positive for large $R$ since the maximum loss is $O(R^{-c})$, and no height exceeds $h_0$. This supplies height at least
$$
                  h_0-C_6\big(SR^{-\lambda}
                                   +R^{-\lambda/2}|y|\big).
$$
By (5) this is strictly above (7) for $C_3$ fixed sufficiently large. It is also above $3h_0/4$ on the whole box. We may therefore smoothly truncate (7) to a top bounded below by $h_0/2$, leaving it unchanged above $3h_0/4$, and nowhere going below (7). Use a smooth maximum with a small smoothing interval about a level strictly between $h_0/2$ and $3h_0/4$. The top remains bounded by $h_0$ and has Lipschitz norm $O(b)$ in physical labels, with respect to $y$. This artificial top is constructed inside the actual open observer domain.

Now shift the actual initial portion of the arc down by **constant** physical height $\eta$ along its observers, keeping its labels. We will use a time interval of at most a sufficiently small fixed multiple of $S$. The tangent still has bounded components and positive $\tau$ speed one, and its Lorentz square is at most $C\eta R^{-\lambda}$ by (2). Its height is positive. In the portion of the box where $|y|=O(1)$ it is below the top with a margin at least $\eta/2$. In §4 we impose a stop ensuring this last property. It is the small deviation of the tangent from causality, as opposed to charging the shift itself on each step, that will have summable total cost.

## 3. Proportional action estimate near the top

Attach the negative strip with $|\nabla T|\le C R^{-\lambda}$ as in FreeFall.md §3. Only the known-side geometry, the initial trace and a smooth solution through the positive top (7) are used. Work now in units $S$, on a fixed box with depth below this top as its time variable. The length $S$ fits with any fixed multiple on the negative side by $\lambda<1-\xi$. Use HalfBox.md with $0<e\ll c$ and $p=4/e$, writing $\gamma_*=1-e$. We distinguish the Hölder exponent from the section metric. There is a smooth uniformly bi-Lipschitz chart through the top on a fixed smaller region with
$$
      \|\partial g\|_p+\|\partial T\|_p\le C a,\qquad
        [g]_{\gamma_*}+[T]_{\gamma_*}\le C a .                     \tag{8}
$$
Use scaled unit fields in the scaled metric, still denoted by the same letters. The coordinate bounds are valid up to the top using the original graph cylinder, pullback by the bi-Lipschitz change and scalar Morrey. The graph of $C_0$ is uniformly $C^{1,\gamma_*}$ with gradient Hölder seminorm $O(a)$, and $[V]_{\gamma_*}\le C a$ there. Indeed the known side gives $|\nabla e_4|\le C S R^{-1+\xi}\le C a$ on the scaled neighborhood, hence the same $L^p$ derivative bound as in (8) on that side in coordinates. Apply the same Morrey argument on the negative flow strip. The tangential derivative of $\log\Omega$ costs $O(a)$ by ExteriorDelay.md (6). Use $V=e_4/(2\Omega^2)$ and then the graph conormal as in FixedWidths.md §2. The graph is over a fixed disk by transversality and the uniform inverse bound, working on a single local branch. This is a statement on the abstract box. In particular for a nearby point $P$ and any graph point $Q$,
$$
 H(P)=-g_Q(V(Q),P-Q)+O(a|P-Q|^{1+\gamma_*}),\qquad
                         H=\chi h/S                              \tag{9}
$$
where $h$ on the right is physical height. This follows as in NullAction.md (21) with the seminorms retained. A point under test can be followed up to a first exit along a translation to use the formula.

Let $\Gamma$ be a short affine generator of the graph, based a scaled distance $O(b)$ from the starting label, so $V=\dot\Gamma$ and its transported angular coordinate is $O(b)$ in scaled units. In this section $Z$ denotes a constant coordinate translation, $|Z|\le C_7 b$. Consider translations such that on the whole short reference segment
$$
           -g_{\Gamma}(V,Z)\le b\chi(q_0) h_0-c_7 b\eta            \tag{10}
$$
for a fixed $c_7>0$, with $q_0$ the initial label. Every translation $\theta Z$, $0\le\theta\le1$, has the larger available gap of order
$$
                          b(1-\theta+\eta).
$$
Indeed $\chi$ varies by $O(a)$ on the box, and (7) reduces the physical height by only $O(b)$ on bounded physical angular ranges. Here $b=o(\eta)$.

For any prefix $0\le l\le l_0$ with $l_0$ sufficiently small fixed, write
$$
 I_l^\rho(Z)=\int_0^l\int \phi(x)
            g_{\Gamma(t)+Z+\rho x}(V(t),V(t))\,dx\,dt ,
$$
with $\phi$ smooth of unit mass supported in the Euclidean unit ball. Use $I_l$ without superscript for the unsmoothed value and $D_Z$ for translation derivatives. We prove
$$
            |D_Z I_l^{b^8}(Z)-D_Z I_l(0)|
                               \le C a b^{1-150e}.                 \tag{11}
$$
The bound holds for every translation in (10) and every prefix. We include details of the margin, proportional constant and derivative estimates.


### 3.1. The displaced disks

In the estimate (6) of NearTopAction.md use the **constant** translation $\theta Z$ in place of $zN_b(t)$. Allow
$$
                  b^8\le\rho\le c_8 b(1-\theta+\eta) .
$$
For kernels $\phi$ or $x_i\phi$ we obtain
$$
                |D_Z^2 I_l^\rho(\theta Z)|
                    \le C a \rho^{-12e}(1+b/\rho).                \tag{12}
$$
For the center translation zero and all $0<\rho\le c_8 b$ we have $C a\rho^{-12e}$ instead. We specify the checks in the proof of that estimate.

Use the moving disk $F_\rho(t,x)$ on the smoothed null graph in NullAction.md (10), with $x$ now the two-dimensional disk variable of size at most $\rho^{2e}$. Use its original basis of first derivatives and a fixed transverse spacelike vector as there. With a constant future timelike coordinate vector $E$ pointing strictly to the inner side, evaluate the smoothed curvature at
$$
     F_\rho(t,x)+\theta Z-C_9 b(\rho^2+|x|^2)^{\gamma_*/2} E .
$$
For the separate center estimate use no shift. At the corresponding graph point $Q$ within $O(\rho^{1+\gamma_*})$ of $F_\rho$, its scaled transported angular coordinate has size at most $C(b+|x|+\rho^{1+\gamma_*})$ by the bi-Lipschitz comparisons. The loss in the top in **scaled** units relative to $b\chi(q_0)h_0$ is at most
$$
                    C b(b+a+|x|+\rho^{1+\gamma_*})
$$
by (7) and the variation of $\chi$. The variation of the linear prediction for $\theta Z$ from (10) costs at most $Ca b$ by (8) and its graph counterpart. The last term in the disk translation pays for the $C b|x|$ loss by taking $C_9$ sufficiently large. The constants for this choice are independent of $b$. The remaining height errors by (9) and smoothing are at most
$$
                 C b^2+C a b+C a b^{1+\gamma_*}
                                  +C\rho^{1+\gamma_*}+C\rho.
$$
The first three are $o(b\eta)$ by (5), and the others fit the gap by taking $c_8$ sufficiently small. The same comparison along fractions of these translations excludes a first exit. All points of the kernels and the short segments comparing the disk center to the desired translated center are available. For the unshifted estimate at zero use just the uniform lower floor of the top.

We recall why every resulting error carries the factor $a$. By (8) the bounds on differentiated convolutions are $Ca\rho^{1-j-e}$ for $j=1,2,3$. The Ricci commutator in NearTopAction.md (7) costs $Ca^2\rho^{-2e}$ by the same Hölder and first-derivative bounds. All linear curvature terms cost $Ca\rho^{-1-e}$ pointwise. In changing a derivative in the integration by parts, the disk displacement derivative costs $C b\rho^{-e}$, hence the error replacing (10) there is at most $Ca\rho^{-3e}(1+b/\rho)$. The remaining basis and coefficient bounds are unchanged, including the small conormal contraction on the whole unshifted disk. With the divergence-free tensor of NullAction.md (15), the integrations by parts in NearTopAction.md §4 have only terms already cited, terms with a differentiated convolution against a bounded coefficient or its derivative, and the coarse and fine average errors. These last two cost at most
$$
  C a\left(\rho^{-e}/\rho^{2e}
                      +\rho^{-3e}(1+b/\rho)\right),\qquad
            C a\rho^3(\rho^{-2-e}+\rho^{-1-2e})
$$
respectively. Here $b\rho^{-2e}=o(1)$ on the specified lower range. The center displacement $O(\rho^{1+\gamma_*}+b\rho^{\gamma_*})$ costs $Ca\rho^{-2e}(1+b/\rho)$ against the third derivative estimate. The algebraic complementary-plane identity and the choice of ten spacelike transverse vectors now give (12) exactly as there. At zero translation with no shift none of the $b/\rho$ errors occur. This proof uses no differentiated estimate for the artificial top (7) beyond its Lipschitz bound.

### 3.2. A variable smoothing radius for the derivative

For $0\le\theta\le1$ take $\rho(\theta)=c_8 b(1-\theta+\eta)/2$. In differentiating $D_Z I_l^{\rho(\theta)}(\theta Z)$, the terms are second translation derivatives with kernels $\phi$ or $x_i\phi$, multiplied by components of $Z$ or by $\rho'$. Thus the integral of their bound costs at most
$$
               C a b^{1-96e}\big(1+|\log\eta|\big)
$$
by (12). At $\theta=0$ the change from zero radius costs $Ca b^{1-12e}$ by the centered estimate integrating in radius alone. At $\theta=1$ reduce the radius from $c_8 b\eta/2$ to $b^8$, using (12) again with the kernels $x_i\phi$. The integrated cost is at most $Ca b^{1-96e}(1+|\log b|)$. The lower endpoint is smaller than $c_8 b\eta/2$ for large $R$. This proves (11), using smoothness on the individual graph for the centered limit. In particular it avoids a cost proportional to the reciprocal of the small final margin.

For any absolutely continuous $Y(t)$ with $|Y|\le C_7 b$ such that **every** $Z=Y(t_0)$ satisfies (10) on the full reference segment, apply the chain rule to
$$
        I_t^{b^8}(Y(t))-I_t^{b^8}(0)-D_Z I_t(0)Y(t).
$$
Formula (11) controls its translation derivative and its final value by integration along the radial segment. Undo the two undifferentiated smoothings at cost $C a l b^{8\gamma_*}$. The result is
$$
 \left|\int_0^l(g_{\Gamma+Y}-g_\Gamma-\partial_Yg_\Gamma)(V,V)\,dt\right|
      \le C a\left(l b^{8\gamma_*}
                 +b^{1-150e}\left(b+\int_0^l |Y'|\,dt\right)\right). \tag{13}
$$
For use on any shorter stopped interval take just that interval as the full reference segment in this calculation.

## 4. The causal step

In the chart of §3 use the same linear coordinate normalization as in NullAction.md §7, with the time direction at the initial foot given by the observer there. For the shifted start project to the graph in a spatial direction transverse to it. The distance is $O(b)$ and the new graph point is within $O(b)$ of the original crossing label. Follow its affine generator $\Gamma$ and parametrize the shifted path by equality of coordinate times. This is possible with the same uniform upper and lower speed bounds as for a causal curve, since the shift changes the Lorentz square by $O(\eta R^{-\lambda})$ in the bounded-speed normalization and the future sign has a fixed margin against $T$. In scaled units the physical $\tau$ speed divided by $S$ is bounded above and below by fixed positive constants. Write the path $\Gamma+Y$, with $Y$ purely spatial. Stop at small fixed time $l_0$ or first at $|Y|=C_7 b$, with $C_7$ at least twice the initial distance constant.

Through this test the angles have scaled size $O(b)$ in transported coordinates by comparison to $\Gamma$. The height of the shifted point is at most $h_0-\eta$ by the maximum choice. Thus it cannot hit the top (7) before the stop. There is ample negative and side margin and enough remaining arc by $S=o(M)$. These statements hold by first exit. By (9), for $Z=Y(t_0)$ the left side of (10) at $t_0$ is at most
$$
          b\chi(q_0)(h_0-\eta)+C a b+C a b^{1+\gamma_*} .
$$
At every other reference time in the step its change is $O(a b)$ by (8) and the graph estimates. Thus (10) holds by $a=o(\eta)$, for some fixed $c_7>0$. In particular the estimate (13) really applies to the path.

Put $J=\int_0^l|Y'|^2\,dt$ in scaled time. The spatial quadratic term in the causal comparison controls $c_2 J$ with $c_2>0$. The change from $g_{\Gamma+Y}$ to $g_\Gamma$ in the linear velocity term costs $C a b^{\gamma_*}\sqrt{l J}$. Combining (13) and the affine momentum identity as in (22) of NullAction.md gives, with $H$ from (9) on the shifted path,
$$
     H_{\rm end}-H_{\rm start}
        \ge c_3 J-C a b^{2-160e}-C l\eta R^{-\lambda}.              \tag{14}
$$
Indeed the linear first variation is the endpoint pairing with $g_\Gamma(V,\cdot)$, costing an additional $O(a b^{1+\gamma_*})$ by (9). To absorb terms with $\sqrt{lJ}$ use Young with fixed small coefficient and $a b^{-150e}=o(1)$. The last term of (14) is the permitted positive Lorentz square of the shifted tangent. Returning to the original height requires a more precise endpoint estimate than just the chart seminorm for $\chi$.


Write $\Delta\tau$ for the physical duration of the step, comparable to $S l$. Its endpoints have angular displacement $O(1)$ in transported physical coordinates and longitudinal displacement $O(\Delta\tau)$. From ExteriorDelay.md §2 the angular derivative of $\chi$ is $O(R^{-1+\xi})$, while $e_4\chi=O(R^{-1-\nu})$ for some $\nu>0$ by its integrable outgoing lapse estimate there. Therefore
$$
              |\Delta\chi|\le C R^{-1+\xi}
                                    +C R^{-1-\nu}\Delta\tau .
$$
Since $H=\chi (h-\eta)/S$ with $h$ now the original physical height, (14) gives
$$
 \begin{aligned}
       \Delta h\ \ge\ c_4 S J
         &- C S a b^{2-160e}-C R^{-1+\xi}\\
         &- C(\eta R^{-\lambda}+R^{-1-\nu})\Delta\tau .
 \end{aligned}                                                       \tag{15}
$$
On a displacement stop, $J\ge c b^2/l$ and $\Delta\tau\le C S$. The first positive term pays for all the errors for sufficiently large $R$. Indeed $a b^{-160e}=o(1)$, $S R^{-1+\xi}=o(1)$, $S^2\eta R^{-\lambda}=o(1)$ and $S^2R^{-1-\nu}=o(1)$. On an ordinary full step $\Delta\tau\asymp S$. Its loss per unit physical time is at most
$$
       C\left(a b^{2-160e}+S^{-1}R^{-1+\xi}
                   +\eta R^{-\lambda}+R^{-1-\nu}\right)
                                    \le C R^{-1-\epsilon_1}         \tag{16}
$$
for some $\epsilon_1>0$. In fact $a b^2=R^{-3\lambda/2+2c}$ and $\eta R^{-\lambda}=R^{-3\lambda/2+3c}$, so (5) and sufficiently small $e$ give the strict gap. Also $\lambda/2-2c>\xi$.

Repeat the maximum selection over the remainder of the arc, advancing without loss to that maximum, while at least $M$ of the strip remains after it. Every step costs a positive amount of time bounded below on each fixed strip, since even a displacement stop requires a physical displacement of fixed size in bounded-speed coordinates relative to the reference. If the last maximum leaves less than $M$ of time, (4) gives total loss at most $C R^{-\lambda} M=C R^{-c}$ to the end. Thus the net loss on any subarc in the strip is at most $C(R^{-c}+R^{-\epsilon_1})$. Summing over dyadic strips proves (1). Every use of a future point for constructing a top was from the given arc on that same strip.

**Scope.** The proof uses the gap $3\lambda/2>1$ and no growth bound on curvature off the electric measurements. In particular the operation of shifting the arc down does not require the entire strip above it up to a prescribed height to be occupied. This is essential for comparing lifts close to actual missing endpoints.
