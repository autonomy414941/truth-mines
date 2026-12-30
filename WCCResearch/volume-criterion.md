# Quadratic volume in every long time band and the slope of the limiting clock

**Paper arguments for audit, 30 December 2026.** This note gives a test for an infinite-height compact-trace past by spacetime volume alone. It also removes the hypothesis of minimality among *all* TIPs in the slope argument. A past minimal just among those of infinite height suffices. Thus even an arbitrary open past of infinite height and compact trace has a subpast with the indicated area and volume bounds. All estimates use the smooth spacetime itself. No regularity at an ideal boundary is assumed.

## 1. The volume criterion

Work as in [complete rays](complete-rays.md), with timelike convergence in dimension four. Write $|\,\cdot\,|_4$ for spacetime volume. For $B$ nonempty, open and relatively compact on the connected noncompact initial Cauchy surface $\Sigma$, define
$$
 V_B(a,T)=\big|D^+(B)\cap\{a<\tau<a+T\}\big|_4,\qquad
             \tau=d(\Sigma,\cdot),\quad a\ge0,\quad T>0.
$$
Use the same convention for compact $K$ and for a past $Q$ by replacing $D^+(B)$ by $Q\cap J^+(\Sigma)$. All sets are measurable. For instance compact initial shadows depend upper semicontinuously on events, and a predecessor outside a closed initial set can be moved slightly, while avoiding the set, to be a timelike predecessor of an event strictly above the slice.

**Theorem 1.** Each of the following is equivalent to $E(B)=\infty$, hence to the complete-ray property of that note.
$$
\begin{gathered}
          |D^+(B)|_4=\infty,\qquad
          \liminf_{T\to\infty}\inf_{a\ge0}\frac{V_B(a,T)}{T^2}>0 .
                                                                    \tag{1}
\end{gathered}
$$
For compact $K$ replace $E(B)$ by $H(K)=\sup_{D^+(K)}\tau$, and for an open past $P$ with compact trace replace it by its height $\sup_{P\cap J^+(\Sigma)}\tau$, with the corresponding volume substitutions. For an arbitrary such past of infinite height one can use on the right the lower bound
$$
             \frac12\sup_Y A_*(Q,Y),\qquad
      A_*(Q,Y)=\int_{\partial Q\cap Y}m\,d\mathcal H^2,               \tag{2}
$$
for **any** subpast $Q\subset P$ minimal among infinite-height open pasts. The supremum is over $\Sigma$ and all strictly later smooth spacelike Cauchy hypersurfaces. The multiplicity $m$ counts future generator directions. For $B,K$ allowing a complete ray, use such a $Q$ within the chronological past of that ray. The bound is valid also when the supremum in (2) is infinite.

There is a quantitative finite-event version. Suppose
$$
 u=d(\cdot,y),\quad L=\max_{\overline B}u,\quad
 f=L-u,\quad D=L-\max_{\partial B}u>0,\quad E_s=B\cap\{f<s\}.
$$
Then for $a\ge0$, $0<T$ and $a+T<D$,
$$
             V_B(a,T)\ge
       (1-(a+T)/L)^3\int_0^T(T-s)\operatorname{Per}_h(E_s)\,ds .       \tag{3}
$$
At $a=0$ the prefactor can be replaced by $1/4$ even when $T$ approaches $D$. For example on a fixed compact region with a regular initial collar and isoperimetric lower bound $I>0$, there are constants $\delta,v_*>0$ such that every event with $D>2\delta$ satisfies
$$
         |D^+(B)|_4\ \ge\ \frac18 I v_*^{2/3}(D-\delta)^2 .            \tag{4}
$$
The constants apply uniformly near that datum for fixed $B$. The volume is allowed to be infinite. At the residual centers of Theorem 2 of the complete-rays note, finiteness of this volume implies a uniform finite volume bound for $D^+(B)$ on a data neighborhood. The same is true for each compact $K$.

*Proof of (3)–(4).* Use the segments from almost every $x\in E_T$ to $y$ as in (4) of [complete rays](complete-rays.md). At future proper time $r$ with $a<r<a+T-f(x)$, the initial shadow stays in $B$ by the gap, and
$$
                  a<r\le\tau\le f(x)+r<a+T .
$$
The point polar volume ratio is at least $(1-r/(L-f(x)))^3\ge(1-(a+T)/L)^3$. The initial density is $\nu=(1+|Df|^2)^{1/2}\ge |Df|$. Integrate in $r$ then use coarea on the compactly internal sublevels. This gives (3). At $a=0$ the average of the cubic factor over $0<r<T-f$ is at least $\int_0^1(1-z)^3dz=1/4$. Finally choose $\delta$ a common short proper time on future normals from $\overline B$. The point this far along the maximizing normal from any initial maximizing foot is chronologically after a spatial ball about that foot of uniform volume at least $v_*$. Make the ball connected. Throughout the ball $f<\delta$ by reverse triangle, so it lies in $B$ by the gap. Now $|E_s|\ge v_*$ for $\delta\le s<D$. Use isoperimetry and let $T\uparrow D$ to obtain (4).

If $E(B)=\infty$, for every fixed $a,T>\delta$ send $D\to\infty$ in (3). This already gives $V_B(a,T)\ge I v_*^{2/3}(T-\delta)^2/2$ independently of $a$ (also for $0\le a\le\delta$). The compact case uses targets in $D^+(K)$, keeping only their initial predecessors, which automatically stay in $K$ along every segment. For an open past use targets within it. Conversely bounded height gives finite volume by (1) of [complete rays](complete-rays.md). The same upper bound, with the generic-center conclusion there, proves the assertion on neighborhoods. It remains to justify the sharper coefficient (2).

## 2. A clock without an a priori regularity hypothesis

Take $Q$ minimal among infinite-height open pasts inside a fixed past of compact trace. Such $Q$ exist and are generated by complete timelike rays by [complete rays, §5](complete-rays.md). Write $B_0=Q\cap\Sigma$. Pick a complete future unit timelike ray $\gamma$ from $B_0$ generating $Q$, put $y_i=\gamma(i)$, and set
$$
       L_i=\tau(y_i),\qquad u_i=d(\cdot,y_i),\qquad f_i=L_i-u_i .
$$
By (7) there, $L_i-i$ is bounded, and it is nondecreasing by concatenation. On $Q$ the functions $i-u_i$ are eventually decreasing pointwise. Thus
$$
                     b=\lim_i f_i
$$
exists everywhere on $Q$ and is locally bounded there by the same comparison. It is rushing, $b(z)-b(x)\ge d(x,z)$ for $x\le z$ in $Q$, and $b\ge\tau$ on $Q^+$. Outside $Q$ give $b$ value $+\infty$. We do not use that $b$ is continuous at every interior point. In particular the argument does not assume that every escaping sequence in $Q$ has unbounded $\tau$.

Fix $Y$ as in (2), put $B_Y=Q\cap Y$ and keep the notation $b,f_i$ for the restrictions. For each $s>0$ we have
$$
          \min(f_i,s)-s\ \longrightarrow\ \min(b,s)-s
                               \quad\text{in }W^{1,1}(Y) .            \tag{5}
$$
The terms on the left are eventually locally Lipschitz with compact support **inside** $B_Y$. Indeed $\{u_i\ge L_i-s\}$ is compact on the slice when $L_i>s$ and is strictly inside $Q$. The values converge by bounded convergence. To prove the gradient assertion, consider feet on the entire compact $\overline{B_Y}$ with $f_i\le s$. Along the first two units of their segments the clock is at most $s+2$ by concatenation through the maximizing foot on $\Sigma$. The whole region is in the domain of the compact initial closure of $B_0$. The argument of [complete rays, §§2–3](complete-rays.md), especially (5), now gives uniform integrability of
$$
             {\bf1}_{\{f_i\le s\}}(1+|Df_i|^2)^{1/2}
$$
on $Y$, without restricting to compact subsets of $B_Y$. On every compact subset of the interior, the strong local gradient argument of §4 there applies. It works along every subsequence since the value limit is prescribed. Thus it gives convergence on the whole sequence, also after truncation by the Sobolev chain rule and vanishing of the differential almost everywhere on an equality level. Uniform integrability and zero volume of the boundary give (5). In particular $b$ belongs locally to $W^{1,1}(B_Y)$.

At almost every interior point $x$ of this cut there is a future complete ray in $Q$ with
$$
         U=(1+|Db|^2)^{1/2}T_Y-D^Y b,\qquad
                        b(\gamma_x(r))=b(x)+r .                      \tag{6}
$$
For this use a subsequence with almost everywhere convergence of velocities and the complete-ray proof on this cut. The identity follows by comparing the fixed point $\gamma_x(r)$ with the nearby approximating ray points at $r\pm\epsilon$ for $r>0$, then letting $\epsilon$ decrease to zero. In particular for each fixed velocity bound all these good feet with bounded velocity are separated from the side. Otherwise a limit timelike direction from a boundary point would advance into the chronological future of that point while staying in $\overline Q$, impossible. The same lower bound on the size of the gradient as in [horizon slope, §3](horizon-slope.md) therefore holds on the good set as $b\to\infty$.

## 3. The slope with only truncated Sobolev convergence

On $B_Y$ put $\nu=\sqrt{1+|Db|^2}$, $V=D^Yb/\nu$, $P_Y=h_Y^{-1}-V\otimes V$, and $\mu=\operatorname{div}_Y V$. By (5) locally and the finite-distance graph index test,
$$
                \mu\le -(P_Y:k_Y)\,\mu_Y                              \tag{7}
$$
in distributions, with the same strict improvement as in [excess limits, §6](excess-limits.md) under the local tidal condition. In fact on each compactly interior patch $u_i\to\infty$ uniformly. Pass to the limit in the finite inequalities there, using convergence of the bounded first-derivative coefficients in local $L^1$. Thus $\mu$ is a signed Radon measure in the interior and its positive part has finite total mass. The possible behavior of its negative part near the boundary matters.

Use $\phi_{i,s}=(1-f_i/s)_+$, eventually supported compactly inside $B_Y$. It can be used in the distributional identity for the **fixed** $V$ since it is Lipschitz. Write $\phi_s=(1-b/s)_+$. By (5) and $|V|\le1$,
$$
 0\le \frac1s\int_{\{b<s\}}\frac{|Db|^2}{\nu}\,d\mu_Y
       =-\int_{B_Y} V(\phi_s)\,d\mu_Y
       =\lim_{i\to\infty}\int_{B_Y}\phi_{i,s}\,d\mu .
$$
All convergence of values on $B_Y$ is pointwise, including on the support of the singular measure. Dominated convergence against $\mu^+$ and Fatou against $\mu^-$ give $\int\phi_s\,d\mu^-\le\mu^+(B_Y)$. Increase $s$ to infinity. Thus $\mu$ has finite total variation, and the same passage with a smooth factor $\varphi$ is justified by dominated convergence. This proves
$$
 \begin{split}
     \lim_{s\to\infty}\frac1s\int_{\{b<s\}}\varphi\nu\,d\mu_Y
            &=\int_{B_Y}\varphi\,d\mu+\int_{B_Y}V(\varphi)\,d\mu_Y\\
            &=\int_{Y\cap\partial Q}\varphi m\,d\mathcal H^2 .         \tag{8}
 \end{split}
$$
For the first equality use $\nu-|Db|^2/\nu=1/\nu\le1$. To verify the second equality the cut geometry and measure differentiation of [horizon slope, §§3–4](horizon-slope.md) apply with the following details.

* Generation of the side follows from the open past construction of [excess limits](excess-limits.md). For these targets that past equals $Q$ since all points of $Q$ have bounded deficit and every exterior point has $f_i=L_i\to\infty$. Alternatively take limits of causal paths to the cofinal targets. Thus the cut is covered by finitely many Lipschitz graph pieces. Its blow-up at area almost every point is the plane cut of one or two opposite null directions. In future Gaussian time the time graph divided by the spatial scale tends to $z_3$ or $|z_3|$, respectively, with $Q$ below.
* The positive limiting measure from the first equality of (8) is supported on the cut, since $b$ is locally $W^{1,1}$ in the interior. Its mass on balls of radius $r$ is $O(r^2)$ by a cutoff in (7) and boundedness of $V$. At cut-area almost every point the term involving $\mu$ scales to zero after division by $r^2$ by differentiation of measures, since $\mu$ gives the cut zero mass.
* Only almost everywhere control of $V$ is needed for its blow-up. At good points approaching the cut the velocities in (6) have diverging boost, so the normalized limits are generator directions. For a pair of opposite directions the sign of the third coordinate selects the direction on that side. Otherwise a short normalized geodesic step would land strictly above the limiting graph. Thus $\mathbf1_{B_Y}V$ in the rescaled coordinates converges in local $L^1$ to $-\mathbf1_{z_3>0}e_3$ or $-\operatorname{sgn}(z_3)e_3$. Testing the derivative gives multiplicity one or two, as in (11) of the slope note. In particular no continuity of the clock at exceptional starting points has entered the argument.

The same argument with $\varphi(s-b)_+$, using (5), gives for almost every $s$ the flux identity
$$
 \int_{\partial^*\{b<s\}}\varphi\,\frac{|Db|}{\nu}\,d\mathcal H^2
           =\int_{\{b<s\}}\varphi\,d\mu+
                    \int_{\{b<s\}}V(\varphi)\,d\mu_Y .               \tag{9}
$$
Here sublevels are on $Y$ with $b=+\infty$ off $B_Y$, $\partial^*$ is reduced boundary and the integrand uses the almost everywhere differential on $B_Y$. To justify (9), integrate in $s$ from zero and use Sobolev coarea for the global truncations in (5) and Fubini. Coarea assigns no measure on almost every reduced boundary to the exceptional volume-null sets of the differential or of (6), or to the cut. Use the ordinary almost everywhere representative for the spatial integrals and the pointwise limit on the right against $\mu$. On these reduced boundaries $|Db|/\nu\to1$ uniformly up to null sets as $s\to\infty$, by (6) and local boundedness of the clock in the interior. With $\varphi=1$ first, the areas therefore have an essentially bounded tail. Removing the weight and passing to the limit proves convergence of the reduced boundary area measures to $m\,\mathcal H^2|_{Y\cap\partial Q}$ outside a null set of heights. Use a countable dense family of continuous tests by smooth approximation on a fixed compact neighborhood. In the less regular setting here this statement deliberately uses perimeter measures.

An additional consequence of (5) is blow-up of $b$ on approach to almost every cut point in area. Indeed the trace of $\min(b,s)$ on each Lipschitz piece of the cut is $s$, by the trace theorem, since each approximant has that trace. At almost every cut point the averages of its absolute difference from $s$ over spatial balls tend to zero. This is the approximate-limit form of the Sobolev trace theorem applied on both sides of a Lipschitz graph. Take all positive integer $s$. If points approaching such a $q$ had $b$ bounded by $C$, choose $i$ increasing so their $f_i$ are bounded by $C+1$. Their maximizing segments to $y_i$ have a short normalized limit from $q$ in $\overline Q$. It is null and on the side. At a fixed short positive normalized time along it, all strictly earlier points on $Y$ have $b\le C+1$ by the distance comparison and pointwise convergence. The spatial past of this fixed null step contains a region with half-space density at $q$ by the smooth short cone. This contradicts the trace for $s>C+2$.

## 4. A lower bound independent of the location of the time band

For any fixed $a,T$ as in §1, use $y_i=\gamma(i)$ and start the maximizing segments on $Y$. A foot with $0\le f_i<T$ contributes through
$$
                       a<r<a+T-f_i .
$$
Its entire contributing segment lies in $Q$ with $a<\tau<a+T$. Indeed $\tau\ge r$ and $\tau\le f_i+r$ by concatenation. All such segments are disjoint, and the cubic Jacobian ratio tends to one uniformly for these parameters. Consequently, by (5),
$$
 \begin{split}
         V_Q(a,T)&\ge \int_{B_Y}(T-b)_+\,\nu\,d\mu_Y\\
                 &=\int_0^T\left(\int_{\{b<s\}}\nu\,d\mu_Y\right)ds .
                                                                     \tag{10}
 \end{split}
$$
For passage to the limit one can truncate $f_i$ first at $T+1$, so the gradients converge in $L^1$ on the whole support of the weight. The right side is independent of $a$. By (8) with $\varphi=1$ its ratio to $T^2$ tends to $A_*(Q,Y)/2$. Take the supremum over $Y$ *after* this limit to prove (2). This completes the proof of Theorem 1. $\square$

Thus finite volume in a dependence domain with compact initial base is a finite-height condition. Infinite volume in such a region forces a complete family of timelike rays as in [complete rays](complete-rays.md), with the noncontracting horizon of [excess limits](excess-limits.md) for a subpast of infinite height. A finite-height singular observer may still exist there. These conclusions are unrelated to assuming that finite spacetime volume gives a smooth extension.

## 5. Checks on the scope and exponent

Here is a nonvacuum test in which **all** the conditions in (1) occur. It shows that timelike convergence alone does not give a universal power improvement from $T^2$ to $T^{2+\delta}$. Let $0<e<1/3$, $p=1+e$ and use
$$
         -dt^2+t^{2p}dx^2+t^{2e}h_F,\qquad
           t>0,\quad x\in\mathbb R ,
$$
where $F$ is a flat two-torus of area one, or a round two-sphere of area one. The initial slice is $t=1$ and $\tau=t-1$ above it. Constant time sections are Cauchy by the speed bounds in closed positive time intervals and spatial completeness. In an orthonormal frame the diagonal Ricci entries for the torus are
$$
      t^{-2}\big(e-3e^2,\ 3ep,\ 3e^2,\ 3e^2\big).
$$
For the sphere add $4\pi t^{-2e}$ in the last two directions. Thus timelike convergence is strict. Even the dominant energy condition holds for the Einstein tensor. In the flat-fiber case the energy density and principal pressures times $t^2$ are $(2e+3e^2,2e-3e^2,-e-3e^2,-e-3e^2)$. The added sphere terms increase the density and decrease the longitudinal pressure by equal amounts, leaving the transverse pressures unchanged.

For the vertical ray at $x=0$ its past has $|x|<t^{-e}/e$. The upper bound follows by integrating $t^{-p}$ and the strict converse follows by spending a finite interval moving longitudinally, then using the unlimited late transverse travel $\int^\infty t^{-e}dt$. In fact every endless future causal curve has a limiting $x$ coordinate. Its chronological past is the same region translated by that limit. For the lower inclusion one may first reach that longitudinal limit, use transverse travel to approach the desired fiber point, and allow for the final longitudinal error. More explicitly, for a start with strict slack choose a late time at which maximal-speed longitudinal travel would exceed the total needed displacement by a fixed margin. To reach the successive targets, do the *entire* longitudinal displacement, including the small endpoint error, by this fixed time. The remaining transverse displacement is uniformly bounded in $h_F$ and reachable afterward. This also proves minimality. Direct calculation gives
$$
     A_*(t)=2t^{2e},\qquad
      V_Q(a,T)=\frac{(1+a+T)^{2+2e}-(1+a)^{2+2e}}{e(1+e)}.
$$
The infimum over $a$ occurs at zero, and $e$ can be arbitrarily small. This example has neither the vacuum equation nor the marked asymptotic geometry.

For a direct check of (8) at $t=1$, let $P\ge0$ now denote a conserved longitudinal momentum magnitude. Suppressing the fiber, the spatial displacement and the limiting deficit along the maximizing ray are
$$
 x(P)=\int_1^\infty \frac{P t^{-2p}}{\sqrt{1+P^2t^{-2p}}}\,dt,\qquad
 S(P)=\int_1^\infty\left(1-\frac{1}{\sqrt{1+P^2t^{-2p}}}\right)dt .
$$
These formulas follow by optimizing the concave proper-length integrand under a fixed longitudinal displacement. For a finite target time use the two integrals up to that time and choose the unique momentum matching the displacement. These momenta decrease to $P$ by monotonicity and convergence on compact momentum intervals. Any fiber adjustment costs asymptotically zero proper time. For instance perform it at coordinate speed $O(1/R)$ on the second half of a trip to time $R$, keeping the longitudinal law. The extra cost is $O(R^{2e-1})$. Hence $b(x(P))=S(P)$. Differentiating gives $S'=P x'$, $x'>0$, $x(P)\uparrow1/e$, and $S(P)\to\infty$ by testing $1\le t\le P^{1/p}$. Therefore
$$
   0\le \int_{\{b<S(P)\}}\nu\,d\mu_h-2S(P)
          =2\int_0^P(\sqrt{1+z^2}-z)x'(z)\,dz\le 2/e .
$$
The predicted slope is two. In the isotropic flat product $-dt^2+dx^2+h_F$ with flat fiber, by contrast, a bounded initial interval times $F$ has a finite triangular domain with volume equal to the square of its half-length. No complete observer stays there.

[The checks](check_complete_rays.py) test these identities, the time-band inequality and losses of compactness in scalar models. None establishes a power bound or the existence of such an observer for the large-data vacuum problem.
