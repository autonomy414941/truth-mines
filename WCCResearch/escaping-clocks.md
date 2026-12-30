# Two families of terminal rays forced by a clock escaping at bounded height

**Research proof for audit, 30 December 2026.** This tests a possible lack of proper-time control in a finite-height dependence domain. We show that a clock keeping even a fixed positive amount of proper time after leaving every compact comparison forces both timelike and null terminal directions with nonvanishing point Jacobians. The null conclusion uses positive **volume in the initial slice**. The timelike conclusion includes complete collapse of all three transverse directions of the calibrated congruence, proved in [the companion calculation](clock-cones.md).

## 1. A family of pasts

Use the fixed or varying setting of [finite shadows](finite-shadows.md), in four-dimensional vacuum. Let the initial slice $\Sigma$ be connected and noncompact, and the initial marking fixed. Consider smooth future unit timelike arcs
$$
     y_i:[0,L]\to I^+(\Sigma),\quad L>0,\qquad
     J^-_i(y_i(L))\cap\Sigma\subset K,\quad \tau_i(y_i(L))\le H,      \tag{1}
$$
for fixed compact $K$ and finite $H$. Suppose **their starting events** escape all compact comparisons. All the other events do too, by the backwards margin. For instance, if the supremum of proper lengths remaining outside arbitrarily large compact comparisons with (1) did not tend to zero, we could take such arcs by maximizing and shortening. A common bound $V_*$ for the past volumes above $\Sigma$ follows from the normal estimate (1) of [complete rays](complete-rays.md). Use the volume tightness (3) of the finite shadows paper.

After subselection there are nested limiting open pasts $P_s$ for **all** $s\in[0,L]$ in the sense of that paper. Indeed the indicators at countably many dense comparison events are nondecreasing in $s$. Take convergence of their thresholds, then diagonalize at the countably many resulting thresholds themselves and at the endpoints. Apply the past construction for each $s$. Membership in the resulting pasts is jointly measurable in $s$ and the event by the countable construction. Write
$$
  B_s=P_s\cap\Sigma,\quad u_s(p)=\sup_{q\in P_s} d(p,q),\quad
            H_s=H(P_s),\quad V_s=\operatorname{vol}(P_s^+).
$$
The $B_s$ are nonempty with closures in $K$. We have
$$
        u_t(p)\ge u_s(p)+t-s\quad(p\in P_s,\ s<t),\qquad
                         H_t\ge H_s+t-s.                            \tag{2}
$$
For the first assertion concatenate to the arcs at finite $i$ and pass to the limit at almost every spacetime point above $\Sigma$ by the strong local convergence for $s,t$. To extend the assertion to all such $p\in P_s$, approach $p$ from the timelike future inside $P_s$ along good points. Use lower semicontinuity of $u_s$ and the past inequality for $u_t$. For points earlier than $\Sigma$ one may first concatenate through the slice. Indeed by future extension inside the approximating pasts, each point of $P_s$ before $\Sigma$ has a causal continuation in $\overline{P_s}$ through $\Sigma$, using compact slab comparison. A path of positive length from $p$ ending before the slice can therefore be continued with arbitrarily small loss to an interior point on the slice. The same argument through a point on the slice applies to paths ending later, using approximation on the null side. This gives the asserted inequality there too. The second assertion follows immediately from the height convergence.

By [the cone speed bound](cone-volume.md), for $0\le s<t\le L$,
$$
       6\sqrt\pi\,(V_t-V_s)
           \ \ge\ \int_s^t\operatorname{Per}_\Sigma(B_b)^{3/2}\,db
           \ \ge\ (I_\Sigma)^{3/2}|B_s|(t-s).                      \tag{3}
$$
Here $I_\Sigma$ may be replaced by the relative infimum of the full isoperimetric ratio for sets in a fixed compact neighborhood of $K$, which is positive. Use convergence of the cut indicators almost everywhere, lower semicontinuity of perimeter in smooth local metrics, Fatou and volume convergence. Thus the pasts have strictly increasing volumes and heights. No minimality is assumed.

## 2. Timelike directions

At almost every $(s,x)$ with $0<s<L$, $x\in B_s$, use the timelike maximizing ray of [finite shadows](finite-shadows.md) for $u_s$ from $x$, of lifetime $\ell_s(x)=u_s(x)$. Write $A$ for its point Jacobi tensor with $A(0)=0$, $A'(0)=I$ on the parallel orthogonal three-space, and put
$$
                   \alpha_s(x)=\lim_{t\uparrow\ell_s(x)}\det A(t).
$$
This limit exists since $\det A(t)/t^3$ decreases and is positive until the end. For $p>2$ define
$$
            C_p=4\pi\int_0^\infty(\cosh r)^{-p}\sinh^2r\,dr .
$$
Write $a_s(x)=\partial_s u_s(x)$, which exists and is finite almost everywhere by monotonicity, and is at least one on the positive set. Then
$$
       \int_{B_s}\frac{\nu_s(x)}{a_s(x)^p\alpha_s(x)}\,d\mu_\Sigma(x)
                   \le C_p \quad\text{for a.e. }s,                  \tag{4}
$$
where $\nu_s=\sqrt{1+|D^\Sigma u_s|^2}$. In particular $\alpha_s>0$ almost everywhere. All these assertions hold on any fixed later smooth spacelike Cauchy slice, locally and then by exhaustion. The constant in (4) does not depend on the slice. A single $p$ suffices for positivity.

Here is a direct proof. Put $u_{i,s}=d_i(\cdot,y_i(s))$. The finite-shadow convergence of $u_{i,s}$ and its spatial differential on each fixed compact patch holds in measure in the product of $ds$ and spatial volume, by bounded convergence of exceptional measures. Use a subsequence with almost everywhere convergence on a countable exhaustion of patches. For almost every pair of positive limiting distance the limiting ray and its compact prefixes then agree with the limit of the actual maximizing segments. This follows also from the proof with (6) of finite shadows for each fixed $s$ where the almost everywhere convergence holds. All ray maps and Jacobians used here are measurable by the gradient formula, smooth flow on its open domain, and rational compact prefixes. The same assertion holds in the product with spacetime volume, by using temporal slices and Fubini.

At a regular pair with $u_{i,s}>0$ set
$$
  a_{i,s}=-\mathbf g_i(\dot\gamma_{i,x}(u_{i,s}),\dot y_i(s))
                    =\partial_s u_{i,s},\qquad
             \alpha_{i,s}=\det A_{i,x}(u_{i,s}).
$$
First variation gives the derivative. The density on the past unit hyperboloid at $y_i(s)$ of arrivals from the cut is $\nu_{i,s}\,d\mu_{Y_i}/\alpha_{i,s}$. This is the polar slice formula of [expansion excess, §2](expansion-excess.md). The reversed point determinant equals the forward one by the Jacobi Wronskian. The regular directions are counted at most once since the cut is acausal. Thus (4) holds at finite $i$ on the positive set on any fixed compact patch, using $\cosh r=a_{i,s}$ in the rest frame of the receiver. The full hyperboloid integral is $C_p$. Monotonicity of the normalized determinant and convergence at every proper prefix give
$$
                        \limsup_i\alpha_{i,s}(x)\le\alpha_s(x)       \tag{5}
$$
almost everywhere on the positive set.

For precision in passing the derivative weight, the nonnegative measures of the $s$ derivatives of $u_{i,s}(x)$ on the product converge weakly locally to the $s$ derivative measure of $u_s(x)$ by distributional convergence and monotonicity. The densities on the positive sets agree almost everywhere with the displayed angles. The absolutely continuous part of the limiting measure has density $a_s$ by one-dimensional differentiation and Fubini. In detail the disintegration over $x$ is the family of one-dimensional derivative measures, by testing products. Their singular parts are carried on sets of zero Lebesgue measure in each time fiber, for instance the measurable set of infinite upper symmetric density.

We record the lower semicontinuity used here. If $m_i$ are these measures, $f_i$ their densities, $m$ the limiting measure with density $f$ of its absolutely continuous part, and $c_i\ge0$ have $\liminf c_i\ge c\ge0$ almost everywhere, then on a precompact open product $O$,
$$
             \int_O c f^{-p}\le\liminf_i\int_O c_i f_i^{-p}.        \tag{6}
$$
Use zero for a zero coefficient, and infinity for positive coefficient at zero. First bound the coefficient $c$ by truncation. For nonnegative continuous compactly supported $v$ use the scalar inequality
$$
      c_i f_i^{-p}\ge (p+1)c_i^{1/(p+1)}v^{p/(p+1)}-p f_i v .
$$
Use Fatou for the first term and subtract $p\int v\,dm_i$. The supremum of the resulting lower bounds in the limit is the left side. Indeed use bounded measurable $v$ vanishing on a carrier of the singular part of $m$, and approximate in $L^1$ for the sum of the coordinate volume and $m$ by nonnegative continuous compactly supported functions with the same bound. The fractional powers converge in $L^1$ on compact sets by Hölder. The pointwise optimizer $c f^{-p-1}$ on $f>0$, clipped above at increasing bounds, and the upper clipping bound at $f=0<c$, recover the integral by monotone convergence and exhaustion. This proves (6) after removing the truncation.

Apply (6) with coefficients $\nu_{i,s}/\alpha_{i,s}$ times the smooth volume conversion, zero off the positive set, using (5). Integrate the finite estimate over arbitrary open time intervals, then differentiate in time and exhaust in space. This proves (4). For a simpler quantitative consequence, hyperbolic balls with $\cosh r\le R$ have volume at most $2\pi R^2$. The set with $a_{i,s}>R$ has product measure at most $H|K|_i/R$ on the marked slice. Consequently for $R\ge1,\delta>0$,
$$
     |\{(s,x):x\in B_s,\ \alpha_s(x)<\delta\}|
               \le H |K|/R+2\pi L R^2\delta .                       \tag{7}
$$
Here use Fatou on the strict sublevel by (5), restricted at finite $i$ to the positive set. This implies integrability of all powers $\alpha_s^{-b}$ on that product for $0<b<1/3$. The stronger weighted radial estimate and the full transverse conclusion are in [clock cones](clock-cones.md).

## 3. Null directions on a set of positive spatial volume

Use the clipped reception times $S_i:\Sigma\to[0,L]$ of [cone volume, §2](cone-volume.md), with active set $D_i=\{0<S_i<L\}$. At almost every $x\in D_i$ let $\ell_i$ be the affine length to reception, normalized by initial energy one, and $b_i$ the point screen area at reception divided by $\ell_i^2$. Extend $\ell_i$ and $b_i$ by zero elsewhere. Then $S_i\to S$ in $L^1$ and almost everywhere after subselection, where
$$
             S(x)=\int_0^L {\bf1}_{\{x\notin B_s\}}\,ds .
$$
Use the cut indicator convergence for each $s$ and Fubini, taking differences from the constant $L$ outside $K$. In fact $S-L\in W^{1,1}(\Sigma)$ and $DS_i\rightharpoonup DS$ in $L^1$. Put
$$
              D_*=\{0<S<L,\ |DS|>0\}.
$$
Then
$$
      0<L I_\Sigma |B_0|^{2/3}
          \le\int_{D_*}|DS|\,d\mu_\Sigma
          \le(4\pi L)^{1/3}\big(3(V_L-V_0)\big)^{2/3}.             \tag{8}
$$
At almost every $x\in D_*$ the future null geodesic starting with
$$
                K_x=T_\Sigma-D^\Sigma S/|DS|
$$
is future inextendible, achronal, of finite affine lifetime $\ell(x)$, and stays on $\partial P_{S(x)}$. Its chronological past has initial closure in $K$. For its point screen tensor $A_x$ let $b(x)=\lim_{t\uparrow\ell}\det A_x(t)/t^2$. We have $\ell_i\to\ell$ in $L^1(D_*)$ and
$$
       \int_{D_*}\ell\le3(V_L-V_0),\qquad
       \int_{D_*}\frac{|DS|^3}{b\,\ell^2}\le4\pi L.                  \tag{9}
$$
In particular $b>0$ almost everywhere there.

**Proof.** The affine lengths are uniformly integrable in the initial marking. They have bounded integrals by [cone volume, (6)](cone-volume.md). Through any fixed compact temporal comparison their elapsed affine lengths have a common upper bound by the temporal geodesic estimate and initial normalization. Thus if $\ell_i$ exceeds twice this bound, the last half lies entirely in the escaping tail, by the no-return comparison from §1. Formula (9) of cone volume gives
$$
           \int_{\{\ell_i>2C_A\}}\ell_i\,d\mu_{\Sigma,i}
                \le24\,\operatorname{vol}_i
                    (I^-_i(y_i(L))^+\setminus\{\text{through }A\}).
$$
This suffices by (3) of finite shadows. The individual early terms are integrable. Formula (7) of cone volume then gives uniform integrability of the spatial differentials. Weak compactness in $L^1$ and the distributional limit identify their weak limit. The upper bound of (8) follows by lower semicontinuity. For the lower bound the weak differential vanishes almost everywhere on the two extreme levels. Apply Sobolev coarea and the full isoperimetric inequality to $\{S<s\}$ for $0<s<L$, which contains $B_0$ and is contained in $K$ up to null sets. In particular $D_*$ has positive spatial volume. Up to null sets these sublevels coincide with $B_s$ for almost every $s$ by Fubini.

Take an approximate differentiability point $x\in D_*$ where $S_i(x)\to S(x)$, the connectors are regular once active, and $DS$ is the approximate differential. Any limiting spatial unit direction $n$ of the initial connectors has the following property. If $q$ is a sufficiently short positive point on the limiting null geodesic from $x$ with velocity $T_\Sigma+n$, then almost every $z\in I^-(q)\cap\Sigma$ satisfies $S(z)\le S(x)$. Indeed all the connectors escape, so they persist through this step and any such fixed predecessor precedes the corresponding receivers. At $x$ the local null cone from $q$ cuts the slice transversely, with the interior on the side $\langle n,v\rangle>0$ to first order. Approximate differentiability tested in cones within that half-space implies $DS(v)\le0$ there. Thus $n=-D^\Sigma S/|DS|$. This proves convergence of the initial directions, without assuming strong convergence of the reception gradients.

By compact comparison, every existing proper prefix of this ray is the limit of connector prefixes. Indeed if reception occurred on a fixed existing compact segment, it would violate escape. The ray is achronal by persistence of any timelike shortcut. A maximal affine interval of a causal geodesic gives a future-endless path by the local temporal estimate. Its limiting lifetime $\ell$ satisfies $\ell\le\liminf_i\ell_i$, so it is finite almost everywhere with the integral bound in (9). All its chronological initial predecessors belong to $K$ by strict comparison.

For the assertion on the side, outside a countable set of $s$ the limiting past $P_s$ is the union of $P_t$ for $t<s$ and is the interior of the intersection of $\overline{P_t}$ for $t>s$. Indeed away from the countably many thresholds of the dense points of §1, any strict chronological test inside one of the differences would give a dense point with that threshold. In detail for a point in $P_s$ choose a strictly later dense point in $P_s$, hence included before $s$ too. For a point interior to the indicated intersection, use two successively later dense points still inside it. The first of those is then included for all $t>s$, hence also at $s$, proving the reverse containment. The closure of $P_s$ equals that intersection of closures, by moving each candidate point slightly to its timelike past. The exceptional levels have null inverse image in $D_*$ by the level-set property of weak derivatives. At all remaining levels $s=S(x)$ the limiting prefixes lie in $\overline{P_t}$ for every $t>s$, by comparison with $y_i(t)$. None lies in $P_t$ for $t<s$, by the order of reception. Use countably many $t$ and compact inclusions. This proves the side assertion.

Fix $0<h<1$ and call an active foot bad if by time $(1-h)\ell_i$ its connector has left the comparison through $A$. By the last-fraction bound (9) of cone volume, the integral of $\ell_i$ over these feet has limsup tending to zero as $A\to\infty$, for each $h$. For good indices at almost every fixed $x\in D_*$, every limit of $(1-h)\ell_i$ is at most $\ell(x)$ by compactness of the corresponding segments and the uniform temporal velocity bounds. Such good durations are bounded for fixed $A$. On $D_*$ the lengths are bounded below for large $i$ whenever active by a fixed small collar and escape. Also $D_i$ contains each such point eventually. Thus $(1-h)\ell_i\le\ell+o(1)$ in the sense that the positive part of the error tends to zero in measure. Let $h\downarrow0$, using the $L^1$ bound. Together with the pointwise liminf and uniform integrability this proves strong $L^1$ convergence on $D_*$.

Take a further subsequence with almost everywhere convergence there. Compact prefix convergence and monotonicity of normalized area give $\limsup b_i\le b$. For every bounded measurable test vector field $X$ supported in $D_*$, Hölder and cone volume (6) give, after passage to the weak limit,
$$
       \left|\int DS(X)\right|
         \le(4\pi L)^{1/3}
                    \left(\int |X|^{3/2}\ell\sqrt b\right)^{2/3}.   \tag{10}
$$
For the right side use strong length convergence and reverse Fatou with the limiting integrable length, since $0\le b_i\le1$. Smooth convergence of the slice measures and metrics changes none of these limits. This inequality forces $DS=0$ on the zero set of $\ell\sqrt b$ and gives the second estimate in (9) by $L^{3/2}$ duality in that weighted measure. This finishes the proof. $\square$

## 4. Late sections and tides

For a background smooth Cauchy foliation with initial level $\Sigma$, let $Y_n$ be its positive integer cuts. Almost every $s$ satisfies
$$
                   \operatorname{Per}_{Y_n}(P_s\cap Y_n)
                                     \longrightarrow0.             \tag{11}
$$
In fact, for $n\ge N$ all these perimeters have a common measurable majorant $g_N(s)$ with
$$
       \int_0^L g_N(s)^{3/2}\,ds
             \le6\sqrt\pi\,\operatorname{vol}
                     (P_L\cap I^+(Y_N)).                            \tag{12}
$$
For fixed $N$, in the past cones of $y_i(s)$ retain the maximum of the area Jacobian along each ray **above the compared cut** $Y_N$. On this use of (5) of cone volume, for varying data it suffices to stop a ray at first cut point or at that compared spatial patch. More precisely, the backward portion in the past of the vertex and above $\Sigma$ reaches $\Sigma$ or a null cut. It is reached from $K$ because the vertex has initial shadow in $K$. All such curves from $K$ to the vertex cross the compared $Y_N$ exactly once, with the larger backwards margin ruling out any return. Keep only the uncut portion before that crossing in the past direction. The integral of (3) of cone volume on these portions over the receiver parameter counts disjoint swept regions outside the comparison through $N$, by the null change of variables in its proof. It is bounded by the tail of the largest past there. That tail converges to the volume on the right of (12) by total-volume convergence and compact convergence below $Y_N$. Use the liminf in $i$ of these integrated sky maxima at each $s$ for $g_N$. They are measurable by the geodesic flow and closed pre-cut conditions. For each fixed $n\ge N$ the area formula bounds all corresponding cut perimeters on compact subpatches, so lower semicontinuity and exhaustion give the claimed majorization. Fatou proves (12). The right side tends to zero. Taking the countable supremum of the indicated perimeters over $n\ge N$ proves (11).

Finally, both types of terminal rays found here obey
$$
             \int_0^\ell t(1-t/\ell)
                     |A'A^{-1}-{\rm Id}/t|^2\,dt<\infty.             \tag{13}
$$
This follows from positivity of the limiting point determinant, vacuum and the identity (4) of cone volume by monotone convergence. In a parallel frame, $r=\ell-t,\ z=\log(\ell/r)$, the scaled tidal matrix $r^2\mathcal R(t)$ has finite $H^{-1}$ norm on $z\ge1$. Indeed $F=r(A'A^{-1}-{\rm Id}/t)\in L^2(dz)$ there. The Riccati equation gives
$$
            r^2\mathcal R=-\partial_z F-(1+2r/t)F-F^2 .
$$
The last term is in $L^1$, which pairs boundedly with the one-dimensional $H^1$ space. This condition allows unbounded pointwise curvature.

The contrapositive can be used at a residual center for **arbitrary** nearby sequences. For example if outside a null set of initial spatial points every finite-affine terminal null ray of bounded shadow and height has vanishing point determinant, there are no arcs (1) escaping the comparisons. The same conclusion follows from the absence of a positive-volume family of the indicated timelike directions. Thus remaining proper times are uniformly small in the tail for shadows within these bounds, and [finite shadows, §5](finite-shadows.md) gives the stronger continuity conclusion. The height restriction can be localized by [the fixed core test](core-dichotomy.md) when its finite branch holds. Each indicated ray has a TIP of compact trace, so in a maximal vacuum development the variation divergence from [#1826](https://github.com/tomato414941/truth-mines/pull/1826) still applies to its past. Neither (13) nor that divergence excludes these rays. In particular the test does not establish the generic affine conclusion at infinity.
