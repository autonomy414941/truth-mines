# An affine duration bound for moving incoming fronts at a large top point

**Research argument for audit, 29 December 2026.** This proves the moving-cut step used in [large-enclosures.md](large-enclosures.md). It uses the existing comparisons for **individual** vertices and the spacetime harmonic graph estimates on compact regular pieces. The incoming receivers here can belong to a different, nonspherical enclosing domain in every experiment. There is no change of the initial marking adapted to that domain. In particular there is no bound on high derivatives of its rim. We need only an integrated upper bound on reciprocal incidence. For that bound on a whole disk, two earlier spacelike seams can be taken in a fixed ratio.

## 1. Inputs and result

Use the notation of [large-enclosures.md](large-enclosures.md), §§3–5. Consider a sequence of successful enclosures with top labels $R\to\infty$ and length requirements tending to infinity. Suppose all the strictly generating points used above the fixed large outgoing $C$ satisfy the aperture bound (4) of that note, with a common constant. We use (5) there at **every fixed** earlier depth and physical disk size. At the cut with $C$ let $K$ be the incoming ruling velocity normalized by $-\mathbf g(K,P)=1$, and extend by affine transport in both directions along the ruling. Measure affine time $s$ from this cut.

**Theorem 1.** There is a fixed finite $T_*$ depending on the development, the reference $C$ and the aperture bound, such that any fixed $T$ for which these moving fronts generate strictly through $s=T$ on every fixed physical disk about the top, eventually along the sequence, satisfies $T\le T_*$. In particular the hypotheses are incompatible with the stated divergent length requirements.

We separate the optical inputs, all on paper, from their use.

* Take the known exterior estimates in [main-zoom, §2](main-zoom.md) and [the local metric comparison](main-plane-clock.md), §§1, 3. The spacetime is smooth at every point actually used.
* Use the *backward* assertion (2) of [main-plane-clock](main-plane-clock.md) for individual arbitrary vertices, the bounds preceding (9) and the identities (9) there. These use the fixed marked exterior, irrespective of the new front.
* Use the harmonic estimates of [main-incidence, §§3–5](main-incidence.md), from the spacetime harmonic mass inequality of [Hirsch, Kazaras and Khuri](https://arxiv.org/abs/2002.01534), on an achronal graph which equals the original end at infinity. We use the matching and vertex limits on regular null pieces and the integrated square-root bound as in [main-two-seams, §3](main-two-seams.md). The trace needed from a spacelike exterior is the local estimate of [main-plane-clock, §2](main-plane-clock.md). Below we verify the choice of graph, the small change in this trace estimate, the ruling bounds and the incidence calculation. We do **not** use the forward clock conclusion for spherical receivers as a statement about other receivers.

### Parameters

Write $D\to\infty$ for a window in $v$, the parameter called $B$ in main-plane-clock. Use
$$
           V=(v-R)/D,\qquad n=\exp_{n_*}(\sqrt D\,Z/R).
$$
On a specified outgoing sheet extend the incoming marking at $v=R$ along $P$. We also use $Y$ for this plane variable at the receiving cut on $C$. The receiving set will be $|Y|\le1$, with normalized Euclidean area $d\mu=dY/\pi$. Use any sufficiently large fixed $a$ and put
$$
      d=\int_{u_C-2a}^{u_C}2\Omega(u,R,n_*)^2\,du,\qquad
                          j=D^{3/4}.
$$
Thus $d\asymp a$, and $j$ will be the larger physical seam depth. Constants independent of $T$ below can be enforced by taking the large parameters after fixing $T$.

For clarity we can first choose each $D$, then go sufficiently far along the given sequence. Thus $D\le R^{9/10}$ and on $0\le b\le j+1$ in the earlier depth variable, for $|X|\le D^2$ in physical angular coordinates, (5) of the companion note holds with error as small as required, say below $D^{-20}$. The required post-crossing duration of the original experiment can be taken above $D^{20}$. The remaining errors in the known-side comparisons on these finite boxes can also be made arbitrarily small for each $D$. This is a subsequence argument by contradiction, with no rate assumption about a given sequence of experiments. The power comparisons below only concern the chosen subsequence.

On these boxes, changing from the $C$ marks to those at any seam along our incident rays is negligible in physical position. To see this write the normalized velocity at a cut as $L+D^q G_b+|dG_b|^2P/2$. Through the known region its pairings against $P,L$ have derivative bounded by $o_R(1)$ at bounded components for fixed $D$, by the frame estimates. Integrate over the fixed (at this step) parameter interval with a margin. In particular rays over fixed $Y$ disks as well as the larger anchor annuli below are close to the ordinary incoming direction, with physical transverse speed $O(D^{-20})$ plus arbitrarily small errors and $v$ speed of second order in the tilt. The same is true of all seams through $j$. This controls positions and directions. It does not require convergence of the derivatives of the velocity field.

Screen **areas** of the transported patches are comparable to $D\,dY$ throughout the tested intervals, with constants independent of fixed $T$. Indeed at $C$ this follows from the metric on the cut, which does not charge the derivative of its height along the outgoing null direction. The true sheet generates back through the known region and forward to the required test. The backwards affine distance in the $K$ normalization to the initial foot is much larger than $j+T$ on the chosen subsequence. For example continue the preceding fixed-box estimate another $D^3$ units to the past in the exterior at $v=R+o(1)$ and bounded angular displacements, choosing $R$ large after $D$. The forward distance is much larger as well by the energy bound (6) of the companion note. Raychaudhuri in both directions then bounds the absolute expansion by $C D^{-3}$ throughout the interval from the seam to $T$. Integration controls the area ratios. Changing a section along the rays adds only a multiple of the null velocity to its tangents. Equivalently one can use concavity of the square root of the screen area on the whole regular interval. Thus even transport between the two marking disks for purposes of integration is controlled. We need no separate screen exception for the moving front.

## 2. A fixed positive area of usable last contacts

Let $y=y(s,Y)$, $0<s<T$, $|Y|\le1$, be the events on the moving front. We have $R-o(1)\le\mathfrak v(y)\le R$, and their own $C$ marks are within bounded physical distance of any maximizing mark for $y$, by (4) of the companion note at their near-top $C$ contacts. The shift from $v=G_0$ to $v=R$ in this marking is negligible. Thus the backward input applies with $\rho=(\mathfrak v(y)-R)/D=o(1)$ and maximizing plane mark $Y_0=Y+o(1)$.

Define $G_y(Z)$ by writing the last $C_a$ label in the causal past of $y$ as $R-D G_y(Z)$. It is finite on fixed disks for large $R,D$. At regular contacts give the future null connector $k$ the normalization $-\mathbf g(k,P)=1$ there, let $\ell$ be its affine length to $y$, and write $b=-\mathbf g(k,L)/D$ at the contact. We claim there are fixed constants
$$
          0<q_-<q_+,\quad M,C_1,\delta>0
$$
such that for **each** $y$ as above a set of $Z$ of area at least $\delta$ in $|Z|\le M$ has a regular last contact with
$$
                       q_-\le G_y(Z)\le q_+,\qquad \ell\le C_1 .   \tag{1}
$$

Here are details to avoid any lower bound assumption on a limiting optical gradient. On fixed disks $G_y$ is uniformly bounded and Lipschitz, by the backward comparison (8)–(9) of main-plane-clock with $g_0=G_y+\rho$. Also $G_y(Y)=o(1)$ uniformly by its own $C$ contact and the maximum bound. In the limit $G_y(Z)$ is bounded below by a fixed positive number whenever $1\le |Z-Y|\le2$. Indeed it is nonnegative. A subsequence with deficit tending to zero there would have connectors crossing $C$ with label $v'=R-o(D)$, by monotonicity of $v$ before the crossing and the maximal initial label. The known-strip speed bound in the plane coordinates forces the crossing mark to be $Z+o(1)$. But (4) of the companion note gives distance $o(1)$ in these coordinates to $Y_0$, a contradiction. All marker changes here use transport only over intervals of length $O(D)$ near label $R$. For instance the physical shift of the incoming angle along $P$ is $O(R^{-1+\xi})$ per unit $v$, so the effect is negligible in these plane coordinates.

Use the radial segments of length one from $Y$ in the $Z$ plane. By uniform Lipschitz continuity, on a subset of positive area the gradient must have magnitude bounded below while the values are bounded away from zero. Explicitly, if at radius one $G_y\ge4c$, take the rise between levels $c$ and $2c$ on almost every radial segment. The net rise is $c$, so the part with radial derivative at least $c/2$ has length at least $c/(2L_0)$ for a common Lipschitz bound $L_0$. Its radius is at least $c/(2L_0)$ for large indices. This gives a common area lower bound. At almost every such point the contact is regular and $b=2|\nabla G_y|_\gamma^2$ with $\gamma$ uniformly close to $I$ as in main-plane-clock (9). The backward estimate there is
$$
                       \int_{|Z|\le M}
                   |(G_y+\rho)/\ell-b|\,dZ=o(1).
$$
Discard less than half the obtained area to bound $1/\ell$ below by a fixed positive number. This proves (1). The constants can depend on the chosen fixed $a$, the exterior and aperture bounds. They are independent of the availability time $T$.

## 3. A seam with the correct exterior side

Fix one emitter $x=C_a(R-Dq,Z)$ with $(q,Z)$ in the box in (1). We need a harmonic first-arrival graph containing the indicated hits on the actual test front. It suffices to include any fixed finite collection of compact regular patches and the known anchoring patches below, with uniform estimates independent of the collection. We give the construction.

On $C_j$ take a smooth graph $v=\widetilde G$ equal to $G_j$ on the physical disk $|X|\le D$ and $R$ outside $|X|<2D$, using a smooth cutoff on $G_j-R$ in between. It lies on or after the first arrival of the original forbidden exterior on every ruling since $G_j\le R$. Moreover it differs from $R$ by at most $C D^{-20}$ in value and physical first derivative. The central patch contains the seam points of all required receiving and anchoring rays. Use the graph as the rim of a new spacelike Cauchy surface. Prescribe its unbounded side by the ordinary connector of [main-restart, §2](main-restart.md), with the following small adjustment at the seam. In outgoing angular marks on $C_j$ carried by $L$ off it, on the first unit interval use
$$
       u=u_C-2j-2(v-R)+2(\widetilde G-R)\,\chi(v-R),
                        \qquad v\ge \widetilde G .                  \tag{2}
$$
Here $\chi$ is one near zero on both sides and zero beyond the unit interval. The perturbation is small in the physical Lipschitz norm. At the starting edge $u=u_C-2j$, and $u$ decreases outwards. With incoming angular coordinates one first expresses the seam graph in those coordinates at its variable $v$. This is a smooth small-slope change since the fixed-$v$ metrics are comparable and the shift is small. Either description gives a connector uniformly spacelike, agreeing beyond the unit interval with the usual slope-two connector and then the original end. It stays at $v\ge R-o(1)$.

For details on acausality, on the perturbed unit portion the radial slope is bounded away from both null slopes and the physical angular derivative is $o(1)$. If two points there were causally related, optical order would require $\Delta v,\Delta u\ge0$. The graph equation would give $\Delta u+c\Delta v\le o(1)$ times physical angular displacement, whereas the exterior speed estimate bounds this displacement by $C\sqrt{\Delta v\Delta u}+o(1)\Delta v$. The points must coincide. The same proof covers comparisons just across the gluing interval. With the rest of the connector or the initial end use the opposite strict optical orders. The emitter and this exterior are acausal to each other since they have opposite strict orders in $u,v$ and the exterior region is past saturated. The compact margin allows a small disk about $x$ in the prescribed compact part of the Cauchy surface. As in [main-two-seams, §3](main-two-seams.md), extend a narrow collar on both sides of the rim and the small disk by the spacelike Cauchy extension theorem, and glue the prescribed connector to the compact side. The disk lies on that side. For instance its timelike projection cannot lie under the acausal prescribed exterior, and the projected seam separates the central side from infinity. To check the side one can project along a Cauchy threading as in main-restart. The connector with (2) is isotopic through spacelike, acausal connectors to the original one by scaling the perturbation to zero, with strict optical separation from $x$ throughout. The side is the original compact one. The resulting proper local diffeomorphism to the initial slice is unchanged at infinity and gives a Cauchy graph.

The following inclusion check is useful when the old domain has holes or extends across the initial sphere of $C$. Any path from the new prescribed exterior to a tested point after $C_j$ must cross $C_j$. At that crossing it cannot be below the new rim on its outgoing generator. Otherwise the path followed by the generator to the rim would causally connect two points of the new Cauchy surface. The equality case is possible only for a path starting at that rim point. Thus the crossing is on or above $\widetilde G$, and hence in the causal future of the **old** initial exterior. On the central patch the actual old rays start at the new rim and remain on its incoming frontier through the tested hits, since a timelike arrival from the new exterior would give one from the old. More explicitly an arrival strictly above the original first hit on $C_j$ is chronological from the original exterior by bending. For equality use the coincident start on the new rim. Strict regularity at the hits on the receiving front follows from continuation of these central rays on the true boundary through slightly later points. In particular there is no need for a new spherical front to generate past the original crossing. This argument also applies to the known-side anchors after $C_j$.

Use the lower of the first future arrivals from the new closed exterior and from $x$, truncated at a sufficiently high Cauchy time. This includes the regular incidence pieces with both null legs, and a small full cone at $x$. A common incoming collar can be retained. On the central patch it has length at least $c j$ by the optical gap in $u$ from the seam to $x$ and regular generation. Elsewhere a short regular collar at fixed geometry suffices for the trace construction. No bound on second derivatives of $\widetilde G$ is used uniformly.

## 4. A uniform reciprocal bound with a fixed ratio of seam depths

Let $\ell$ be the physical affine time of the connector from $x$ to a regular first hit of a receiving ruling and $k$ its affine velocity, normalized at $x$ as in §2. Define the positive numbers
$$
           \kappa=-\mathbf g(k,K)_{\rm hit},\qquad
                          Q_*=\ell\kappa/D .
$$
We claim
$$
          \int_{\text{regular hits},\ |Y|\le1,\ 0<s<T}
                                  Q_*^{-1}\,d\mu\le C_2,            \tag{3}
$$
uniformly on the emitter box of (1). Here the measured variable is the receiving label, with at most one first hit for each. $C_2$ is independent of $T$ once $D$ is taken sufficiently large depending on that fixed $T$.

### 4.1. The seam traces

Use two spacetime harmonic functions on the graph of §3 with asymptotic spatial slopes $+n_*$ and $-n_*$. Use the compression, smoothing and exhaustion order of main-incidence at each fixed geometry. In particular the traces are those obtained on the regular pieces after matching across the crease. The physical budget for each function is $\int |\mathcal H|^2/|Df|\le C$ with the graph volume element, independent of the compact modification of the Cauchy surface.

Write $U$ for the associated future nonnegative null covector. Set $P'$ to be the parallel translate on the receiving ruling of $P$ at its crossing of $C$, paired to $-1$ with $K$. Let $f$ be the seam scalar and $\alpha$ the limiting ruling derivative $U(K)$ there. Write $(p_+,l_+)=(1,0)$ and $(p_-,l_-)=(0,2)$ for the two reference pairs. On a disk of physical radius $C_3\sqrt D$ covering the receiving and anchor disks one has
$$
 \begin{split}
  \int_{\rm disk}\!
     \left((\sqrt{U(P')}-\sqrt{p_\pm})^2+
                      (\sqrt{U(K)}-\sqrt{l_\pm})^2\right)\,dA
                                &\le C_3' D^{3/5},\\
                \operatorname*{ess\,osc} f&\le C_3'\sqrt D .       \tag{4}
 \end{split}
$$
The constants with the disk subscript here may depend on fixed emitter ranges and $a$.

To verify the small seam adjustment in (4), start on the ordinary connector at $v=R+1$ and go in across the remaining interval. On the unchanged outer part the estimate preceding (6) of main-plane-clock gives the radial $L^2(d\Omega)$ errors of order $R^{-1/2}$ for the square roots relative to their varying angular Cartesian values. Across the modified unit strip take the same angular coordinates transported radially on the ordinary connector, continuing by the optical coordinates in (2) with a straightening of the bottom height. The induced metric and volume are uniformly comparable in physical units, with bounded first derivatives of the **parametrization** in the physical frame. In particular the basic frame-component bound (5) of main-plane-clock gives on the strip
$$
    |\partial r|\le C e+C R^{-1+\xi} H_0,\quad
    \int e^2\,dx\,dz\le C,\quad
    H_0=\sqrt{U(P)}+\sqrt{U(L)},\quad
                  r=\sqrt{U(P)}\ \text{or}\ \sqrt{U(L)} .
$$
Here $x$ denotes physical angular coordinates, $z$ a radial coordinate and $e=|\mathcal H|/\sqrt{|Df|}$. This follows by contraction of the ambient derivative bound with the tangent vectors and differentiating the ambient null frame, without differentiating the new unit normal of the connector. The derivative of either square root is legitimate by nullity and regularization as in that estimate. Cauchy–Schwarz through the unit strip costs at most $C/R$ in $L^2(d\Omega)$ from $e$, and the frame error is also $O(R^{-1+\xi})$ in that norm by integration. Thus the radial starting estimate used on the half balls of main-plane-clock survives. In particular the mean errors on physical half balls of radius $R^{3/4}$ are still $O(R^{-1/4})$, using the radial error over the corresponding angular disk and the angular variation there. The scaled half-ball Poincaré and trace estimate (6) there applies after the uniformly Lipschitz straightening, since the first derivative bound on the modified part has the same spatial weight as the old one. The sum of its errors down to $C_3\sqrt D$ is $O_{C_3}(D^{-1/4}+R^{-(1-\xi)/4})$. The scalar oscillation bound uses just these same half balls, the three-dimensional Hardy inequality and the first derivatives, as at the end of §2 there. Finally the change to $K,P'$ is negligible by §1. For example the square roots of the two null evaluations are lengths in the square-root variables of the ambient null covector, so a small frame change costs at most a constant times its size times $H_0$ for bounded frames. This proves the weaker powers in (4). Alternatively the bottom straightening can use only the extra strip below $v=R+1$ and the identity beyond, with a smooth transition of uniformly bounded norm. No bound for a horizontal derivative of $\alpha$ is needed.

### 4.2. Propagation and the two signs

Let $u_j$ be the actual affine time from the new rim to a tested hit or known anchor. Then
$$
                              u_j=j(1+o(1)) .                       \tag{5}
$$
Indeed in the known interval the arriving rays agree to the required accuracy with $L$ by §1. The exterior lapse satisfies $2\Omega\to1$ uniformly for $|u|\to\infty$, with bounded lapse and inverse on the remaining bounded interval. Integrate $2\Omega^2 du$ from $u_C-2j$ and allow the fixed additional $T$. This comparison is uniform in the considered rays.

Use the harmonic square-root estimate along the receiving null face, [main-two-seams, §3, (7)](main-two-seams.md), in physical units. Keeping the parallel frame, integration from the seam adds at most $Cj$ to a constant multiple of the first bound in (4), for the total squared errors at the regular hits. Indeed the derivative along each ray costs at most the integrated error of the square roots, by Cauchy–Schwarz with interval length at most $2j$. The integrated squared derivative is controlled by the common physical budget and the area comparisons of §1. The constant multiplying $j$ is independent of the disk size, $a$, the emitter and $T$ after the large scale choices. On regular pieces the compression errors vanish first at fixed geometry, in the adjusted frames of main-incidence. One obtains in particular
$$
   \limsup_{\rm comp}\int_{\rm hits} U_+(P')\,d\mu\le C,\qquad
   \limsup_{\rm comp}\int_{\rm hits} U_-(P')\,d\mu
                   \le C j/D+O_{a,q_\pm,M}(D^{-2/5}).              \tag{6}
$$
The same statements with area measure on any disjoint anchor set use the total error $Cj+O_{a,q_\pm,M}(D^{3/5})$ before division by area. They use a single graph at fixed $x$, even if there are many compact pieces.

Let $F_\pm$ be the respective scalar values at the emitter in the limiting vertex identities. At all regular hits, almost everywhere in the limiting trace sense,
$$
        \beta_\pm=(f_\pm+u_j\alpha_\pm-F_\pm)/D
                    =\lim_{\rm comp}(\ell/D)U_\pm(k)\ge0 .         \tag{7}
$$
This is the common vertex and affine ruling identity of main-incidence on the two null faces. For the integral bounds that follow one can first restrict to finitely many compact regular patches, and pass to almost everywhere subsequences in compression there with the same $F_\pm$ at the single emitter.

To calibrate those constants, use the known annulus
$$
                        d/4<|Y-Z|^2/(8q)<d/2 .
$$
A smaller middle annulus gives regular hits with fixed margins on the **known** incoming portion, strictly before $C$ and after the seam, of physical area at least $c a q D$ with a uniform leading $c>0$. This is the known-strip calculation of [main-plane-clock, §4, (14)–(15)](main-plane-clock.md). In using it here the points of the incoming receivers and their velocities on that fixed strip have arbitrarily small errors from the ordinary incoming rulings by §1. To detail the time and velocity information, at the two fixed strip times enclosing the middle annulus of hits, the flat metric limit $-2\,dV\,dS+|dY|^2/4$ gives opposite strict causal tests from $x$, where $dS=2\Omega(u,R,n_*)^2du$. The same inequalities hold with the small displacement and tilt just described. For the connector the logarithmic speed bounds in main-plane-clock §3 use only its $u,v$ changes and the fixed compact angular range. They give initial $-\mathbf g(k,L)\asymp qD$, bounded $-\mathbf g(k,P)$, and relative $o(1)$ variation of the $v$ speed. Its total $v$ displacement is $Dq+o(1)$. Thus at the hit
$$
           (\ell/D)k=q(1+o(1))P'+O_a(\sqrt{q/D})_{\rm scr}
                                             +O_a(D^{-1})K.       \tag{8}
$$
The actual first hits are transverse. The regular portions exhaust the required area by the usual first-hit argument: the hit graph on the receiving face is locally Lipschitz by transverse timelike-side supports, differentiability fixes the other null direction, and projection of the critical part of the emitter cone onto the transverse receiving marks has zero area by Sard or the area formula. More explicitly, on a branch of the emitter cone solve the transverse intersection with the smooth receiving hypersurface for the affine parameter. The resulting angular map to receiving marks has rank below two where the emitter screen loses rank. At multiple hits with different null tangents the two distinct supports force nondifferentiability. Use countably many local charts and compact exhaustion. All these hits are on the common harmonic graph since a strictly earlier causal arrival on either leg would give a timelike shortcut at the hit.

Average (7) over the retained anchors. By (4)–(6) the full covectors there have bounded first moments, their $P'$ components tending in mean to $p_\pm$, and the mean initial $\alpha_\pm$ tends to $l_\pm$. In particular
$$
       \limsup_{\rm comp}\operatorname{avg}_{\rm anchor} U_-(P')
                         \le C j/(a q D)+O_{a,q_\pm,M}(D^{-2/5}) .
$$
The implicit constant in (8) for the leading coefficient is $1+o(1)$, so the mean of $\ell U_-(k)$ is at most
$$
                C j/a+O_{a,q_\pm,M}(D^{3/5}+\sqrt D+1).
$$
The leading $C$ is independent of $a$ and the box. Choose $a$ large enough once and for all to make $C/a<1/4$, taking the box in §2 for that choice. Since $j=D^{3/4}$ and the mean $u_j\alpha_-$ is $(2+o(1))j$, transfer to the receiving disk by the scalar oscillation estimate in (4). For the plus sign use the mean $(q+o(1))D$ for $\ell U_+(k)$ and $u_j\alpha_+=o(D)$ in mean. The resulting essential bounds are
$$
              f_+-F_+\ge qD/2,\qquad f_- -F_-\le-j .              \tag{9}
$$
These bounds use only fixed positive $q_-$ after $a$ is chosen.

### 4.3. Reciprocal estimate

Write $Y_* K$ for the $K$ component of $(\ell/D)k$ in the parallel receiver frame. Its $P'$ component is $Q_*$ and $Y_*\ge0$. For either of the null covectors we have the limiting inequality
$$
           \left|\sqrt{\beta_\pm}-\sqrt{Y_*\alpha_\pm}\right|
                        \le \sqrt{Q_*\liminf_{\rm comp} U_\pm(P')} . \tag{10}
$$
Indeed before the compression limit use the true null components in the adjusted frame. The screen cross term is bounded by twice the geometric mean of the two longitudinal products by nullity. Pass to the limit using (7) and convergence of the ruling derivative to $\alpha_\pm$ on regular pieces. This is precisely the first inequality of main-plane-clock (20).

If $Y_*\le j/(4D)$, use (5), (7) and the plus sign in (9). Then $Y_*\alpha_+\le \beta_+/2$ and $\beta_+\ge q/2$, so
$$
                 Q_*^{-1}\le C q^{-1}\liminf U_+(P').
$$
For the second case repeat §§3–4.2 with the shorter seam $j'=j/32$, using its minus sign. All estimates hold with $j'$ in place of $j$, since $D^{3/5}=o(j')$. The physical receiver, its vector $K$, $P'$ transported from $C$, the emitter $x$, its connector and the two numbers $Y_*,Q_*$ are unchanged. Only the harmonic quantities and seam time in (7), (9), (10) are taken from the second graph. Its vertex constant may differ freely from the first.

If $Y_*>j/(4D)$, the minus sign on the second graph gives $\alpha_-\ge1/2$ and $0\le\beta_-\le2j'\alpha_-/D\le Y_*\alpha_-/4$. Consequently
$
                  Q_*^{-1}\le C(D/j)\liminf U_-(P').
$
The use of the second seam handles arbitrarily large $\alpha_-$. One cannot infer this fractional gap on the first graph from a fixed additive scalar gap alone. Apply Fatou with (6) on each graph. The resulting integral is bounded by
$
                  C/q_- + C j'/j + O_{a,q_\pm,M}(D^{3/5}/j) ,
$
which is uniformly bounded independently of $T$. Exhaust the hits by compact regular patches. This proves (3). Only an upper bound for the integral is required here. In particular there is no claim of vanishing reciprocal error with these fixed-ratio seams.

## 5. Counting and conclusion

Fix a receiving mark $Y$. At a regular last contact satisfying (1), the map $(s,Z)\mapsto(q,Z)$ with $q=G_{y(s,Y)}(Z)$ has absolute Jacobian $\kappa/D$. This follows by first variation, since at the emitter the $v$ derivative along the ruling is $P$ and $-\mathbf g(k,P)=1$. The sign of the derivative of the deficit is negative. The connector cannot be tangent to the receiving generator. If it coincided, its intersection with $C_a$ would be on the true receiving trajectory, whose label there is $R-o(1)$ instead of $R-Dq$, with $q\ge q_->0$. This uses the known-portion comparison in §1. Thus any earlier causal hit along that same receiving generator gives a timelike shortcut by bending and contradicts last contact. These are exactly first hits of the kind used in §4, and the map is injective on the counted contacts. Regular portions can be treated by countably many charts, compact exhaustions and the area formula, as in [main-fixed-lifetime, §4](main-fixed-lifetime.md). The geometric incidence sets are measurable by regularity and the first and last tests. Hitting at a specified vertex requires no choice of harmonic limits depending measurably on the emitter, since (3) is a uniform estimate of geometric integrals.

Integrate (1) over $Y$ and $0<s<T$, then change variables for each receiver. The inverse Jacobian is $D/\kappa=\ell/Q_*$. Therefore
$$
    \delta T
       \le \int_{q_-}^{q_+}\!\int_{|Z|\le M}
            \int_{\rm counted\ hits}\frac{\ell}{Q_*}\,d\mu\,dZ\,dq
       \le (q_+-q_-)\pi M^2 C_1 C_2 .
$$
Every constant on the right was fixed independently of $T$. All estimates apply after taking $D$ sufficiently large for the fixed $T$ and then $R$ and the length requirement sufficiently large for that $D$. Choose $T$ exceeding the indicated bound to get the contradiction. This proves Theorem 1. $\square$

The order of the comparisons is important. The steep part of a general successful rim does not enter any harmonic angular trace estimate. The small perturbation at the spacelike seams is obtained on arbitrarily large **fixed physical** disks by the expansion inequality on earlier optical cuts, then the window grows sufficiently slowly. The moving experiment supplies the receiving area bound by generation well past the times used. The backward estimate is the one for arbitrary individual points. This is why the argument needs neither an angular derivative estimate through the unknown region nor uniform stability of a preferred enclosing shape under a change of initial data.

[The checks](check_large_enclosures.py) include the two graph signs, the cut expansion, a moving off-center ball and the scaling of the contact count. The comparison inputs themselves, in particular those for spacetime harmonic functions on compressed graphs, are not certified by those checks.
