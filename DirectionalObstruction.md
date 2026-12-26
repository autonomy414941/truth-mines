# An unconditional finite set of directions required for failure of weak cosmic censorship

**Paper theorem for audit.** In smooth four-dimensional asymptotically flat vacuum, failure of Christodoulou's affine test forces a configuration of between four and six directions at infinity. Their positive hull is all of three-space. At each such direction either a signed electric tidal bound fails, or **every** sufficiently late section has a growing disk of short, genuinely incomplete timelike geodesics approaching the direction. The alternatives can differ by direction. We also get a sufficient criterion using sparse samples and curvature tests confined to just one open hemisphere. There is no assumption about the opposite hemisphere, even about the size of curvature on existing segments there.

## 1. Results

Use the smooth complete vacuum data on $\mathbb R^3$ and the optical exterior of ObliqueExterior.md §1. Thus $g-I=O_8(|x|^{-\lambda})$, $k=O_7(|x|^{-1-\lambda})$ on the initial Cartesian end for $\lambda>1/2$, with the additional inverse radius for each derivative. Work in the original maximal globally hyperbolic development. Use $u=-w,v=w$ initially with $w$ initial area radius, $C_0=\{u=-w_b\}$ from a sufficiently large fixed sphere with a margin, $S_R=C_0\cap\{v=R\}$, and marking $\Theta$ by initial angles transported along the incoming $e_3=-2\nabla v$. Use $e_4=-2\Omega^2\nabla u$ with $\mathbf g(e_3,e_4)=-2$, and $T_o=e_4+e_3/4$. Take fixed small exterior losses as in ObliqueExterior.md. No assumption on the geometry on the inner side of $C_0$ is made here.

From each $q\in C_0$ take the future unit observer geodesic $\gamma_q$ with initial velocity $T_o(q)$ and write
$$
       0\le h<L(q),\qquad
              A_q(h)=\int_0^h\mathcal R_q(t)\,dt .                  \tag{1}
$$
Here $h$ is proper time, $L$ the maximal duration in the given spacetime, and $\mathcal R$ the electric tidal matrix in a parallel rest frame in the Jacobi equation. The integral precedes the matrix norm. Define two numbers for each $n\in S^2$:
$$
 \begin{aligned}
 d(n)&=\lim_{\delta\downarrow0}\inf
       \{L(q):v(q)>\delta^{-1},\ \operatorname{dist}(\Theta(q),n)<\delta\},\\
 b(n)&=\sup\{D>0:\text{the local bound below holds at }n
                                      \text{ through } D\}.
 \end{aligned}                                                       \tag{2}
$$
The local bound means that on **some** neighborhood $U$ of $n$, for **some** $\beta>1/2$ and finite $K,v_0$,
$$
       |A_q(h)|\le K v(q)^{-\beta}
     \quad\text{if }\Theta(q)\in U,\ v(q)\ge v_0,\quad
                    0\le h\le D,\quad h<L(q).                      \tag{3}
$$
All these choices may depend on the direction and on $D$. Both $d,b$ can take the value infinity. They are lower semicontinuous by the strict superlevel tests $d(n)>D$, $b(n)>D$, which hold on open neighborhoods when true. The expression for $d$ does not require a theorem about recovery along each individual radius.

For a future unit timelike start $U$ let $L(q,U)$ be the maximal proper duration. For a future null start $K$ let $a(q,K)$ be the maximal **achronal** affine duration measured from $q$, ending at nonexistence or loss of achronality. Write $p(q,X)=-2\mathbf g(e_4,X)$ and $E(q,X)=-\mathbf g(T_o,X)$.

**Theorem 1.** If the spacetime fails the complete future null infinity test of [Christodoulou A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf), then there exist $4\le m\le6$ distinct directions $n_i$ with
$$
          0\in\operatorname{int}_{\mathbb R^3}
                                      \operatorname{conv}\{n_i\},
                                                                    \tag{4}
$$
such that at each $n_i$ one of the following holds.

* There exist a fixed finite $D$, $q_j\in C_0$, $v_j=v(q_j)\to\infty$, $\Theta(q_j)\to n_i$, and existing $h_j\le D$ with
$$
                     v_j^{\,1/2+1/j}|A_{q_j}(h_j)|\to\infty .
                                                                    \tag{5}
$$
* We have $0<d=d(n_i)<\infty$. For each $\epsilon>0$ and fixed $M>1$, for **every** sufficiently large real $R$, one can find a metric disk on $S_R$ of radius $R^{1/4}$ with center marking tending to $n_i$, on which simultaneously
$$
 \begin{aligned}
     p(q,U)L(q,U)&\le d+\epsilon
                &&\text{for every unit timelike start with }E(q,U)\le M,\\
     p(q,K)a(q,K)&\le d+\epsilon
                &&\text{for every null start with }E(q,K)\le M,\
                                                   p(q,K)\ge1/M .
 \end{aligned}                                                       \tag{6}
$$
All starts are future pointing. In particular $p(q,U)\ge M-\sqrt{M^2-1}>0$, so the first conclusion gives incomplete timelike geodesics throughout an open set of initial velocities. The null conclusion does not imply null geodesic incompleteness.

The same statement follows merely from failure to find an **exhausting** sequence for this $C_0$ with lengths tending to infinity. The alternatives in (5) and (6) need not be exclusive. In fact the directions can be chosen with $\min(b(n_i),d(n_i))<\infty$. At every direction with $d(n)<b(n)$ the second conclusion holds, regardless of censorship. In (5) the factor $v_j^{1/j}$ is intentional. No divergence at the exact inverse square root rate is asserted.

**Theorem 2.** The following hypotheses on one open hemisphere $\mathcal H$ suffice for the full A26 conclusion, with nested relatively compact smooth domains exhausting $\mathbb R^3$.

1. At each $n\in\mathcal H$ the local bound (3) holds through every finite $D$.
2. On every closed angular disk strictly inside $\mathcal H$, for arbitrarily large fixed $J$ there are arbitrarily late $S_R$ with samples forming a net of physical covering radius $o(R^{1/4})$ over that disk, each having some future unit timelike start of energy $\le M$ lasting more than $J$. Here $M<\infty$ may depend on the disk, but is fixed as $J$ increases. Alternatively one may use null starts with energy $\le M$, $p\ge1/M$ and achronal duration $>J$. The choices, including the causal type, may vary from sample to sample.

This is a test in the physical spacetime. In 2 the radii may depend on the disk and $J$, without a bound on successive ratios. No curvature test is made on the newly selected velocities. If all timelike geodesics are future complete, hypothesis 2 is automatic. Without assuming such completeness, 2 can also be checked by eventual lower bounds over the disk for the area fraction of successful samples whose complement has area $o(R^{1/2})$, by using a slightly larger disk. The area assertion follows by uniform section metric comparison and the volume of metric disks at this scale.

## 2. An unconditional common height

There is a constant $h_0>0$ such that uniformly on the whole sphere
$$
                 d\ge 2h_0,\qquad b\ge 2h_0 .                      \tag{7}
$$
Use the known exterior with a margin, say $u\le-w_b+1$. The geodesic from $T_o$ exists in it through $3h_0$ for sufficiently small $h_0$ by the bounded lapse, boost estimate, and continuation in optical triangles as in VisibleInterior.md §3. Its energy stays within $o(1)$ of one and $-2\mathbf g(\dot\gamma_q,e_4)=1+o(1)$ by the same derivative bounds on this fixed interval. Thus $du/dh$ stays uniformly positive and bounded, $v$ stays comparable to its initial value and $dv/dh\ge0$. The proof of ObliqueExterior.md (9) applies also to this timelike vector. The contraction in the $\alpha$ component still costs $C\sqrt{dv/dh}$ since the angular part squared is at most a constant times $dv/dh$ by causality. Use $w_b-1$ as the inner optical radius in that estimate. The transported rest frame has bounded norm relative to the optical observer by integration on this fixed interval. Hence
$$
                 \int_0^{3h_0}|\mathcal R_q(h)|\,dh
                                    \le C v(q)^{-1+\xi}.           \tag{8}
$$
This proves (7). It uses only the initial end assumptions.


## 3. Targets below the two thresholds

Put $g(n)=\min(d(n),b(n))$ in this proof only, using $\mathbf g$ for the spacetime metric. For any smooth $0<h_*(n)<g(n)$ we have the lower conclusions of DurationProfiles.md Theorem 2 and ObliqueLimit.md §2 with target $h_*$. In particular for **every fixed** support function $H>0$ with $D^2H+H\sigma>0$ on the round sphere, the domains there have
$$
      a_R(n)\ \ge\ h_*(n)/P_H(n)-o(1),\qquad
                        P_H(n)=2/(1+|D\log H|^2).                  \tag{9}
$$
Here $a_R$ is the true affine length after crossing, with $T_\Sigma-N_{\partial B_R}$ at the rim. We justify the locality, so that this application requires no global hypothesis through the maximum of the target.

Choose a finite series of slightly enlarged positive multiples of $h_*$ still below $g$ by compactness and lower semicontinuity. At each direction choose a neighborhood with the observer existence and the estimates (3) through a fixed height strictly greater than the largest chosen target on that neighborhood. Existence follows from the infimum in (2), with a margin. A finite subcover gives uniform constants and one common $\beta>1/2$ up to the largest chosen **variable** height. We may decrease $\beta$ and take the proof exponents $1/2<\alpha<\alpha'<\beta$ as close to $1/2$ as necessary. In particular $\alpha'<1-\xi$ and $2\alpha<1+\nu$ for the fixed exterior losses and marking decay of ObliqueExterior.md (5). This order works with the fixed $C_0$ for arbitrarily many successive choices of targets. The smaller auxiliary losses in the action estimates concern the scaled charts and may be chosen separately for each target.

For completeness the use of the variable heights in (9) is as follows.

* FreeFall.md §2 uses (3) only from zero to the current height on the very same label. On the largest target it gives the full local comparison, $-T^\flat=d\tau$ for $T=\partial_h$, $\tau=h+\bar v/2$ and $|\nabla T|_{G_T}\le C\bar v^{-\alpha'}$. Here $\bar v=v(q)$ is constant on each line. The extension to the known side uses only the crossing data and the known estimates.
* In DurationProfiles.md §5 use $U=h/h_*(\Theta)$ and fixed levels $1<B_1<B_2$ from the enlarged targets. The weight there is $1/(\chi h_*(\Theta))$ with $\chi=1/(4\Omega^2)$, satisfying its (5). Its loss and lift proof needs just the interval $0\le U\le B_2$ and the stated local comparison, which have already been obtained. Every translation of a disk is kept below the variable top by the margin check there. The backward ambient lift therefore stays in this same region down to the known side or a fixed bottom. The comparison, embedding and trapped-surface exclusion follow as in that section. In particular no existence theorem at a height involving the largest and smallest values of $h_*$ on **different** labels is needed.
* Apply this reasoning with successive margins. The upper height for the energy weight and the fixed packet frame of AffineLimit.md §2 is another of the enlarged targets. The past support on the inner side is confined to it by the lift estimate just obtained, including the bump about the packet. Energy and the frame thus give (6) of ObliqueLimit.md. Its §2 applies using $h_*$ for $b$ and one of the slightly larger targets for $b_1$. It only considers the fixed-time rays through these targets and a competing arrival whose full lift is confined by the same comparison. Its proof of (9) uses neither recovery from DurationProfiles.md nor the upper tests of ObliqueLimit.md §§3–5.

If $g=\infty$ on an open hemisphere, (7) and this local result give the full exhausting conclusion. Given a desired affine length $A>0$, take $H$ from Hemisphere.md §2 with $|D\log H|$ large enough on the opposite **closed** hemisphere that $2 A P_H<h_0$ there. The smooth positive target $h_*=2 A P_H$ is strictly below $g$ everywhere. Apply (9) and then choose dilations successively to contain growing initial balls and the preceding closure. This is where the uniform interval (8) replaces **all** interior assumptions in the opposite directions.

## 4. Recovery localized to a single direction

Fix $n$ with $d=d(n)<b(n)$. Choose $\delta>0$ small with $d+5\delta<b(n)$. In a fixed open neighborhood $U_0$ of $n$ we have (3) through $d+5\delta$, uniformly for late starts. We show that there are $q_R\in S_R$ for all sufficiently large $R$ with
$$
                       \Theta(q_R)\to n,\qquad L(q_R)\to d .        \tag{10}
$$
This requires more than the definition (2).

Suppose for some neighborhood $U$ of $n$ inside $U_0$ and $0<\delta_1\le\delta$ that there is a sequence of arbitrarily late whole sections with $L>d+2\delta_1$ on $U$. Take a fixed smooth height $m$ equal to $d+\delta_1$ near $n$, with $0<m\le d+\delta_1$, equal to a sufficiently small positive constant outside $U$, interpolated within $U$. Then for some $\rho>0$ the following hold.

1. All the observers survive through $(1+2\rho)m(\Theta)$ on those sections, by (7) and the hypothesis.
2. On all large labels (3) holds on existing prefixes through $(1+3\rho)m(\Theta)$, combining the bound on $U_0$ with (8). We only need this bound on existing prefixes.

Use the weighted first contact proof of DurationProfiles.md §3 with $a=1/(\chi m(\Theta))$, so the normalized height is $U'=h/m(\Theta)$. Take the barrier ending below $1+\rho$ on the stated sections. It follows that
$$
           L(q)/m(\Theta(q))\ge 1+\rho-v(q)^{1-\sigma_0}
                           \quad\text{for all sufficiently late }q, \tag{11}
$$
with $\sigma_0>1$ as in (8) of that proof. Here are the domain details when the decay hypothesis is truncated. The single-generator comparisons from its (7) can start at heights at most $1+2\rho$ in $U'$, and on tracing backwards their prescribed normalized heights decrease. At the proposed last failure the local threshold $B_0$ is at most $1+\rho$. The smooth lowered top (10) of that proof lies below this normalized level. The upward proper-time shift in its §3.1 is $O(L_0 b_0^{2-50e})=o(1)$ in physical units, where $L_0=r^\alpha$ at contact radius $r$ and $b_0\asymp L_0^{-1}$ denotes the scaled contact delay. Thus the entire prescribed path, including any shifted portion whose existence is under test, stays below $1+2\rho$ for large $r$. The Jacobi estimates on prefixes, the change of pullback metric under the shift and past continuation therefore require (3) only within the second bound above. The known-side input is unchanged. This verifies all uses of the decay estimate, and passing to the sequence of final sections gives (11).

This contradicts the definition of $d$ near $n$. Therefore for each such $U$ and $\delta_1$, **every** sufficiently late section has a point in $U$ of lifetime at most $d+2\delta_1$. Taking decreasing neighborhoods and tolerances diagonally proves (10).

## 5. Growing disks of incomplete probes

Take $M,\epsilon$ as in (6), and decrease $\delta$ if needed depending on them. Use the exponents $\alpha,\alpha'$ for (3) through $d+5\delta$ on $U_0$. We verify that any violation in (6) at a point $q$ sufficiently near $n$ on a sufficiently late $S_R$ gives an existing observer parameter with
$$
             h\ge d+2\delta,\qquad
                  |\bar v-R|+|y-y(q)|\le C_{d,\epsilon,M}           \tag{12}
$$
in physical angular labels $y$ transported by $e_4$. Choose $4\delta<d$, $4\delta<\epsilon/2$ and $4\delta<\epsilon/(16 M^2)$.

Indeed lift the actual segment through parameter $(d+\epsilon/2)/p$ unless the lifted height first reaches $d+3\delta$. All parameters tested before this stop require (3) only up to $d+3\delta$ and, by the bounded coordinate speed and duration, on labels staying in $U_0$. The boost remains within $o(1)$ of the initial boost by the geodesic energy equation. Past compactness of the generating observers to the actual compact segment gives continuation of the lift as in FreeFall.md §2. Returning to height zero is impossible by achronality and transversality. At the stop we already have (12).

If there is no stop, for a null segment use the straight chord proof of ObliqueLimit.md §4. It gives final height $d+\epsilon/2+o(1)$. All straight chords used there lie in the same height cap since $h$ is affine on coordinate line segments and bounded at the ends. The labels stay in $U_0$ as well. For the initial calibration use (7) and §3 of the present proof with a fixed common height. Thus the achronal conclusion needs no other exterior profile.

For timelike segments first use §3 with a positive smooth target equal to $d-\delta$ near $n$ and small elsewhere, strictly below $g$ by lower semicontinuity. The frame calculation of AffineLimit.md §3 gives $h=d-2\delta+o(1)$ at time $(d-2\delta)/p$. Until this time the frame estimate applies by the first-exit bound in that target. For the rest use $E\le 2M$ against the lifted observer and the unit timelike condition. The covector $dh$ has time component one and spatial norm $1+o(1)$ in this frame, by the metric comparison on existing prefixes. Consequently
$$
                 h'\ge E-(1+o(1))\sqrt{E^2-1}\ge 1/(4M)-o(1).
$$
The remaining proper time is at least $\epsilon/(4M)$, so (12) follows also here.

Use (10) at $R'=R-\eta R^{\alpha'}$ with small fixed $\eta>0$, obtaining $q'$ with lifetime $<d+\delta/2$ and marking tending to $n$. Center the disk on $S_R$ at the $e_4$ transport of $q'$. The marking tends uniformly to $n$ on this disk by the known estimates. For a violation there, lower the endpoint from (12) on its own observer line to $d+2\delta$. Interpolate its angular label backwards to that of $q'$ in transported coordinates, with $\bar v$ as independent variable and
$$
           \frac{dh}{d\bar v}
                =C\left(R^{-\alpha'}+
                      \frac{(R^{1/4}+1)^2}{\eta^2 R^{2\alpha'}}\right).
$$
For $C$ sufficiently large this is timelike wherever available by the metric comparison of FreeFall.md §2, applied through height $d+2\delta$. All labels stay in $U_0$ by the angular estimates. Its total height loss is at most $C'(\eta+R^{1/2-\alpha'}/\eta)$. Take $\eta$ small, then $R$ large so the loss is less than $\delta$. Past continuation forces $L(q')>d+\delta$, a contradiction. This proves (6). It even allows any radius $R^c$ with $c<\alpha'/2$.


## 6. Selecting finitely many directions

Failure of the exhausting conclusion implies by §3 that the directions with $g(n)<\infty$ meet every open hemisphere. The open sets $\{a:a\cdot n>0\}$ for these $n$ thus have a finite subcover of the unit sphere of axes. These finitely many $n$ positively span $\mathbb R^3$, equivalently their convex hull contains zero in its ordinary interior, by separation.

For completeness the elementary positive spanning bound in dimension $k$ is $2k$. Select a minimal subset representing zero as a convex combination. Discard zero vectors before starting. The subset has strictly positive coefficients, is affinely independent by minimality and spans a space of dimension $l$ by $l+1$ vectors with $l\ge1$. It positively spans that space, since a positive relation permits adding a multiple of the relation to make arbitrary coefficients nonnegative. Project the remaining vectors to the quotient, discard zeros and use induction there to choose at most $2(k-l)$, taking none for a zero quotient. Lifts of these vectors together with the first subset positively span, and $l+1+2(k-l)\le2k$. At least $k+1$ are necessary. This proves (4) with the stated cardinality.

Where $b(n)<\infty$, fix $D>b(n)$. Apply failure of (3) with radius $1/j$, exponent $1/2+1/j$, constant $j$ and threshold $j$ to get (5). In the other case $d(n)<\infty=b(n)$, so §5 gives (6). This proves Theorem 1. For Theorem 2, on the open hemisphere $b=\infty$. Any finite $d$ there would give (6) in a fixed closed angular disk around the direction. For its $M$ enlarged to exceed one, both classes of samples have a uniform positive lower bound for $p$. Fix $J$ larger than the duration bounds in (6). The sample net on the arbitrarily late sections must hit the interior of the disk in (6), contradicting that result. Hence $g=\infty$ throughout the hemisphere and §3 applies.

There is no lower bound here on the number of directions where (5) **alone** holds. Smooth AF data with no directional loss of power decay could in principle exhibit the entire obstruction through short timelike durations. The proof does not assert the existence of such data.
