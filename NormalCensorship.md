# A test for weak cosmic censorship using only the initial normal geodesics

**Paper theorem for audit.** We start observers everywhere on the original asymptotically flat spatial end, at exactly zero initial spatial velocity. No angular or velocity averaging is used. A failure of Christodoulou's affine test forces four to six directions positively spanning space. At each one, either the signed tidal primitive on bounded extensions of the exterior normal segments violates every decay power above $1/2$, or every sufficiently large initial coordinate sphere has a point approaching that direction around which a **three-dimensional ball of growing radius** consists entirely of incomplete normal geodesics. Their maximal proper durations divided by their initial radii tend to one. The same proof gives the sharp directional profile for arbitrary fixed obliquity and a sparse one-hemisphere sufficient test, using just this initial family.

## 1. Setup and statements

Use the smooth four-dimensional maximal globally hyperbolic vacuum development of complete data on $\Sigma=\mathbb R^3$ with
$$
                g-I=O_8(\rho^{-\lambda_0}),\qquad
          k=O_7(\rho^{-1-\lambda_0}),\qquad \rho=|x|,\quad\lambda_0>1/2,
$$
gaining an inverse power per derivative on the initial Cartesian end. Use NormalExterior.md, including the choice of a sufficiently far fixed outgoing cone $C_0$ with a margin. In particular $u|_\Sigma=-w,\ v|_\Sigma=w$ for initial area radius $w$, $C_0=\{u=-w_b\}$, $\Theta$ is the initial marking along $e_3=-2\nabla v$, $V=-\nabla u$, $e_4=2\Omega^2 V$ and $T_o=e_4+e_3/4$. NormalExterior.md proves the **unconditional** crossing estimates for
$$
     N_x(s)=\exp_x(sT_\Sigma),\quad
        0\le s<\mathcal L(x),\qquad Q(x)=N_x(s_0(x))\in C_0 .
$$
Here $T_\Sigma$ is the future unit normal and $\mathcal L$ is the maximal duration in the spacetime. Write
$$
  L_N(x)=\mathcal L(x)-s_0(x),\qquad
                A_x(s)=\int_0^s\mathcal R_x(t)\,dt
$$
with $\mathcal R_x$ the electric tidal matrix in the Jacobi equation in a parallel rest frame throughout. Use any fixed orthogonally invariant matrix norm. Define
$$
 \begin{aligned}
 d_N(n)&=\lim_{\delta\downarrow0}\inf
       \{L_N(x):\rho>\delta^{-1},\ \operatorname{dist}(x/\rho,n)<\delta\},\\
 b_N(n)&=\sup\{D>0:\text{the bound (1) holds locally through }D\}.
 \end{aligned}
$$
The bound for a direction $n$ and height $D$ is
$$
      |A_x(s)|\le K \rho^{-\beta}
       \quad\left(\frac{x}{\rho}\in U,\quad \rho\ge\rho_0,\quad
        0\le s\le s_0(x)+D,\quad s<\mathcal L(x)\right) .           \tag{1}
$$
Here $U$ is some neighborhood of $n$, $\beta>1/2$, and $K,\rho_0$ finite. All may depend on $n,D$. One can replace the primitive in (1) after crossing by its increment from the crossing, by NormalExterior.md (2) and decreasing $\beta$ if necessary. The limit below concerns remaining duration from the *actual* crossing. We do not replace $s_0$ by $\rho$ inside this difference.

**Theorem 1.** If future null infinity is incomplete in the sense of [Christodoulou A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf), there are $4\le m\le6$ distinct unit vectors $n_i$ with zero in the three-dimensional interior of their convex hull. At each $n_i$ at least one of the following holds.

* For some fixed $D<\infty$ there are $x_j$ with $\rho_j=|x_j|\to\infty$, $x_j/\rho_j\to n_i$, and existing $s_j\in[s_0(x_j),s_0(x_j)+D]$ such that
$$
                         \rho_j^{1/2+1/j}|A_{x_j}(s_j)|\to\infty .
                                                                    \tag{2}
$$
* We have $0<d_N(n_i)=d<\infty$. On **every** sufficiently large real radius $R$ there is a point $x_R$ of the initial sphere $\rho=R$ with $x_R/R\to n_i$ such that
$$
     \sup_{|x-x_R|\le R^{1/4}} |L_N(x)-d|\ \to0,\qquad
     \sup_{|x-x_R|\le R^{1/4}}
                   \left|\frac{\mathcal L(x)}{|x|}-1\right|\ \to0 .  \tag{3}
$$
In particular all the normal geodesics from that entire Cartesian ball are incomplete. The same conclusions hold with any fixed enlargement factor on the radius, and even with some exponent strictly greater than $1/4$.

Failure just of the exhausting test for this $C_0$ suffices. In fact every direction with $d_N(n)<b_N(n)$ satisfies (3), independently of censorship. In addition, on the same balls the following **simultaneous** estimates hold for other velocities started at $q=Q(x)$ for any fixed $M>1$:
$$
 \begin{aligned}
     p(q,U)L(q,U)&\le d+o(1) &&(E(q,U)\le M),\\
     p(q,K)a(q,K)&\le d+o(1) &&(E(q,K)\le M,\ p(q,K)\ge1/M).
 \end{aligned}                                                       \tag{4}
$$
The first line is for all future unit timelike starts and their proper durations, the second for all future null starts and their **achronal** affine durations. As in DirectionalObstruction.md, $E(q,X)=-\mathbf g(T_o,X)$ and $p(q,X)=-2\mathbf g(e_4,X)$. Only (3) tests lifetimes of lines from the initial slice.

**Corollary.** The full A26 conclusion with nested smooth exhausting domains follows if on some open hemisphere $b_N=\infty$ and the following holds. For any closed angular disk in it, on arbitrarily large initial spheres $\rho=R$ one can cover that portion of the sphere within distance $o(R^{1/4})$ by samples of future complete normal geodesics. Completeness of the samples can be weakened to $\mathcal L\ge (1+\delta)R$ for any fixed $\delta>0$ depending on the disk, or even to $L_N>J$ for arbitrarily large fixed $J$ with the sequence of spheres allowed to depend on $J$. Indeed a finite $d_N$ there would contradict the samples by (3). Nothing is assumed in the opposite closed hemisphere.

**Theorem 2.** If $b_N=\infty$ everywhere, the functions $L_N(Rn)$ converge to $d_N(n)$ in the sense of $\Gamma$-convergence on $S^2$. Moreover for every smooth positive $H$ with $D^2_\sigma H+H\sigma>0$ on the unit round sphere the initial domains with rims
$$
       R\,\frac{2z(n)}{|z(n)|^2},\qquad z(n)=H(n)n+DH(n)
$$
have true incoming boundary lengths after crossing satisfying
$$
      a_R(n)\ \xrightarrow{\ \Gamma\ }\
                         \tfrac12(1+|D\log H(n)|^2)d_N(n).          \tag{5}
$$
Use the normalization $T_\Sigma-N_{\rm rim}$ initially with $N_{\rm rim}$ the outer unit normal in $\Sigma$. The lengths stop at loss of generator status or nonexistence. Thus in particular
$$
       \lim_{R\to\infty}\inf a_R
         =\frac12\min_{S^2}d_N
         =\frac12\lim_{R\to\infty}\inf_{|x|=R} L_N(x)
                      \qquad (H=1).                               \tag{6}
$$
The first lengths in (6) concern incoming generators from $|x|=2R$ and the last normal durations from $|x|=R$. Infinite values are allowed. The exhausting form of A26 for this cone holds if and only if $d_N$ is infinite throughout one open hemisphere. We do not claim necessity for a criterion merely requiring the domains to contain a fixed ball.

The comparison proof below specifies how the prior action and immersion estimates are used. In particular decay of signed primitives on the normal family is **not** transferred by continuity to the geodesics starting at $T_o$. Small differences in velocity alone would give no such estimate.

## 2. Clock, crossing coordinates and weights

Identify late crossing points with initial labels by the diffeomorphism $Q$. Let
$$
    S(q)=s_0(Q^{-1}q),\qquad W(q)=\dot N_{Q^{-1}q}(S(q)),\qquad
    \chi_N=-\mathbf g(V,W),\qquad \chi_o=-\mathbf g(V,T_o) .
$$
For any finite interval on which (1) holds locally define, on the existing parameters,
$$
       F(h,q)=N_{Q^{-1}q}(S(q)+h),\quad T=\partial_h,\quad
       \tau=S(q)+h,\quad \bar v=v(q),\qquad
                     H_N=\chi_N(q) h .
$$
The label $Q^{-1}q$ has direction $\Theta(q)+o(1)$ and radius $\bar v/2+o(\bar v)$. Thus neighborhoods in (1) can be shrunk and used directly in marked coordinates, and both lower envelopes have the same meaning in those coordinates. Let $1/2<\alpha<\alpha'<\min(\beta,1-\xi)$.
In $e_4$-transported physical angular labels $y$ on boxes of size $O(R^{\alpha'})$ with $\bar v\asymp R$, one has on existing prefixes
$$
 \begin{gathered}
   -T^\flat=d\tau,\qquad |\nabla T|_{G_T}\le C R^{-\alpha'},\qquad
     G_T=\mathbf g+2T^\flat\otimes T^\flat\asymp I,\\
   S=\bar v/2+o(R),\quad dS=d\bar v/2+o(1),\\
   \mathbf g=-d\tau^2+dS^2+\gamma_{AB}dy^A dy^B
                          +O(R^{-\alpha'})(d\bar v,dy)^2 ,\\
   \chi_N/\chi_o=1+o(1),\qquad
                      |d\chi_N|\le C R^{-1+\xi}.                   \tag{7}
 \end{gathered}
$$
Norms here are in physical coordinates. No global injectivity of the positive part is used. Indeed $dS=-\mathbf g(W,\cdot)$ on the sheet by the Gaussian coordinates, and $W=T_o+o(1)$, $|\nabla W|=O(R^{-1+\xi})$ there by NormalExterior.md. For the positive part use the Jacobi comparison of FreeFall.md §2 starting at the crossing, with initial velocity derivative given by $\nabla W$. The primitive from the crossing has the required bound on **all** its tested prefixes by (1) and (2) of NormalExterior.md. The initial rest projection from the null sheet remains uniformly invertible by the same estimate as in FreeFall.md. The metric formula is exact initially and its variation on the fixed interval follows from the Lie derivative by $T$. For negative strips of sizes $O(R^\alpha)$ the actual Gaussian field of NormalExterior.md gives all the derivative and metric comparisons needed in FixedWidths.md §2. The positive and negative parts agree smoothly at the sheet. The uniform bound on $d\chi_N$ follows by the same estimate for $\nabla V$ in ExteriorDelay.md §2.


There is an unconditional common positive lower bound on $d_N,b_N$. Use a sufficiently short fixed positive time inside the known optical margin $u\le-w_b+1$. The crossing velocities are uniformly transverse, the optical rates and boost stay bounded on this interval by the estimates of ExteriorDelay.md §2, and continuation in compact optical triangles supplies the whole interval. The proof of (9) in ObliqueExterior.md with timelike bounded boost applies, giving absolute tidal integral $O(R^{-1+\xi})$ also here. Combine with (2) of NormalExterior.md. Thus some $h_0>0$ satisfies
$$
          \min(d_N,b_N)\ge 2h_0
$$
on the whole sphere. The functions are lower semicontinuous by their neighborhood definitions. In particular every smooth positive target below their minimum has some larger fixed multiples still strictly below it.

For any smooth positive $f$ of the marked direction, take
$$
          a=\frac{f(\Theta)}{\chi_o},\qquad
          U=aH_N=f(\Theta)\frac{\chi_N}{\chi_o}h .                  \tag{8}
$$
The use of $\chi_o$ in the denominator is important. Formula (5) of DurationProfiles.md gives for some $\nu>0$
$$
        c\le a\le C,\qquad |d_Sa|\le C R^{-1+\xi},\qquad
                    |e_4 a|\le C R^{-1-\nu}.                       \tag{9}
$$
We make no such faster assertion about $e_4\chi_N$. The multiplier of $f(\Theta)h$ in (8) tends to one uniformly, which suffices at all fixed strict margins and in limiting lower envelopes. All action estimates below use $H_N$ **before** multiplication by $a$. We take $\alpha$ close enough to $1/2$ that $2\alpha<1+\nu$.

## 3. The two height comparisons

Here we verify the applicability of the weighted results with the changed observer clock. Fix a smooth height $b_0>0$ on the sphere and take $f=1/b_0$ in (8). Bounds on existing prefixes through any stated fixed multiple of $b_0$ are needed only where indicated. A finite angular subcover gives uniform constants with some common $\beta>1/2$ for each such use.

### 3.1. Lower estimates on available heights

If the observers and (1) are available through a strictly larger multiple of $b_0$ everywhere on the late end, all conclusions of the lower comparison in DurationProfiles.md §5 and the packet estimates of AffineLimit.md §2 hold on $h\le b_0(\Theta)$, with the exact comparison
$$
  \tau=\sup\{ S(r)+\operatorname{length}(\gamma):
                  r\in C_0,\ v(r)\ge v_*,\
                       \gamma\text{ future causal from }r\text{ to }F(h,q)\}.
                                                                    \tag{10}
$$
Only late starts are tested, and the observer is the unique maximizer. Here and below choose successively slightly larger heights, still within the available margin.

To see this, use $U$ from (8) with $1<B<B_1<B_2$ chosen strictly below the available factor. By (7) this contains the desired region through level $B$ and all levels through $B_2$ exist eventually. On a scaled box of size $R^\alpha$ the top $U=B_2$ is smooth with uniform Lipschitz bound by (7),(9). In the action comparisons the affine field on $C_0$ is still $V$, so the first-order height formula is $H_N/R^\alpha=-g(V,Y)+O(|Y|^{2-e})$ for a displacement $Y$ in the scaled chart from a graph point, with scaled unit fields. This is exactly the integration of the current $T$ and the graph tangency formula in NullAction.md (21). The regularity and comparison needed for that proof are given by (7), the negative strip, HalfBox.md and the known optical field bounds as in FixedWidths.md §2. In particular changing $T$ does not change the null character of the base graph. On the scaled box (9) bounds the weight variation by $o(1)$, so the fixed fractional margins for translations in VisibleInterior.md §2.1 persist. The action lower bound and the multiplication by the final weight in DurationProfiles.md §5 use (9) only. The resulting summed loss tends to zero.

For this summation use $\tau$ on the positive side. It is temporal with uniform speed comparison by (7), and $\bar v\asymp \tau$ there. Thus both the step count on a dyadic time strip and the two integrable errors after weighting are unchanged. For a backward competitor from the tested region the lift cannot exit through $U=B_1$. The positive bottom at fixed large $\tau$ with $U\le B_1$ has compact image since all the heights through $B_2$ are actually present and $\bar v$ lies in a fixed compact range. The compact initial shadow excludes a hit of this bottom for starts with $v(r)$ above some $v_*$. If the lift hits $h=0$, any remaining portion to $r$ is on $C_0$ by achronality and known-side monotonicity. It has increasing $S$ in the future by $dS(e_4)=-\mathbf g(W,e_4)>0$. Integration of the exact first row of (7) gives (10), including the equality case. As in FreeFall.md §4 this proves embedding on the region with the stated margins.

For the energy proof one can keep precisely the piecewise time of FixedWidths.md (3), namely $u+v$ on the known side and $\bar v-w_b+C_*h$ on the positive side. Its uniform temporal and speed comparisons in the latter follow from (7) since $dS=d\bar v/2+o(1)$ and $C_*$ is fixed sufficiently large. The joined observer for the energy is the Gaussian one near the crossing, interpolated to $T_o$ on the known side on the same negative scale as there. It obeys the derivative bounds there by (5) of NormalExterior.md and differentiation of the normalized interpolation. No bound on the additive difference of this piecewise time from $2\tau$ is needed. Each is comparable to $\bar v$ on the positive side, and the cutoff and support argument of AffineLimit.md §2 uses only the indicated speed bounds, the ordered levels (8) and a compact bottom. The fixed packet with smooth cutoff in $(h,\bar v,\Theta)$ fits in this region with a positive margin, and every positive part of its causal past down to that bottom fits under the larger target by the loss just proved. The curvature energy estimate and single-frame correction on a packet in that proof therefore give, writing $s_*=R^\alpha$,
$$
        |\mathrm{Rm}|_{G_T}\le M_R=\exp(C R^{1-\alpha}),\qquad
        |\nabla E_{\rm frame}|_{G_T}\le
                 C\big(s_*^{-1+e}+s_*^{-1}\log(2+s_* M_R)\big).
                                                                    \tag{11}
$$
Here a smooth orthonormal frame with first vector $T$ can be used on any prescribed fixed-size packet in the indicated region, including a fixed negative interval, for sufficiently small $e>0$.

### 3.2. Graph recovery from one direction

Let $n$ satisfy $d=d_N(n)<b_N(n)$, and choose $\delta>0$ with $d+5\delta<b_N(n)$. On a fixed marked neighborhood of $n$ we have the signed estimate through $d+5\delta$ for sufficiently late observers. For every family of Lipschitz graphs
$$
               v=G(\Theta),\qquad cR\le G\le CR,\qquad
                          \operatorname{Lip}G\le CR                \tag{12}
$$
there are points $q_R$ of the graphs with $\Theta(q_R)\to n$ and $L_N(Q^{-1}q_R)\to d$, along all large $R$. The lower bound holds by the definition of $d_N$. To prove the upper recovery it suffices to rule out arbitrarily late graphs with $L_N>d+2\delta_1$ throughout a fixed neighborhood of $n$ for any $0<\delta_1\le\delta$.

Take $b_0=d+\delta_1$ on a smaller neighborhood of $n$, interpolating within the proposed neighborhood to a small positive constant below $h_0$ elsewhere, with $b_0\le d+\delta_1$. Take $\mu>0$ small. On the proposed graphs the lifetimes in $U$ units exceed $1+2\mu$, and on all late labels the electric bounds hold on existing prefixes through $U=1+3\mu$, by (7),(8) with strict fixed margins. Use the first contact proof of DurationProfiles.md §3 and the edge argument of ObliqueLimit.md §3, with a barrier
$$
             1+\mu-\bar v^{1-\sigma_0},\qquad
         1<\sigma_0<\alpha(2-\kappa-50e),
$$
where $e,\kappa$ obey (8) of DurationProfiles.md. We give the checks specific to this change.

* At fixed transported angle a sufficiently large positive slope $dU/d\bar v=C R^{-\alpha'}$ is timelike in the direction of increasing $\bar v$. Indeed (7),(9) give a positive lower bound of this order for $dh/d\bar v$ after increasing $C$, and the Lorentz square is $-(h')^2-2h'e_4 S+O(R^{-\alpha'})$ with $e_4 S=1/2+o(1)$. Thus single-generator comparison holds wherever the prescribed heights are in range, by past continuation in compact diamonds. In particular at the last failure at $\bar v=r$ there is room for the whole $O(r^\alpha)$ contact box below the graph. Otherwise the $e_4$ line from contact would hit the graph within $O(r^\alpha)$ since $e_4(\bar v-G(\Theta))=1+O(R^{-\nu})$ along it in the Lipschitz sense, and this costs only $O(r^{\alpha-\alpha'})$ in height, less than the fixed margin. Angular variation changes the graph gap by at most $O(r^\alpha)$ on this box.
* The upper edge in the artificial box of DurationProfiles.md (10) prescribes a value of $H_N$ by dividing the lowered normalized height by $a$. Converting it to $h$ costs division by $\chi_N$, whose Lipschitz bound is in (7). The graph slope, affine field regularity, observer derivative and scaled comparisons required by NearTopAction.md follow just as in §3.1. In particular only $a$ needs the improved generator derivative for the lower bound on this top in $H_N$ units. With $L_0=r^\alpha$, $b\asymp L_0^{-1}$ the scaled contact delay and $m=b^{2-50e}$, the resulting timelike path is shifted up in scaled proper time by $m/\chi_N(q_0)$ at the contact label $q_0$. The error in its Lorentz square is $O(m L_0 r^{-\alpha'})$, within the strict margin. The shifted path begins at the missing point. Its variation of $\chi_N$ in the shift calculation costs $O(m b^\kappa)$ in scaled height by (7) over that step.
* After the shift the endpoint difference from the contact height in $U/L_0$ units is at most
$$
     C\big(b^{2-25e}+m b^\kappa+
              b r^{-1+\xi}+b L_0 b^\kappa r^{-1-\nu}\big)=o(m)
$$
by (9) and $2\alpha<1+\nu$, exactly the weighted comparison there. The barrier increases by at least $c' r^{-\sigma_0}b^\kappa\gg m$. Thus the final point is available, so the past continuation argument would supply the missing initial point. All estimates and tests from contact are within $U\le 1+2\mu$ for large $r$, including the shifted portion since the physical shift is $O(L_0m)=o(1)$.

Consequently all sufficiently late labels below each proposed graph obey the barrier, with a common lower radius threshold. Taking the sequence of graphs to infinity contradicts $d_N(n)=d$ since the ratio in (8) tends to one. This proves the recovery assertion by a diagonal choice of neighborhoods and tolerances.


## 4. Generator lengths and short probes

### 4.1. The lower test

Let $b_0$ be any smooth positive function strictly below $\min(d_N,b_N)$. There are several successively slightly larger targets available as in §3.1. Use the oblique initial rims of Theorem 2 with any fixed $H$ and
$$
                     P_H(n)=2/(1+|D\log H(n)|^2).
$$
Their crossings, normals, trace oscillations, immersion and boundary property through the known side are unchanged from ObliqueExterior.md. We claim that for their true lengths
$$
                    a_R(n)\ge b_0(n)/P_H(n)-o(1)                   \tag{13}
$$
uniformly. Here are the details of the change in the proof of ObliqueLimit.md §2.

Along a crossing geodesic with the stated normalization set $a_1=-\mathbf g(T,K)$ and $t=\tau-S(q)$ from its own crossing $q$, so $dt/dl=a_1$ for affine parameter $l$ on its positive part. Initially $a_1=1+o(1)$ since $W=T_o+o(1)$, and the normal $K$ has bounded boost. On bounded packets the label vector $\partial_{\bar v}$ starts at $e_4$. Its frame components in (11) vary by $o(1)$ along paths of bounded length on $C_0$ by the known derivative bound and then by $o(1)$ on each observer using $\nabla_T\partial_{\bar v}=\nabla_{\partial_{\bar v}}T$. Equation (7) gives
$$
       dh=-\mathbf g(\partial_{\bar v},\cdot)/(e_4 S)
                             +O(R^{-\alpha'}) .
$$
Thus on fixed intervals in the larger targets $a_1=1+o(1)$ and $dh/dl=P_H(n)+o(1)$ by (11), since $e_4 S=1/2+o(1)$. The same argument works for arbitrary bounded velocities with $p(q,\cdot)$ in place of $P_H(n)$ and initial energy relative to $W$. The speeds stay bounded and all the fixed packets have a margin. This proves individual existence through $t=b_0(n)/P_H(n)$ by first exit.

For the optical estimate of ObliqueLimit.md §2.1, at the crossing the pair $K,e_4$ and the physical metric on the cut have exactly the same estimates as there. The initial derivative of $a_1$ has the required $O(R^{-1+\xi})$ bound by (5) of NormalExterior.md and the derivative of $K$. All boundedness and lower comparisons used in the screen frame and tilted time coefficients persist with $W$ replacing $T_o$, including their variation estimates by the derivative bound, with no need for a rate on $W-T_o$. The fixed negative portions exist on the known side with the same observer derivative. For the common time interval use $\widehat t=t B(n_c)/B(n)$ with $B=b_0/P_H$ and center $n_c$ as there. Its differential differs from the identity by $O(R^{-1})$ on unit physical disks. In particular the optical transport uses the time variable from each individual crossing and does not differentiate a common initial time level. The trace oscillation estimate, frame and curvature inputs from ObliqueExterior.md and (11) give the same error $O(R^{-\alpha}(1+\log(R^\alpha M_R)))$ in the telescoping shear estimate of that proof. This is $o(R^{-\alpha k_0})$ for $0<k_0<\min(1/2,1-(1-\alpha)/\alpha)$. Thus immersion holds through the required interval with a margin.

For competition at a boundary point, (10) and its lift proof supply the full second path from the competitor's own crossing inside a slightly larger profile. Its $t$ length is bounded by the fixed-time lower bound on $dh/dt$ just proved, since $P_H$ has a positive minimum. Hence the crossings are within bounded physical distance and the two labels within $O(1/R)$ in the unit parametrization, by the uniform inverse angular comparison. At fixed final $h$ the projection dropping $\bar v$ has the same uniformly invertible differential as in ObliqueLimit.md §2.2. Indeed in $dh=0$ the dropped vector $\partial_{\bar v}$ pairs with the ray direction as $-P_H(n)/2+o(1)$ and the screen comparison is unchanged by adding a multiple of the generator to a variation. The bounded-disk inverse branch argument of that section excludes two labels at a meeting. The last-point and continuation argument gives (13).

### 4.2. Upper test for bounded velocities

Take $d=d_N(n)<b_N(n)$ with the neighborhood of §3.2. Given $M<\infty$ and $\epsilon>0$, choose small $\delta>0$ with $d+5\delta<b_N(n)$, $4\delta<d$, and $4\delta<\epsilon/(16 M^2)$, taking $M>1$. A violation of either bound in (4) with $o(1)$ replaced by $\epsilon$ near $n$ gives an existing observer point of height at least $d+2\delta$ and bounded physical displacement of the label from the offending crossing. To verify this, use the proof of DirectionalObstruction.md §5 up to time $(d+\epsilon/2)/p$ or first reaching $d+3\delta$. In (7) the energy control against $T$ and the speed bounds on existing prefixes give continuation of the lift exactly as there. A missing parameter is excluded by the compact diamond of the actual segment and the generating starts. The transverse segment cannot return to $h=0$ by achronality of $C_0$ and the timelike shortcut at a transverse corner.

For timelike motion use (11) first through $(d-2\delta)/p$ with a positive smooth target equal to $d-\delta$ near $n$ and sufficiently small elsewhere. This is available by lower semicontinuity. The height at that time is $d-2\delta+o(1)$ by §4.1. The covector $dh$ has time component one and spatial norm $1+O(R^{-\alpha'})$ in the $T$ frame by (7) and nullity at the sheet. The energy on the remaining interval is at most $2M$ by its differential inequality and (7). Thus $h'\ge 1/(4M)-o(1)$ for the unit timelike probe. The remaining time is at least $\epsilon/(4M)$, proving the asserted height bound unless it has already stopped at the larger height.

For achronal null motion use the straight-chord proof of ObliqueLimit.md §4 in the coordinates
$$
       \tau'=h+\bar v/2,\qquad z=(\bar v/2,y).
$$
Here $\tau'$ is an auxiliary flat comparison time and differs in differential by $o(1)$ from the actual clock $\tau$. The metric in these coordinates on any bounded physical packet on existing prefixes is $-d\tau'^2+|dz|^2+o(1)$ by (7) and the section limit (10) of ObliqueExterior.md with $y$ scaled at the crossing by $v(q)/2$. Also $d\tau'/dl=a_1(0)+o(1)$ there, bounded above and below since $p\ge1/M$. A uniform deficit of the spatial displacement relative to the $\tau'$ difference gives a timelike chord, available by past continuation since $h$ is affine on this chord. Thus the spatial displacement is the time displacement up to $o(1)$. For intervals bounded below the $L^2$ deviation of velocity from the constant chord velocity tends to zero, by expansion of the square and the pointwise speed $1+o(1)$. The initial fixed interval has $dh/dl=p+o(1)$ by §4.1 with a common small positive target. Since $h=\tau'-z_1$, the total height at the final time is $d+\epsilon/2+o(1)$ if there was no earlier stop. This proves the upper test on the open domain without a frame estimate close to missing points.

## 5. Three-dimensional balls and the direction count

Take the graphs $v=G_R(\Theta)$ of NormalExterior.md (6) for the initial spheres. For fixed small $\eta>0$ use §3.2 on the graphs
$$
                        v=G_R(\Theta)-\eta R^{\alpha'} .
$$
Obtain $q_R'$ with marking tending to $n$ and lifetime tending to $d$. Follow the outgoing generator from this point to the original graph. Its $v$ increment is $(1+o(1))\eta R^{\alpha'}$ because $e_4\Theta=O(R^{-1-\nu})$ and (6) there. The hit has form $Q(x_R)$ with $|x_R|=R$ and $x_R/R\to n$.

Take a fixed exponent $1/4<c<\alpha'/2$. For all $|x-x_R|\le R^c$ the corresponding crossing $Q(x)$ has $v$ and transported physical angular coordinates differing from those of $Q(x_R)$ by at most $C R^c$. Indeed integrate NormalExterior.md (4) along the initial straight segment, using the physical comparisons on boxes of that size extended by $e_4$ and first exit. All marks tend uniformly to $n$. Any violation in §4.2 yields on a label within an additional bounded displacement a height that we may lower to $d+2\delta$. The same is true directly for a normal lifetime exceeding $d+\epsilon$.

Interpolate from that point backwards to the label $q_R'$ in the transported angular coordinates. The $v$ interval is between $\eta R^{\alpha'}/2$ and $2\eta R^{\alpha'}$. Take
$$
       \frac{dh}{d\bar v}
                =C'\left(R^{-\alpha'}+
                           \frac{(R^c+1)^2}{\eta^2 R^{2\alpha'}}\right)
$$
and constant angular velocity with respect to $\bar v$. The metric in (7) makes this future timelike wherever it exists, since $dS/d\bar v=1/2+o(1)$ along the labels. Its total height cost is at most $C''(\eta+R^{2c-\alpha'}/\eta)$ for fixed $\eta$ and sufficiently large $R$. Choose $\eta$ small, then $R$ large, so the cost is below $\delta$. Past continuation forces $L_N(Q^{-1}q_R')>d+\delta$ in contradiction. This is a full spatial ball on the **initial** end, not only its intersection with a sphere.

For each fixed tolerance the argument controls the whole ball uniformly. Take one fixed exponent and one neighborhood having the signed estimates through a height strictly greater than $d$. Then take a diagonal sequence of decreasing positive tolerances and increasing integer boost bounds, choosing successively higher thresholds valid for all real radii beyond them. The lower bound for $L_N$ everywhere on these balls up to $o(1)$ follows from the definition of $d_N$ and convergence of the markings. NormalExterior.md (1) proves the normalized lifetime assertion. This proves (3)–(4).

By (13) and the uniform $h_0$, the hemisphere construction of DirectionalObstruction.md §3 applies to $\min(d_N,b_N)$. Indeed for requested length $A$ take the support function of Hemisphere.md §2 with $2A P_H<h_0$ on the opposite closed hemisphere and test $b_0=2A P_H$. If the minimum is infinite throughout the open hemisphere then this target fits everywhere, and the dilations can be chosen to exhaust. Thus its finite directions must meet every open hemisphere under failure. The elementary positive spanning argument of DirectionalObstruction.md §6 selects four to six as required. For finite $b_N$, fix $D>b_N$ and test neighborhood size $1/j$, exponent $1/2+1/j$, threshold and constant at least $j$. The failures must eventually occur after crossing by (2) of NormalExterior.md. For infinite $b_N$ and finite $d_N$ we proved (3)–(4). This proves Theorem 1 and the corollary.

## 6. The profile and necessity with exhaustion

Under the hypothesis of Theorem 2 the lower half of the normal $\Gamma$-limit follows at once from the definition. For finite $d_N$ use (3) for recovery, and infinity needs no other estimate. For the affine lengths the lower half follows from (13) with targets strictly below $d_N$ and approximating its value at the specified direction from below. For the upper half apply §3.2 to the crossing graphs of ObliqueExterior.md Theorem 1, shifted down by $\eta R^{\alpha'}$, then §4.2 and the same interpolation as in §5. The graph slopes $O(R)$ still give the required derivative of the graph gap along generators. The resulting points on the original graphs have marking tending to the specified direction, hence also their original rim parameters tend to it by ObliqueExterior.md (2). The normal velocities at these points have energy $1+o(1)$ and $p=P_H+o(1)$, uniformly transverse for the fixed shape. A true boundary segment is achronal, so this gives recovery for (5) by letting the tolerance decrease. The formula for the minima follows by compactness of $S^2$, by taking a subsequence of approximate minimizers and testing recovery at a minimum of the limiting function.

For necessity in the exhausting test, the upper-disk assertion of ObliqueLimit.md Theorem 2 is now available with $d_N$ in place of its profile. Indeed §§3.2, 4.2, 5 apply verbatim to (12), using the physical disks $R^c$ in the marked graph instead of the images of initial balls. One may also take the radius $\kappa R^{\alpha'/2}$ with small fixed $\kappa$ for a fixed $\epsilon$ by taking $\kappa^2/\eta$ sufficiently small in the interpolation. For graphs given on an angular patch extend by Lipschitz extension and clipping. All resulting disks eventually stay on the original patch when the limiting direction is interior to it. The necessity proof in Hemisphere.md uses only this upper test and the unconditional comparison for arbitrary exhausting domains there, and hence gives necessity for $d_N$ as claimed. Sufficiency was proved in §5.

**Scope.** Initial normal velocities and the upper bound $s_0(x)+D$ in (1) are intrinsic once the initial surface and exterior marking have been chosen. The test still measures the spacetime development. It is not a finite-order estimate in the initial constraint tensors alone. In particular no decay of signed primitives after crossing for generic data has been assumed to follow from their absolute estimate in the known region.
