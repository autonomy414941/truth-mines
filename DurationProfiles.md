# A directional duration profile at null infinity

**Paper theorem for audit.** Under the signed tidal hypothesis on existing geodesic prefixes in SparseDurations.md, we prove convergence of the available durations in the sense of lower epigraphs on the sphere of directions. In particular the **unweighted** shortest proper duration has a limit, without assuming the optical normalization is asymptotically constant in angle. The same holds under every continuous positive angular weighting. The past containment and embedded region of VisibleInterior.md extend to any continuous portion strictly below this limiting profile. A finite value in some directions does not truncate this conclusion in other directions.

## 1. Setting and results

Take the smooth four-dimensional maximal vacuum development on $\mathbb R^3$ in VisibleInterior.md §1 with initial end bounds $O_8(|x|^{-\lambda})$, $O_7(|x|^{-1-\lambda})$, $\lambda>1/2$. Use the same reference cone $C_0$ from $w=w_b$ in the known exterior with $u|_\Sigma=-w$, $v|_\Sigma=w$ on the initial coordinate spheres of area radius $w$. Use
$$
 V=-\nabla u,\quad e_3=-2\nabla v,\quad e_4=2\Omega^2 V,\quad
 T_o=e_4+e_3/4,\quad \chi=-\mathbf g(T_o,V)=1/(4\Omega^2).
$$
On $C_0$ write $S_R=\{v=R\}$. The labels $\Theta:S_R\to S^2$ are the initial coordinate angles on the rim $w=R$ transported on the known incoming null generators to $S_R$. They give a diffeomorphism for each sufficiently large $R$. The change of this marking along $e_4$ will be estimated below. Write
$$
       F(h,q)=\exp_q(hT_o(q)),\qquad q\in C_0,\quad 0\le h<L(q)
$$
for the maximal future observer geodesics. The only assumption beyond the data and the choice of a sufficiently far reference sphere is that for some $1/2<\beta\le1$ and every fixed $D>0$, for all sufficiently late starts,
$$
   \left|\int_0^h \mathcal R_q(t)\,dt\right|\le K_D\,v(q)^{-\beta}
          \quad(0\le h\le D,\ h<L(q)) .                            \tag{1}
$$
Here $\mathcal R_q$ is the signed electric tidal matrix in a parallel orthonormal rest frame.

Set $L_R(\theta)=L(\Theta^{-1}(\theta))$ on $S_R$ using the indicated identification. All limits below are for real $R\to\infty$. Use the notation $H=\chi(q)h$, $\bar v=v(q)$ and $\tau=h+\bar v/2$ on the parameter space.

**Theorem 1.** There is a unique lower semicontinuous function
$$
                           D_*: S^2\longrightarrow (0,\infty]
$$
bounded away from zero with the following properties.

* If $\theta_R\to\theta$, then $\liminf L_R(\theta_R)\ge D_*(\theta)$. This holds on every sequence of radii.
* For each $\theta$ there are choices $\theta_R\to\theta$ for **all** sufficiently large $R$ with $L_R(\theta_R)\to D_*(\theta)$.
* For every continuous strictly positive function $f$ on $S^2$,
$$
       \lim_{R\to\infty}\min_\theta f(\theta)L_R(\theta)
                              =\min_\theta f(\theta)D_*(\theta).   \tag{2}
$$

The first two assertions are $\Gamma$-convergence. They do not assert pointwise convergence along each fixed direction. Equivalently, in the compact space $S^2\times[0,C]$ the closed sets
$$
       \mathcal K_R=\{(\theta,x):0\le x\le1/L_R(\theta)\}
$$
converge in Hausdorff distance to the set defined by $1/D_*$, with $1/\infty=0$. Here $C$ can be fixed for all sufficiently large $R$ by VisibleInterior.md §3.

**Theorem 2.** Let $b:S^2\to(0,\infty)$ be continuous and strictly below $D_*$ everywhere. On the late region $0\le h\le b(\Theta(q))$ the map $F$ is defined and embedded, in fact on a neighborhood with a slightly larger smooth height bound. There holds the ambient comparison
$$
     h+\bar v/2=\sup\{v(r)/2+\mathrm{length}(\sigma):
                 r\in C_0,\ v(r)\ge v_*,\
                    \sigma\text{ future causal from }r\text{ to }F(h,q)\}
                                                                    \tag{3}
$$
with equality only on the indicated observer segment. The threshold $v_*$ may depend on the profile tested. No fixed compact weakly future trapped surface can signal to points in these regions at unbounded labels. Consequently for any sequence of signals from such a surface to existing probe points with $\bar v\to\infty$ and $\Theta(q)\to\theta$,
$$
                            \liminf h\ge D_*(\theta).              \tag{4}
$$
If $D_*$ is identically infinite, complete future null infinity in the sense of [Christodoulou A26](https://www.math.tecnico.ulisboa.pt/~jnatar/nonarxivpapers/Christodoulou.pdf) follows by FreeFall.md. The case of nonconstant $D_*$ is allowed in the argument. Existence of a vacuum example realizing that case is not asserted.

## 2. Admissible weights

Use a fixed exponent $1/2<\alpha'<\beta$ with a sufficiently small exterior loss $\xi<1-\alpha'$ as in ExteriorDelay.md §2. In particular $0<c\le\chi\le C$. We will use smooth positive weights $a(q)$ on the late part of $C_0$ satisfying, for some $\nu>0$,
$$
    a+a^{-1}\le C,\qquad |d_{S_R}a|\le C R^{-1+\xi},\qquad
                         |e_4 a|\le C R^{-1-\nu}.                 \tag{5}
$$
All intrinsic angular derivatives here use the physical cut metric. A key example is
$$
                          a=f(\Theta)/\chi
$$
for smooth strictly positive $f$. For $\chi$ the full tangential derivative bound and the improved generator bound follow from (6) and the estimate for $e_4(\log\Omega)$ in ExteriorDelay.md §2. We verify the estimates for the marking.

On the known incoming $v=R$ sheets extend $\Theta$ constantly along $e_3$, from the initial coordinate angles. The angular comparison in ExteriorDelay.md §2 along the entire ray gives $|d_S\Theta|\le C/R$, using a fixed smooth metric on the target. To bound $e_4\Theta$, put $X=\Omega^2 e_3$, so $Xu=1$, $Xv=0$ and $e_4u=0$, $e_4v=1$. The bracket $[X,e_4]$ is angular. Its physical norm is bounded by $C R^{-1}(R/|u|)^\xi$ by the exterior connection and lapse bounds. For $|u|\ge\sqrt R$ this bound has the extra factor $C|u|^{-\lambda/2}$ since only the mixed tangential torsion terms enter, with zero flat value. These are precisely the variable initial-radius estimates recalled after (5) in that note. On the initial section $e_4-X$ is tangent to $\Sigma$, orthogonal to the sphere and differentiates $w$ to one. It is the unit spatial normal divided by its action on $w$. Thus $|e_4\Theta|\le C R^{-1-\lambda}$ there since $X\Theta=0$ and the radial coordinate field annihilates the initial coordinate angles. Integrating
$$
                  X(e_4\Theta)=[X,e_4]\Theta
$$
in $u$ now gives $|e_4\Theta|\le C R^{-1-\nu}$ for some $\nu>0$. Indeed the bracket without the angular derivative integrates to $O(R^{-\lambda/4})$ on $|u|\ge\sqrt R$ and to $O(R^{-1/2+\xi})$ on the remaining interval. The calculation may be made componentwise in the standard embedding $S^2\subset\mathbb R^3$. This proves (5) for the stated weights.

## 3. Weighted minima by first contact

Define
$$
        m_a(R)=\min_{q\in S_R} a(q)\chi(q)L(q),\qquad
                                U=a(q)H .
$$
The proof in SparseDurations.md §§2–5 gives convergence for $a=1$. We give the full modifications for (5). In local physical label coordinates transported along $e_4$ about $\bar v=R$, on existing prefixes of fixed bounded height, FreeFall.md §2 gives
$$
  -T^\flat=d\tau,\quad T=\partial_h,\qquad
  |\nabla T|_{G_T}\le C R^{-\alpha'},\qquad
               G_T=\mathbf g+2T^\flat\otimes T^\flat.              \tag{6}
$$
The metric $G_T$ is uniformly comparable to the coordinate metric for $|\bar v-R|\le c R^{\alpha'}$. The past continuation argument on this abstract open domain applies to any prescribed path which is future causal wherever it exists and has its later point available, as long as the prescribed parameters stay bounded over a compact set of labels. This follows from compactness of the causal diamond of the generating segments and ordinary geodesic continuation as in FreeFall.md §2.

As in SparseDurations.md (4)–(5), $dU/d\bar v=C R^{-\alpha'}$ at fixed transported angle gives a future timelike path on bounded nonnegative heights for a sufficiently large constant. Indeed the derivative of $h=U/(a\chi)$ has a favorable term bounded below by $c\,dU/d\bar v$ with error $O(R^{-1+\xi})$. Thus for $v_1\le v_2$ in this local range,
$$
               m_a(v_1)\ge B-C R^{-\alpha'}(v_2-v_1)
                          \qquad\text{if }m_a(v_2)\ge B             \tag{7}
$$
for $B$ in a fixed compact subinterval of $(0,\infty)$.

Choose parameters in the following order:
$$
 \begin{gathered}
   1/2<\alpha<\alpha',\qquad 2\alpha<1+\nu,\qquad
   0<e<10^{-4},\quad 200e<\kappa<1/2,\\
                1<\sigma<\alpha(2-\kappa-50e).
 \end{gathered}                                                       \tag{8}
$$
Take $\kappa,e$ sufficiently small after $\alpha$. Suppose $m_a(S)\ge B$. For a large fixed $C_*$ put
$$
                  b_S(v)=B-C_* S^{\alpha-\alpha'}-v^{1-\sigma}.
$$
We claim $m_a(v)>b_S(v)$ on $v_0\le v\le S$ for a sufficiently large fixed $v_0$, uniformly in the indicated compact range of $B$. It holds on the final $10S^\alpha$ by (7). If not, take the largest failure $R$ by lower semicontinuity. Then (7) from the right and the existence of a minimizing label $q_0$ give
$$
 \begin{aligned}
  m_a(R)&=b_S(R)=B_0,\qquad
                  L(q_0)=B_0/(a(q_0)\chi(q_0)),\\
  m_a(\bar v)&\ge B_0-C R^{-\alpha'}(R-\bar v)_+
               \qquad (|\bar v-R|\le 4R^\alpha).
 \end{aligned}                                                       \tag{9}
$$
We take $v_0$ so large that $B_0$ stays bounded away from zero. The first line describes a **missing** point at the finite endpoint of the observer at $q_0$.

### 3.1. A moving upper edge

Scale lengths by $L_0=R^\alpha$ in the label box, put $\zeta=(\bar v-R)/L_0$, let $y$ be the scaled angular labels transported along $e_4$ with origin at $q_0$, and put
$$
         b=\frac{B_0}{a(q_0)L_0},\qquad m=b^{2-50e},\qquad d=b^\kappa .
$$
Thus $b$ is the **unweighted affine delay** $H/L_0$ at contact. As a smooth artificial top in (9) use
$$
        \frac{H_{\rm top}}{L_0}
            =\frac{B_0/L_0-C R^{-\alpha'}\phi_b(-\zeta)}{a(q)}
                                                          -m/16 ,   \tag{10}
$$
where $\phi_b$ is an upper smooth approximation to the positive part within $b$, with derivative in $[0,1]$, and $C$ is sufficiently large. The top is inside the domain of existence, has uniform scaled Lipschitz bounds also in proper time, and on a fixed box satisfies
$$
  H_{\rm top}/L_0\ge b-m/8-C' b\big((-\zeta)_++|y|\big),\qquad
                       H_{\rm top}/L_0\ge c b .                     \tag{11}
$$
Indeed the scaled angular variation of $a$ is at most $C L_0 R^{-1+\xi}|y|$ and its longitudinal variation along the reference generator costs at most $C L_0 R^{-1-\nu}$. The latter costs $O(R^{-1-\nu})=o(m)$ in (10) by (8). The error from smoothing the positive part is also $o(m)$ since $R^{-\alpha'}=o(b)$. All variations of $a$ itself on bounded scaled boxes tend uniformly to zero. The scaled HalfBox.md chart up to (10) and the hypotheses for the metric, affine field and graph in NearTopAction.md follow as in SparseDurations.md §4. In particular we only use the observed bounds at already existing parameters.

For clarity, the additional term $C'b|y|$ in (11) is allowed in the conclusion (2) of NearTopAction.md. Here is the localization check. The unshifted angular origin follows the whole reference generator $\Gamma$. At the nearby graph point $Q$ used in §3 there, $\zeta(Q)\ge-C(|x|+\rho^{1+\gamma})$ and also $|y(Q)|\le C(|x|+\rho^{1+\gamma})$ by the bi-Lipschitz comparison, with $\gamma=1-e$. Moving by a translation of size $O(b)$ changes either estimate by $O(b)$. Thus the extra cost in (11) is bounded by
$$
                 C b(|x|+\rho^{1+\gamma})+C b^2 .
$$
It is paid by the same inward shift $-C_2 b(\rho^2+|x|^2)^{\gamma/2}E$ in the disk test of (8) there and the margin $m$. Increasing $C_2$ changes only fixed constants in the differentiated estimates. At the central path and its corrections the extra cost is $O(b^2)$, also absorbed by $m$. The unshifted tests at zero translation use only the uniform lower bound $cb$. These are all uses of the numerical lower boundary profile in that proof. In particular no smoothing radius must be decreased by a further power.

Use the resulting future timelike path from scaled delay $b-m$ for time $d$ and shift it up by $m/\chi(q_0)$ in scaled proper time. It now starts at the missing point and remains future timelike wherever it exists. Indeed in physical flow coordinates the scaled component error under this translation is $O(m L_0 R^{-\alpha'})$ by (6), which is $o(b^{2-65e})$, smaller than the squared timelike margin in NearTopAction.md (2). The future sign is unchanged by (6). The endpoint label $q_d$ satisfies
$$
        c L_0 d\le \bar v_d-R\le C L_0 d,\qquad |y(q_d)|\le C b .
$$
The second bound uses the $O(b)$ distance from $\Gamma(d)$ and the transported angular marking in this box. The final shifted delay $H/L_0$ equals $b+O(b^{2-25e}+md)$ as in SparseDurations.md (11). Returning to the weighted variable,
$$
 \left|\frac{U_{\rm end}-B_0}{L_0}\right|
        \le C\big(b^{2-25e}+md+
                  b R^{-1+\xi}+ b L_0 d R^{-1-\nu}\big)=o(m).
$$
Here $L_0 b=O(1)$, $\alpha<1-\xi$, and $2\alpha<1+\nu$. But the scaled barrier rises by at least $c R^{-\sigma}d\gg m$ by (8). So the final shifted point exists and the past continuation property forces existence of the missing initial point, a contradiction.

Letting $S\to\infty$ on appropriate sequences proves convergence of $m_a(R)$, possibly to infinity. In fact for $B$ in the fixed positive compact range and at most its limit superior, $m_a(R)\ge B-R^{1-\sigma}$ for all sufficiently large $R$. At equality approximate $B$ from below in a slightly larger compact range.

## 4. Recovering the profile

For smooth positive $f$ apply the preceding result to $a=f(\Theta)/\chi$. For continuous positive $f$ use multiplicative uniform approximation or, equivalently, uniform approximation of $1/f$ in the reciprocal maximization. The sets $\mathcal K_R$ are nonempty compact by lower semicontinuity of $L_R$ and the uniform positive lower bound in §1. Every Hausdorff subsequential limit is the hypograph of a nonnegative upper semicontinuous function $j$ and contains the full zero section. Convergence of $m_a(R)$ determines
$$
                         \max_{\theta} g(\theta)j(\theta)
$$
for every continuous $g>0$, by taking $g=1/f$. It determines this maximum for nonnegative $g$ as well, by approximation. These maxima determine $j$ pointwise. For example choose $g$ equal to one at a given point, bounded by one and supported in shrinking neighborhoods of it. The maxima tend to the value of $j$ by upper semicontinuity. Compactness of the hyperspace of nonempty compact subsets of a compact metric space now gives convergence along all $R\to\infty$. Set $D_*=1/j$ with the extended convention. Hausdorff convergence gives the lower bound for any sequence of angles and recovery by approximating the top point of each vertical segment. When $j(\theta)=0$ the lower bound already gives recovery. This proves Theorem 1.

## 5. Ambient comparisons below a weighted height

We record the corresponding change in the **lower** action estimate. Let $a$ satisfy (5). Assume for fixed $0<B<B_1<B_2$ that the slab $0\le U\le B_2$ exists at all late labels, with the upper edge inside the open domain. Then the embedding, ambient comparison and causal lifting in VisibleInterior.md §2 hold through $U=B$, with lifts inside $U\le B_1$ down to the late bottom time. The restriction of $a$ to the slab means its value at the observer start.

In detail take the exponents of that §2 with $1/2<\alpha<\alpha'$. Here use its lower-action exponents $\delta,\kappa,e$ with $\alpha(1+\delta)>1$ and $100e<\min(\kappa,1-\delta-\kappa)$. Consider a causal arc in $B\le U\le B_1$. In each step let $b=H_{\rm start}/L_0\asymp L_0^{-1}$ and $d=b^\kappa$, $L_0\asymp R^\alpha$, where $R$ is the starting label. Over the fixed scaled chart the oscillation of $a$ is at most $C L_0 R^{-1+\xi}=o(1)$ by (5). Thus the delay margin in (5)–(6) of VisibleInterior.md is still a fixed positive multiple of $b$ at the translations used there, since the top has height $B_2/a(q)$ in $H$. It remains uniformly Lipschitz in the scaled flow chart. The estimate in that note remains
$$
           H_{\rm end}-H_{\rm start}\ge c L_0 J-C L_0 b^{2-60e},
$$
where $J$ is the integral of the squared translation velocity in scaled coordinates. The endpoints differ from their reference generator at the corresponding parameters by $O(b)$ in scaled coordinates. In physical units the label displacement transverse to the transported angle is thus $O(1)$ at both ends, and the longitudinal displacement is $O(1+L_0 d)$. Hence
$$
       |a_{\rm end}-a_{\rm start}|\le
                      C R^{-1+\xi}+C L_0 d R^{-1-\nu}.
$$
Choose $2\alpha<1+\nu$ as in (8). Then the right side is $o(b)$ by this inequality and $\alpha<1-\xi$.

Multiplying the action estimate by the final weight and accounting for this difference, a displacement stop still loses nothing in $U$ since its positive contribution is at least $c b/d$. On full steps the extra cost per unit physical time $\tau$ is at most
$$
              C R^{-1+\xi-\alpha(1-\kappa)}+C R^{-1-\nu}.
$$
Choose $\xi<\alpha(1-\kappa)$, possible by $\xi<1-\alpha'$ and sufficiently small $\kappa$. Both costs are integrable. The last partial step has vanishing cost. Thus $U$ cannot decrease from $B_1$ to $B$ in the late slab. The lift proof of VisibleInterior.md §2.2 now applies, as do the tilted boxes of §§3–4. Their tested centers can be kept a fixed positive height below a larger target by the uniform bounds and the $o(1)$ variation of $a$ on a box. Consequently there is no signal from a fixed compact weakly trapped surface at arbitrarily late labels with $U\le B$.

For the given $b(\theta)$ in Theorem 2, compactness and lower semicontinuity give a uniform positive gap below $D_*$. Choose a smooth positive $\widetilde b$ strictly between them and slightly enlarge it by a fixed factor while keeping it strictly below $D_*$. Set $a=1/(\chi\widetilde b(\Theta))$. By Theorem 1 the enlarged heights exist eventually and $U=h/\widetilde b(\Theta)$. Choose constants $B<B_1<B_2$ between $\max(b/\widetilde b)$ and the available factor. The conclusions follow. For (4), if the lower limit were smaller, choose a finite height strictly between it and $D_*(\theta)$, below $D_*$ on a neighborhood by lower semicontinuity. A positive continuous profile below $D_*$ can be chosen equal to that height on a smaller neighborhood and small elsewhere. The visibility conclusion for this profile gives a contradiction.

The theorem concerns angular lower envelopes of actual proper lifetimes. It does not pass from a singularity on one geodesic to visibility from infinity, or from a continuous interior profile to existence on its limiting graph.
