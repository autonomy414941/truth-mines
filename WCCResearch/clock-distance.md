# Exact proper-time distance between terminal regions

**Research proof for audit, 30 December 2026.** At fixed bounds on the initial shadow and proper time, the maximum length a clock can keep after escaping every compact region is exactly a distance between two limiting pasts. The start can be chosen **minimal**, and the finish can be the **largest union**. In four-dimensional vacuum the longest clock produces a whole ordered family on which all the time distances are equalities. We give a moving upper bound, including when the centers are perturbed within the constraint manifold.

## 1. Definitions and theorem

Use [the compact space of terminal pasts](terminal-space.md), abbreviated $\mathscr T=\mathscr T(K,H)$. For $P,Q\in\mathscr T$ put
$$
                    D(P,Q)=\inf_{x\in P^+}u_Q(x),\qquad
                    u_Q(x)=\sup_{y\in Q}d(x,y).                     \tag{1}
$$
The superscript denotes the restriction to $J^+(\Sigma)$. One may take the infimum on all of $P$ by advancing inside the past. Let $T$ be a smooth Cauchy time with $T=0$ on $\Sigma$ and unbounded above on every future-inextendible causal curve. Set
$$
  \mathcal B=\{y\in I^+(\Sigma):J^-(y)\cap\Sigma\subset K,\ \tau(y)\le H\},
\quad
  \Lambda=\lim_{A\to\infty}\sup\big(\{0\}\cup
           \{d(x,y):\ T(x)\ge A,\ x\ll y\in\mathcal B\}\big).         \tag{2}
$$
The same value is obtained by removing compact subsets of the spacetime with an arbitrary compact exhaustion whose interiors cover it. Indeed all the relevant events after the initial slice lie in $J^+(K)$, which is compact through every bounded positive Cauchy level. It is a limit of suprema in $[0,H]$.

**Theorem 1.** In the setting of the terminal-space theorem, $\mathscr T$ is empty if and only if $\mathcal B$ is relatively compact. With value zero for the maximum over an empty family, we have
$$
 \boxed{\quad
    \Lambda
       =\max_{P,Q\in\mathscr T}D(P,Q)
       =\max_{\substack{P\in\mathscr T\\P\ \rm minimal\ TIP}}
                                              D(P,P_*) .\quad}       \tag{3}
$$
Here $P_*$ is the union of the whole family. The first maximum uses **all** terminal regions with the caps, including the decomposable ones. The expression on the right can be computed using any one cofinal curve in each indicated minimal past by taking a limit of $u_{P_*}$ along that curve.

If $\Lambda=L>0$, there are terminal pasts $P_s$ for $0\le s\le L$ with $P_0$ minimal, $P_L\subset P_*$, and, for all $s<t$,
$$
   P_s\subsetneq P_t,\qquad
   D(P_s,P_t)=t-s,\qquad
   D(P_s,P_*)=L-s,\qquad
   u_{P_t}\ge u_{P_s}+t-s\ \text{on }P_s.                            \tag{4}
$$
They arise from escaping, maximizing timelike segments. For vacuum they satisfy the [escaping-clock](escaping-clocks.md), [timelike index](clock-cones.md) and [null index](clock-sky.md) conclusions with parameter length $L$. There is also a simultaneous limit on the minimal starting region. For every $p\in P_0^+$,
$$
 0\le u_{P_s}(p)-s-u_{P_0}(p)
                 \le u_{P_*}(p)-L-u_{P_0}(p).                       \tag{5}
$$
The right side tends uniformly to zero as $p$ escapes compact sets in $P_0^+$, and $u_{P_0}(p)\to0$. Thus all the clock readings $u_{P_s}(p)$ there converge uniformly in $s$ to $s$.

## 2. The order and upper semicontinuity

If $P\not\subset Q$ then $D(P,Q)=0$. If $P\subset Q$ then
$$
                D(P,Q)=\inf_{x\in P^+}(u_Q(x)-u_P(x)).
                                                                    \tag{6}
$$
In fact for $x\in P$ take timelike successors $z\in P^+$ with lengths from $x$ tending to $u_P(x)$, using advancement in the past if necessary. By concatenation, $u_Q(x)\ge u_P(x)+D(P,Q)$. The reverse bound in (6) is immediate from $u_P\ge0$. In particular $D(P,P)=0$. For $P\subset Q\subset R$ this gives
$$
                D(P,Q)+D(Q,R)\le D(P,R)\le H(R)-H(P).              \tag{7}
$$
The upper bound uses the supremum on the initial slice. A strict positive distance is stronger than strict inclusion.

The function $D$ is upper semicontinuous on $\mathscr T\times\mathscr T$. In fact, in any converging pair $P_i,Q_i\to P,Q$ with the strong local convergence of the terminal-space theorem, let $d_*$ be a limit of $D(P_i,Q_i)$ along a subsequence. Every compact subregion of $P$ above the initial slice is eventually inside $P_i$. Hence $u_Q\ge d_*$ almost everywhere there by strong local $L^1$ convergence. This implies $u_Q(x)\ge d_*$ for all $x\in P^+$ by advancing slightly inside the past to a good point if $d_*>0$. The argument holds also for moving data and needs no upper semicontinuity of $u_Q$ at an individual point.

## 3. The endpoint calculation

If $\mathcal B$ is not relatively compact, take escaping events there. The finite-shadow theorem gives a limiting past in $\mathscr T$. Conversely any $P$ in $\mathscr T$ contains events in $\mathcal B$ at arbitrarily late levels. The compactness of the family and upper semicontinuity prove attainment of the first maximum when nonempty. Shrinking its start to a minimal sub-TIP and enlarging its end to $P_*$ cannot decrease (1).

For $P,Q\in\mathscr T$ with $D(P,Q)>0$, take arbitrary escaping events in $P^+$. At each one the available proper time to $Q$ is at least $D(P,Q)$ by definition. Every target in $Q^+$ above the initial slice belongs to $\mathcal B$. Taking lengths below $D(P,Q)$ proves $\Lambda\ge D(P,Q)$.

Conversely, if $\Lambda>0$ take maximizing segments $x_i\to y_i$ with $T(x_i)\to\infty$, $y_i\in\mathcal B$ and lengths $L_i\to\Lambda$. Apply finite shadows to both endpoints, giving limiting pasts $P,Q\in\mathscr T$. Any $p\in P^+$ strictly above the initial slice is eventually in $I^-(x_i)$, so $d(p,y_i)\ge L_i$. Strong convergence gives $u_Q\ge\Lambda$ almost everywhere inside $P^+$ and hence everywhere there as in §2. This proves (3).

In a minimal $P$ the values of $u_Q$ for $Q\supset P$ tend to $D(P,Q)$ along **every** escaping sequence in $P^+$. Indeed choose one point of $P^+$ with value within $\epsilon$ of the infimum. By [minimal cofinality](minimal-limits.md), all sufficiently late points in $P^+$ are after that point. Apply monotonicity. This observation also follows along any one cofinal timelike curve inside $P$ from the definition of its past. The uniform assertion uses minimality.

## 4. An entire family with equality

Fix $P_0$ attaining the final maximum in (3). Choose $x_i\in P_0^+$ escaping, and choose $y_i\in P_*$ with $d(x_i,y_i)$ approaching $u_{P_*}(x_i)$ to within $1/i$. These lengths tend to $L$ by §3. Use maximizing segments, including their endpoints, linearly parametrized on $[0,L]$ with speeds $L_i/L\to1$. They lie inside $P_*$. The construction in [escaping clocks, §1](escaping-clocks.md) gives limiting $P_s\in\mathscr T$ for all parameters. The actual past limit at the first endpoint is precisely $P_0$ by cofinality and containment. The last limit is contained in $P_*$ since any strictly interior point eventually preceded an event there. In fact every $P_s$ is contained in that past.

Concatenation and strong local convergence as in §3 give $D(P_s,P_t)\ge t-s$ and inclusion for every pair in order. Applying (7) along $P_0,P_s,P_t,P_L,P_*$ gives all the equalities in (4), and (6) gives the last inequality there and (5). The cofinality assertion in §3 applied to both $P_*$ and $P_0$ proves the simultaneous limit. The estimates of the clock papers apply with speeds tending to one. For precision one can restrict to each closed interval in $(0,L)$ and work with the varying speeds. The unit-speed sky integrals use $d\sigma_i=(L_i/L)\,ds$. The timelike angle in the derivative is multiplied by $L_i/L$, and reception differentials in the new parameter by its reciprocal. Thus all bounds change only by factors tending to one. This proves the theorem. $\square$

The map $s\mapsto P_s$ above has bounded variation in the metric $\Delta$. Indeed $\Delta(P_s,P_t)=V(P_t)-V(P_s)$ for $s\le t$ and $V(P_*)<\infty$. By the cone estimate (3) of escaping clocks, the variation on each subinterval is also bounded **below** by $I_\Sigma^{3/2}|P_0\cap\Sigma|(t-s)/(6\sqrt\pi)$ in the marked problem. Its inverse on its image is therefore Lipschitz. We do not need to assert continuity of this map at all parameters.

## 5. Uniform tails at a residual center

For data $d_i\to d$ as in the moving terminal-space theorem, take arbitrary escaping arcs as in (2), allowing the indicated convergence of the shadow and height caps from above. Their lengths have limsup at most $\Lambda(d;K,H)$. Indeed take a positive subsequential limit of lengths, allow maximizing replacements and use the two endpoint comparison in §3. This assertion also covers the case of comparisons through levels increasing by diagonal selection, with no common global time function. Thus
$$
               \limsup_i \Lambda(d_i;K_i,H_i)\le\Lambda(d;K,H).
                                                                    \tag{8}
$$
For example, apply the moving compactness and upper semicontinuity directly to the maximizing pairs. More strongly, if $\Lambda(d;K,H)=0$, for every $\epsilon>0$ there is a fixed compact comparison and a full neighborhood of $d$ such that every arc with the stated caps that begins outside this comparison has length less than $\epsilon$. The proof is by a contrary sequence with the starts outside successively larger comparisons. One can enlarge $K$ and $H$ by a common sufficiently small positive margin in this assertion, dependent on $\epsilon$.

On the zero branch every member $P$ of the family has regular future remaining time on its positive-time part, in the sense of local uniform convergence and vanishing at the escaping end. A precise formulation is that $u_P$ is continuous on $J^+(\Sigma)$ with zero extension, and tends uniformly to zero on the escaping part of $P^+$. These conclusions hold uniformly along converging terminal regions with the moving caps. For the tail bound use (2) directly with targets in the regions. For continuity, a violation of the upper bound under compact comparison gives maximizing segments with an excess over the limiting $u_P$ bounded below. At any fixed comparison level a limit of their prefixes has endpoint in $\overline P$ and hence length at most $u_P$ at the initial point. Diagonal passage gives escaping remainders of positive length, exactly as in [finite shadows, §5](finite-shadows.md). The lower bound is by compact interior comparison. Consequently all the time functions on the zero branch have unit-speed calibrated rays at **every** positive foot. To see this, take segments realizing the supremum in the limit. Their targets must escape by advancement in the open past or by following the selected approximating chains. A limit on compact slabs has full proper length by the uniform tail result, so is timelike, is maximizing on every prefix, and realizes the calibration by concatenation. On the positive region this gives local Lipschitz continuity and semiconvexity as in [minimal limits, §4](minimal-limits.md).

Conversely if the time of $P_*$ tends to zero on its escaping part then (3) gives $\Lambda=0$. The conclusion is read vacuously for the empty family. The positive branch creates a pair of terminal regions separated by a fixed proper-time gap with all of (4). It is stronger than the existence of a finite-height TIP. None of these alternatives alone addresses whether a signal from the singular region can be observed indefinitely far out in the end.
