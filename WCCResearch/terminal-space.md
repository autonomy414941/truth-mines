# Compactness of all terminal past regions with bounded height and shadow

**Research proof for audit, 30 December 2026.** We extend [finite shadows](finite-shadows.md) from individual escaping events to arbitrary unions of terminal pasts. This gives a compact space with strong convergence of the time functions and their first derivatives on the initial slice. This space is useful even when limits of indecomposable pasts can be decomposable. We also allow arbitrary sequences of marked vacuum data tending to a residual center.

## 1. The family

Let $M$ be a smooth globally hyperbolic spacetime of dimension four, with timelike convergence and a smooth marked spacelike Cauchy slice $\Sigma$. Use $d$ for time separation, $\tau=d(\Sigma,\cdot)$ and $A^+=A\cap J^+(\Sigma)$. Fix compact $K\subset\Sigma$ and $0<H<\infty$. Let $\mathscr T(K,H)$ consist of nonempty open past sets $P=I^-(P)$ satisfying
$$
    \overline{P\cap\Sigma}\subset K,\qquad
    H(P):=\sup_{P^+}\tau\le H,\qquad P\text{ is a union of TIPs}.    \tag{1}
$$
A TIP is the chronological past of a future-inextendible causal curve. Here $\Sigma$ is a Cauchy surface for the full spacetime. For $P$ as in (1) put
$$
 u_P(x)=\sup_{y\in P}d(x,y),\qquad V(P)=\operatorname{vol}(P^+),\qquad
        \Delta(P,Q)=\operatorname{vol}(P^+\triangle Q^+).
$$
The remaining time $u_P$ is lower semicontinuous and is defined by zero outside $P$. On $P$ it satisfies $u_P(x)\ge d(x,q)+u_P(q)$ for $x\le q\in P$. If $W\subset P$ is any union of TIPs, each of its chronological predecessors can be continued to arbitrary Cauchy levels inside $W$. Indeed, inside the past of an endless curve a timelike predecessor can be joined to a point of the curve at any sufficiently late time, then that arrival can be displaced a little to its past. This gives
$$
        P=I^-(P\cap I^+(\Sigma)),\qquad H(P)=\sup_{\Sigma}u_P.
$$
Thus the part before $\Sigma$ is determined as well. There is no need for every point to lie on an endless **timelike maximizer** in making these observations. Every $p\in P^+$ has $J^-(p)\cap\Sigma\subset K$, by advancing once inside $P$.

**Theorem 1.** The space $\mathscr T(K,H)$, possibly empty, is compact metrizable with metric $\Delta$. Convergence is exactly compact interior inclusion and compact exterior exclusion, where the exterior is the complement of the closure and one tests the full spacetime. These comparisons give local convergence of closed boundaries, Hausdorff convergence of the initial closures and convergence of $H(P)$ and $V(P)$. The map $P\mapsto u_P|_\Sigma$ is continuous into $W^{1,1}(\Sigma)$. The analogous strong convergence holds locally on any fixed smooth later spacelike Cauchy slice and in spacetime above the initial slice. At almost every positive point of the function on any such cut, there is a calibrated timelike geodesic with full lifetime $u_P$ as in [finite shadows, (2)](finite-shadows.md).

For the moving version take arbitrary marked vacuum data $d_i\to d$ at a residual center as in [complete rays, §2](complete-rays.md), in the full critical topology or relative to a fixed leading class or open patch. Use $\mathscr T_i(K,H)$ in their respective developments. Any choice $P_i\in\mathscr T_i(K,H)$ has a subsequence converging by compact comparisons to $P\in\mathscr T(K,H)$ with all the preceding geometric convergence conclusions. This holds also for varying compact $K_i$ contained in every neighborhood of $K$ eventually and for $H_i$ with $\limsup H_i\le H$.

For a nonempty family the union
$$
                          P_*=\bigcup_{P\in\mathscr T(K,H)} P        \tag{2}
$$
is its greatest element. We do **not** require this union to be indecomposable. Each member contains a minimal TIP in the family, and each member is a union of a countable family of TIPs. The uniform bound $H$ is part of the definition, including for subpasts.

## 2. Compactness of the pasts

The compact-containment convergence follows after subselection by the dense point argument of [finite shadows, §2](finite-shadows.md), also for these pasts. Choose curves in $P_i$ from $K_i$ to arbitrarily late levels, then take a limit to obtain nonemptiness. For any point $p\in\overline P$ take approaching interior points in the approximating pasts and causal continuations inside them to arbitrarily late levels. Compact comparison and a diagonal choice give a future-endless causal curve from $p$ in $\overline P$. Conversely this curve property implies the union condition. Indeed, for $x\in P$ advance to $p\in P$ strictly later than $x$, and the chronological past of any such curve from $p$ contains $x$ and lies in $P$ by push-up and openness. Boundary curves are null generators by achronality. Strict comparisons give the shadow and height caps at the limit. In the moving argument all high levels can be chosen successively in the comparisons with spatial and temporal margins as in [minimal limits, §2](minimal-limits.md). The closure of a trace on any indicated slice equals the trace of the closure, and the boundary has zero slice volume by the short null cone argument. This gives the stated trace and boundary convergence.

The normal comparison and (3) of finite shadows give tightness of all positive-time volumes with these caps. The argument there uses membership in $D^+(K)$ and $\tau\le H$, which hold on all of $P^+$. In particular the volumes converge by compact convergence of the indicators almost everywhere and exhaustion. In a fixed spacetime this gives convergence in $\Delta$. It is a metric, since if two open pasts differ, some open part of the difference lies outside the closure of the smaller on that part, by advancing timelike inside one past. This can be done strictly above $\Sigma$ by the union property, so $\Delta>0$. Every sequence has a compact-containment converging subsequence as proved above. Therefore convergence in $\Delta$ also implies compact-containment convergence, by applying the same argument to any violating subsequence. This proves compactness. The union assertion in (2) follows directly from (1), including the caps. A countable subcover by TIPs suffices by second countability. The minimal sub-TIP assertion follows by the nested-chain argument in [minimal limits, §2](minimal-limits.md), applied inside any one of the constituent TIPs.

## 3. Finite envelopes of distances

We give details of the analytic compactness since it is important that the number of selected targets need not be bounded. For each $i$ first allow a finite nonempty family $F_i$ of events with caps (1) for each shadow and time, and with **all its members** escaping every fixed compact comparison as $i\to\infty$. Set
$$
           U_i=\bigcup_{y\in F_i} I_i^-(y),\qquad
           v_i=\max_{y\in F_i} d_i(\cdot,y).
$$
Pass to a limiting past $P$ as in §2, this time following each path to its target. It is in $\mathscr T(K,H)$ by the same argument, and $\liminf_i v_i(x_i)\ge u_P(x)$ for compared $x_i\to x$. We claim that all the estimates in [finite shadows, §§3–4](finite-shadows.md) continue to hold, with exactly the same radial factor and constants.

First the positive maxima are locally Lipschitz on their positive sets. At a differentiability point on a cut, every maximizing segment to an active target has the same initial velocity by first variation of a short smooth lower support. Distinct active targets are then impossible since the lengths agree. Discard the finitely many critical-image exceptions per family as in the polar slice argument. For a selected foot and its segment $\gamma$ of length $l$ to $y\in F_i$,
$$
                         v_i(\gamma(t))=l-t\qquad(0<t<l).           \tag{3}
$$
Indeed any larger value would improve the initial maximum. This proves disjointness of the open segments over different feet, **including different targets**, by the corner argument and acausality. Thus the last-fraction volume estimate becomes
$$
       \frac{h^4}4\int_F v_i\sqrt{1+|Dv_i|^2}\,d\mu_{Y_i}
          \ \le\ \operatorname{vol}_i
                \{\text{last fractions over the selected feet }F\}   \tag{4}
$$
for $0<h<1$. Its right side is bounded by the same total volume as before, or by the same tight tail on bad feet. No factor $\#F_i$ occurs.

Second, the weak graph inequality (7) of finite shadows holds on the positive set for $v_i$. Here is the maximum argument for two locally positive functions $f,g$ satisfying that inequality. Use $\mathcal A(p)=p/\sqrt{1+|p|^2}$. Test their inequalities with $\varphi\chi_\delta(f-g)$ and $\varphi(1-\chi_\delta(f-g))$, where $\varphi$ is nonnegative and smooth with compact support, and $\chi_\delta$ is a smooth nondecreasing cutoff from zero to one on $(0,\delta)$. In the version
$$
      \int \mathcal A(Df)\cdot D\psi\le
           \int\left(\kappa+3/(f\sqrt{1+|Df|^2})\right)\psi
$$
the extra term on the left after adding is
$$
        \int\varphi\chi_\delta'(f-g)
                   (\mathcal A(Df)-\mathcal A(Dg))\cdot (Df-Dg)\ge0.
$$
Monotonicity follows by convexity of $\sqrt{1+|p|^2}$. The tests are admissible by local Lipschitz approximation. Drop the term, then pass to the limit with the gradients agreeing almost everywhere on the equality set. At points where only one of the functions is positive the larger function is fixed on a neighborhood by continuity. A partition of unity and induction give the result for every finite family, using just the distances positive on the respective patches.

The bad-foot estimate, convergence in measure and uniform integrability on $\{v_i\ge a\}$ now follow verbatim from (4) and compact comparison as in finite shadows. For clarity, on good feet the segment through $(1-h)v_i$ is in a common compact comparison and the limiting length through this fraction cannot exceed $u_P$ at that foot. The volume bound on bad feet gives an arbitrarily small exceptional measure at fixed $h,a>0$. The weak inequality gives (8) of finite shadows uniformly near zero. The quadratic lower supports at bounded velocity apply to $v_i$ by choosing the active target. Hence $v_i\to u_P$ strongly in the stated $W^{1,1}$ spaces. The proof of convergence of heights uses a maximizing target and foot among the finitely many. The height is also the supremum of $\tau_i$ over $U_i^+$ by approximation from the past. At almost every positive foot compact convergence on all proper prefixes follows after subselection, and the limiting maximizing geodesic has full lifetime $u_P$ since every possible selected target escapes.

## 4. Approximation of arbitrary unions

In one spacetime and for one $P$ in the family, take the countable TIP cover. On each TIP choose a cofinal timelike chain. At step $j$ take one event on each of the first $j$ chains, advancing past all previous choices on that chain and past Cauchy level $j$. For a finite list use all available chains once the list is exhausted. The finite pasts increase to $P$, their maxima increase pointwise to $u_P$, and their heights tend to $H(P)$. For the time formula, any point of $P$ lies before a selected event eventually, so the reverse inequality follows by taking suprema. All the targets have initial causal shadows in $K$ by further chronological advance inside $P$. Applying §3 gives the claimed regularity and calibrated rays for this $P$.

Now let $P_i$ be any converging sequence as in §2. For each $i$ choose such a finite family within $P_i$ with all targets beyond the comparisons up to levels tending to infinity. Require the finite past to contain the first $i$ compact tests of an exhaustion of the limiting interior, whenever those tests are already inside $P_i$. Use diagonal levels if necessary. The exterior exclusion is automatic. Approximate the height, volume and all the indicated strong norms on the first $i$ compared compact patches within $1/i$. The single-spacetime result allows this choice, using compact acausal slices in $M_i$ on the comparison patches and the same spacetime argument above $\Sigma$. Include the entire initial norm using the common shadow bound. The finite pasts therefore have the same limit and (4) applies with the uniform moving tail. This proves all the continuity assertions. A single arbitrary cut may be added in this argument, so no uncountable simultaneous selection is required. $\square$

This compactness does not assert that $u_P$ is continuous everywhere. The [terminal time distance](clock-distance.md) will measure exactly the amount of proper time available in the escaping tails. In particular the largest member (2) may be used there without a prior decomposition into a distinguished, unique endpoint.
