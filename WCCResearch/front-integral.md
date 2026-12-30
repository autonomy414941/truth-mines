# A continuation test on the moving past light fronts

**Paper proof for audit, 30 December 2026.** Here the observable uses only the actual null contacts with a moving receiver, including cuts. No spacetime coordinate norm or given compact bound on the initial trace is required. A second term measures relative boost. The continuation input is the [intrinsic past test](https://github.com/autonomy414941/truth-mines-notes/blob/notes/problems/weak-cosmic-censorship/intrinsic-past.md), a separate paper argument using vacuum evolution and a merged shrinking-end theorem. We specify below the precise part used.

## 1. The observable

Let $(M,g,\Sigma)$ be a smooth four-dimensional maximal globally hyperbolic vacuum development with a smooth spacelike Cauchy surface complete for its intrinsic distance. Write $T$ for the initial future unit normal. Let $Y:[0,S)\to I^+(\Sigma)$ be a $C^1$ future causal curve, with nonzero tangent, and $0<S\le\infty$. It need not be geodesic. Put
$$
    H_s=J^-(Y(s))\cap J^+(\Sigma),\quad
    K_s=H_s\cap\Sigma,\quad
    C_s=H_s\setminus I^-(Y(s)).
$$
Each $H_s$ is compact. On $C_s$ use all future null segments from $p$ to $Y(s)$, with $k$ a nonzero future parallel tangent. At coincidence use all future null directions with the same vector at both ends. Every nontrivial segment is on the actual boundary, by definition of $C_s$.

A unit future timelike vector $V$ at $p$ gives a unique past geodesic segment to $\Sigma$, with that final velocity. Put $e(p,V)=-g(T,V_{\rm initial})$ there, and on $\Sigma$ use the zero-length segment. Fix any $E>1$ and use all $V$ with $e(p,V)\le E$. These include any maximizing normal arrival. Write
$$
 \begin{split}
  d_s(k,V)&=\frac{-g(k_{Y},\dot Y(s))}{-g(k_p,V)},\qquad
  \mathcal E(p,V)=\|\mathrm{Rm}(\cdot,V)V\|_{V^\perp},\\
  f(s)&=\max_{p,k,V} d_s(k,V)(1+\mathcal E(p,V)),\\
  b(s)&=\max_{p,k,V,W}
     \frac{-g(k_{Y},\dot Y(s))}{-g(k_p,V+W)}(1-g(V,W)).
                                                                    \tag{1}
 \end{split}
$$
Here $\mathcal E$ denotes the norm of the usual electric tidal operator on the rest space. Both $V,W$ are selected at the same $p$ with the stated energy cutoff. The constant 1 in the curvature term uses a fixed unit of length. Changing that unit or taking an increasing regular reparametrization of $Y$ preserves finiteness of the integral below. Indeed both terms are homogeneous of degree one in the receiver velocity. Ray normalizations cancel out.

**Theorem 1.** Using the intrinsic continuation input, each of the following is equivalent to the others.
$$
 \begin{array}{ll}
  \text{(i)}& \displaystyle\int_0^S\!\big(f(s)+b(s)\big)\,ds<\infty,\\[2mm]
  \text{(ii)}& \displaystyle\bigcup_{0\le s<S} H_s
                                  \text{ has compact closure in }M,\\
  \text{(iii)}&Y\text{ has a future endpoint in }M .
 \end{array}                                                       \tag{2}
$$
The nontrivial direction uses the front measurements to bound geodesic quantities in the **entire history**. The proof of this transfer, including the compactness of the initial trace, is independent of the vacuum equations.

Here is the exact continuation input. In an open past $P$ with relatively compact initial trace, suppose for some $E_1>1$ that all unit timelike geodesics from $\Sigma$ into $P^+=P\cap I^+(\Sigma)$ of initial energy below $E_1$ have uniformly bounded proper durations and uniformly bounded line integrals of the **absolute** electric curvature. Suppose also that the relative rapidities of any two such arrivals to one event are uniformly bounded. Then $P\cap J^+(\Sigma)$ has compact closure in the given development. These assumptions imply all three terms of (1) of the cited intrinsic past test. The primitive of the electric curvature in a parallel frame is bounded in supremum by the absolute integral. The selected velocity sets have uniformly bounded hyperbolic volumes by the diameter bound. Thus we need just the simpler sufficient case of that paper result.

All the maxima in (1) are finite and locally bounded, and are upper semicontinuous in $s$. Indeed on compact receiver intervals the histories are contained in one compact history. Normalize each photon at the receiver by a smooth unit timelike field. In a smooth temporal parametrization the geodesic equation bounds the logarithmic change of temporal speed in terms of the compact geometry. Thus the endpoints, normalized velocities and affine spans are in a common compact set, including the possibility of zero span. The boundary condition is closed by closed causal order and openness of chronological order. The timelike probes with bounded initial energy likewise have velocities in a common compact range there, and the initial hit map is smooth by geodesic flow and transversality. This gives the asserted compactness and semicontinuity. In particular (1) is measurable.

If (iii) holds, the histories are contained in the compact history of the endpoint. Conversely a future causal curve in a compact set has an endpoint by the speed bound in a smooth temporal parametrization. On a common compact history the same bounds give $f+b\le C\,dt(\dot Y)$ for a smooth temporal coordinate $t$. This proves the easy implications in (2).

## 2. Moving contacts without smoothness of the cut locus

Here are two variations used in the proof. Suppose $p\in C_s$ is distinct from $Y(s)$ and $k$ is as in (1). Move the receiver to $Y(s-\delta)$ for $\delta>0$. Move $p$ along any smooth path with initial variation $Z$ such that
$$
                    g(k_p,Z)>-g(k_Y,\dot Y(s)).                    \tag{3}
$$
The moved emission point is then strictly chronological to the moved receiver for all sufficiently small $\delta>0$. In fact parametrize the photon affinely on $[0,1]$ and choose a variation field by linear interpolation of the endpoint variations in a parallel frame. The first variation of squared tangent norm is the constant
$2(-g(k_Y,\dot Y)-g(k_p,Z))<0$ up to the positive normalization of $k$. Use the exponential of the variation field and adjust the endpoints to the prescribed paths with an $o(\delta)$ correction in $C^1$ along the segment, for instance by interpolation of the exact endpoint displacement vectors in the same parallel frame. This proves strict timelikeness. It does not require a smooth exponential inverse over the segment, an isolated photon or a nonfocal endpoint.

Let $\eta$ be any future unit speed timelike geodesic starting on $\Sigma$, initially with **no** energy restriction, and stop it at a finite parameter $l$ where it is defined. Set
$$
          u(s)=\max\big(\{0\}\cup\{r\in[0,l]:\eta(r)\le Y(s)\}\big).
$$
This function is nondecreasing, continuous and locally Lipschitz. Upper semicontinuity follows by compactness and closed order. For the lower bound, every earlier point of the segment before a positive last hit is strictly chronological. At a contact $0<u(s)<l$, the point $p=\eta(u(s))$ is on $C_s$. For any photon from $p$ as above, (3) with $Z=-a\dot\eta$ gives
$$
  \limsup_{\delta\downarrow0}
     \frac{u(s)-u(s-\delta)}{\delta}\le d_s(k,\dot\eta(u(s)))        \tag{4}
$$
by taking $a$ strictly larger than the right side. If $u(s)=l>0$ and the hit is null the same argument works. If chronological, the left derivative is zero. At a coincidence take the **maximum** of the right side over all null directions there. Then $a\dot\eta-\dot Y$ is future timelike for every larger $a$, by the dual cone test. In a convex normal neighborhood this gives the same strict comparison. At zero the left quotient vanishes by monotonicity.

These upper left derivatives are bounded on every compact receiver interval away from its left endpoint, with a bound uniform up to that endpoint by the compact comparisons in §1 and the fixed segment. This implies the asserted Lipschitz bound on the interval. Indeed subtract a linear function of slope strictly exceeding the bound. The maximum on any subinterval must occur at the left endpoint, since at any other maximum all sufficiently short left difference quotients are nonnegative. Then let the extra slope tend to zero. In particular (4) may be integrated at differentiability points. The bound at a coincidence causes no problem because (1) includes the zero-span directions.

Now fix $s_0<S$. For $s\ge s_0$ set
$$
         R(s)=\max_{z\in K_s}\operatorname{dist}_\Sigma(z,K_{s_0}).
$$
This is a continuous nondecreasing function. Upper semicontinuity follows by compactness on finite slabs, and for lower semicontinuity approximate any null initial contact by chronological points on $\Sigma$ via a short displacement toward the spatial direction of a photon. Such a displacement satisfies the analogue of (3) with fixed receiver and positive right margin. At a maximum which is a chronological point the left difference quotient of $R$ is zero. Otherwise let $k$ be a photon from this maximizing $z$ and $\omega$ its spatial unit direction at $z$ relative to $T$. Displace $z$ intrinsically on $\Sigma$ with velocity $Z=a\omega$. Then $g(k,Z)=a(-g(k,T))$, so (3) applies for $a>d_s(k,T)$. Distance to $K_{s_0}$ is 1-Lipschitz. Taking the upper left derivative and using the same argument as for (4) gives
$$
      \max_{z\in K_s}\operatorname{dist}_\Sigma(z,K_{s_0})
         \le\int_{s_0}^s \max_{z\in K_v\cap C_v,\ k}d_v(k,T)\,dv
         \le\int_{s_0}^s f(v)\,dv .                                 \tag{5}
$$
Take a zero maximum if there are no such null contacts. The restricted maximum is again upper semicontinuous by the same compactness. Thus under (i) all initial shadows lie in a common compact set $K$ by completeness of $\Sigma$ and Hopf–Rinow. This is the only role of initial completeness. A given compact bound on the shadows suffices instead.

## 3. Durations and tides on the whole past

Assume (i) from now on. On any unit timelike geodesic $\eta$ from $\Sigma$ of initial energy at most $E$, ending anywhere in $H_t$ for some $t<S$, use $l$ equal to its duration up to that endpoint. Define along it
$$
             J(r)=\int_0^r(1+\mathcal E(\eta(v),\dot\eta(v)))\,dv .
$$
Apply (4) and the chain rule to $J(u(s))$ on $0\le s\le t$. Its derivative is at most $f(s)$ almost everywhere. At a parameter with $u(s)=0$ or $l$ this follows from the vanishing derivative there almost everywhere. At a moving contact use $V=\dot\eta(u(s))$, which is selected. Hence
$$
           J(l)\le J(u(0))+\int_0^t f(s)\,ds\le C_* .              \tag{6}
$$
The first term is zero or controlled on $H_0$ by the bounded initial energy and compactness. The constant is uniform over all such segments, including **nonmaximizers**. In particular $\tau=d(\Sigma,\cdot)$ is bounded throughout the union of the histories.

At every selected unit velocity in this union the horizontal derivative of the initial energy satisfies
$$
       |d_{\rm hor}e(p,V)[Z]|\le C_* |Z|_V,\qquad
           |Z|_V^2=g(Z,Z)+2g(V,Z)^2 .                              \tag{7}
$$
Horizontal means that $V$ is parallel under displacement of $p$. To see this, solve the variational Jacobi system backwards along the geodesic with final data $(Z,0)$ in a parallel rest frame. In the timelike component it is free and the spatial coefficient is the electric tidal operator. Equation (6) and Grönwall bound the initial variation and its derivative by $C_*|Z|_V$ at fixed elapsed time. Correcting the hit time onto $\Sigma$ changes the position by a multiple of the velocity bounded in this frame by $C_E$ times the variation, since $1\le e\le E$. It makes no covariant change in the velocity. The marked normal and its derivative on $K$ are bounded, with controlled boost from that frame by the same energy cutoff. This proves (7). No inverse of a position Jacobi tensor is used, so caustics of the timelike flow do not invalidate this step.

## 4. Transport of a pair to an older history

The geodesic used to carry two velocities back need not itself be selected. This permits a more symmetric factor in (1) than using the worse of two Doppler ratios.

Fix $1<E_1<E$ and choose $s_0$ so late that
$$
                 C_*\int_{s_0}^S b(s)\,ds<(E-E_1)/2                \tag{8}
$$
with a sufficiently large absolute multiple of the constant in (7). Take any $t\ge s_0$, $q\in H_t$ and $V,W$ at $q$ with $e(q,V),e(q,W)\le E_1$. Write $D=-g(V,W)\ge1$. Follow the unit bisector
$$
                 B=\frac{V+W}{\sqrt{2+2D}}
$$
geodesically back to the initial surface. Write $\eta$ for this geodesic going forward from the slice, stopped at $q$, and transport $V,W$ parallel along it. Thus $D$ is constant, $\dot\eta=B$ throughout, and
$$
   |B|_V=|B|_W=\sqrt D,\qquad
   \sqrt D\,d_s(k,B)\le
          2\,\frac{-g(k_Y,\dot Y(s))}{-g(k_p,V+W)}(1+D) .           \tag{9}
$$
Use $u(s)$ from §2 for this stopped geodesic, going back from $s=t$ to $s=s_0$. Along $p=\eta(u(s))$ both initial energy functions are locally absolutely continuous, by smoothness of the hit map and the contact lemma. As long as both remain at most $E$, their absolute derivatives are bounded by $2C_* b(s)$ almost everywhere. Indeed (7) costs $\sqrt D\,u'(s)$ and (4) and (9) give the bound. At either endpoint of the parameter range of the stopped geodesic the derivative of $u$ is zero almost everywhere on that level. The choice (8), including the factor two, rules out a first exit from the cutoff, by integrating back to any proposed exit.

At $s=s_0$ the point is either in $H_{s_0}$ or on the initial surface if no contact occurred. In the first case the two velocities with bounded initial energies have bounded relative rapidity by compactness of the old history. In the second case both have energy at most $E$ relative to the same initial normal. Since $D$ is unchanged under transport, this gives a uniform bound for the original pair, valid throughout the union. Early events are already covered by $H_{s_0}$.

Apply the intrinsic input of §1 to $P=I^-(Y([0,S)))$. Its initial trace has compact closure by (5), and (6) and the pair bound give the other hypotheses with cutoff $E_1$. Every point of $H_s$ strictly above $\Sigma$ is in the closure of $P^+$, including the receiver and the null hits, by timelike approximation. The remaining points are on the fixed compact $K$. This proves (ii) and completes (2). $\square$

## 5. Scope

The nontrivial use of the field equations in this proof is the cited compactness implication. The transfer from the moving contacts through (5), (6) and (9) applies to any smooth globally hyperbolic spacetime with the indicated marking and completeness. Failure of (i) at a missing end does not give a lower bound on one preferred shear component. Rapidity and Doppler factors alone can matter.

One can use a weaker condition than the time integral of a maximum. It suffices to bound (5), the integrals of the terms in (6) separately along each selected geodesic, and to have the tails in (8) small uniformly along the transported pairs up to first exit. These are three distinct requirements. Exchanging the maximum with a time integral in only one requirement need not control the others.

The [affine consequence](affine-variation.md) applies this criterion to the eventwise minimized variation and to the loss of existence of actual generators. [The model checks](front-integral-checks.md) include a flat quotient with infinite boost and a regular null cut with several photons.
