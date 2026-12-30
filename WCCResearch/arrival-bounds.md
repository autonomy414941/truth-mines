# Bounds from transported initial normals

**Research proof for audit, 30 December 2026.** These estimates use the same arrivals as [event variation](event-variation.md) and do not require choosing any coordinates. There is a two-sided bound on the shadow of every event by intrinsic initial balls. It gives another escape criterion under perturbations, now by a **continuous** scalar. We use the intrinsic past continuation input specified in [front integral, §1](front-integral.md) only for the assertion of properness.

## 1. Two observables

Let the marking be a smooth complete connected noncompact spacelike Cauchy hypersurface $\Sigma$ with future normal $T$. For $p\in J^+(\Sigma)$ let $\mathscr A(p)$ consist of all transports of $T$ along future causal paths from the slice to $p$, including the zero path at the slice. Use locally Lipschitz causal paths. Let $H_y=J^-(y)\cap J^+(\Sigma)$, $K_y=H_y\cap\Sigma$ and $\tau=d(\Sigma,\cdot)$. Define
$$
 \begin{split}
 B(y)&=\max_{U,V\in\mathscr A(y)}
                        \exp\big(\operatorname{arcosh}(-g(U,V))\big),\\
 R(y)&=\max_{p\in H_y,\ U\in\mathscr A(p)}|\mathrm{Rm}(p)|_U .
                                                                    \tag{1}
 \end{split}
$$
The norms use the observer metric $g+2U^\flat\otimes U^\flat$. In $R$ curvature is measured in fixed units. In particular one can insert a fixed squared length factor to make $R$ dimensionless. $B$ is the maximal change of photon energy between any two arrivals, optimizing the photon direction at the common point. The same factor bounds the ratio for any nonzero causal vector. This follows in a rest frame by decomposing the second observer into time component $\cosh d$ and spatial length $\sinh d$, where $d$ is relative rapidity.

**Lemma 1.** The observables are finite, continuous in compact smooth comparisons including varying marked metrics, and nondecreasing along future causal curves. The same claims hold below when the data vary in the critical topology of the vacuum draft.

Monotonicity of $B$ follows by transporting any pair on a common continuation, preserving its rapidity. For $R$ it follows by past inclusion. We give details of the continuity, in particular of the path quantifier. All pertinent histories over converging events are confined to a compact backward comparison with margins as in [moving histories, §1](moving-histories.md). Parametrize causal paths by a fixed smooth temporal coordinate vanishing on $\Sigma$, with a constant extension at the last point if needed. The coordinate speeds in a finite atlas on this compact domain are bounded. Parallel transport and its derivatives in path time are then bounded for the transported unit normals, by the linear equation. Pass to a uniformly converging subsequence of paths and vector fields. The path derivatives converge weakly against $L^1$ tests by the speed bound and distributional convergence. The limit is causal, by the local wider convex cone inequalities. The integral form of parallel transport passes to the limit by uniform convergence of all its coefficients other than path velocity. This gives compactness of the arrival sets, existence of the maxima and upper semicontinuity, including when the evaluation point $p$ in $R$ moves.

Conversely any finite number of paths ending at the same event can be followed backwards in the compared metrics from the same compared event. Use the spatial velocity ratios in a smooth orthonormal frame along a finite chain of neighborhoods, solving in temporal parametrization with those same measurable controls of norm at most one. The timelike time covector gives a uniformly positive denominator. The vector field is uniformly Lipschitz in position on these compact neighborhoods, with uniform convergence of the coefficients. Dependence of the paths and of the transport equations gives convergence right up to $\Sigma$. A small change in upper endpoint time can use a bounded extension of the controls on the extra interval, or restriction if shorter. At a zero span the assertion is immediate. This gives the lower bound for $B$. For $R$ include a fixed causal connector from $p$ to $y$ in the path when $p\ne y$, hence realize the measurement at corresponding intermediate points. If $p\in\Sigma$ evaluate it at the new initial hit. Thus both maxima vary continuously. This argument uses temporal gauges only on compact comparisons, and is independent of their choice.

## 2. Proper lengths and shadow radii

For a future causal path $\beta$ from $\Sigma$ to $y$ let $U$ be the parallel transport of its initial normal and write $\ell=\int -g(U,\dot\beta)$. Then
$$
            B(y)^{-1}\ell\le\tau(y)\le B(y)\ell .                 \tag{2}
$$
Indeed at almost every parameter the derivative of $\tau$ along this path equals $-g(W,\dot\beta)$ with $W$ the unit final velocity of any timelike maximizer from the slice, by [moving histories, (7)](moving-histories.md). The maximizer is initially normal. Use Lemma 1 and the energy comparison. At the slice use the smooth collar or a limit. This proves (2). On an affinely parametrized geodesic of unit initial energy, $\ell$ is exactly the affine duration.

**Proposition 2.** Let $\Gamma$ be any unit timelike normal segment from $\Sigma$ maximizing to $y$ with initial point $z$, and $H=\tau(y)>0$. In intrinsic initial distance we have
$$
    B_\Sigma\big(z,H/B(y)\big)\subset I^-(y)\cap\Sigma
                 \subset K_y\subset \overline B_\Sigma\big(z,H B(y)\big).
                                                                    \tag{3}
$$
Neither the estimate nor its normalization requires a volume bound or the field equations. In Minkowski space with a planar initial slice the factors are one.

The upper inclusion follows from [front integral, (5)](front-integral.md) with $Y=\Gamma$. Indeed at any photon contact from the initial surface the normal transported up the photon and the normal arriving along $\Gamma$ differ by at most the factor $B(y)$ in photon energy. Let the starting receiver time in that estimate decrease to zero, using compactness and acausality of $\Sigma$ to see the shadows shrink to $\{z\}$.

For the lower inclusion parametrize $\Gamma$ by proper time $s\in[0,H]$. On $O=\Sigma\cap I^-(y)$ define
$$
            a(w)=\min\{s:w\le\Gamma(s)\}.
$$
The value is less than $H$ by openness and is continuous. Closed causal order gives the lower bound and any larger time gives a strict comparison by the timelike receiver. For $w\ne z$ the contact at $a(w)$ is null. Take any unit speed smooth path $w(r)$ in $O$. Vary the emission point forward along this path, and the receiver to $\Gamma(a(w)+c\delta)$ at displacement $\delta>0$. The same endpoint variation as in [front integral, (3)](front-integral.md) gives strict timelikeness when
$$
       c\,g(k_{\rm rec},\dot\Gamma)<g(k_{\rm em},\dot w).
$$
Every $c>B(y)$ works, since the right side is at least $-(-g(k_{\rm em},T))$ and the energy ratio is bounded. At coincidence $w=z$ use the local timelike test $c>1$. Consequently the upper right derivative of $a(w(r))$ is at most $B(y)$. Integrate this bound by the one-sided maximum argument, or apply the left derivative argument to the reversed path and the negative function. On a path starting at $z$ we obtain $a(w(r))\le B(y)r$ until its first exit. Such an exit before $H/B(y)$ is impossible, since closed order gives contact at some time less than $H$ even at that exit. This proves (3).

In particular, for a fixed marked compact $K$ and all events with $K_y\subset K$, we have
$$
                        \tau(y)\le C_K B(y).                        \tag{4}
$$
Choose one marked point outside $K$ and use the left inclusion of (3). The distance from $K$ to that point is bounded above by a single constant, also for all nearby metrics, by a compact set of connecting paths. The noncompactness of the connected initial surface is important. Infinite normal lifetime and $B=1$ are compatible with a fixed compact shadow on the flat static torus.

## 3. A continuous exhaustion

**Proposition 3.** In the smooth maximal vacuum developments, using the intrinsic past test, $Q=B(1+R)$ has relatively compact sublevels on $D^+(K)$ for every compact $K$. For arbitrary converging data and events with shadows in $K$, escape from every compact comparison is equivalent to $Q\to\infty$. This is a statement at every background datum.

Only the forward implication needs proof, by Lemma 1. Suppose $B,R$ are bounded along an escaping subsequence. From past segments to the initial slice obtain a limiting future endless curve in the background by compact comparisons as in [moving histories, §3](moving-histories.md). Its chronological past $P$ has compact initial trace in $K$. Every fixed point of $P$ above the slice eventually lies inside the approximating histories by a finite timelike comparison. Thus $B,R$ are uniformly bounded on this past by Lemma 1. Equation (4) bounds the height, so all the selected timelike probes of [front integral, §1](front-integral.md) have uniformly bounded durations. For any fixed initial energy cutoff $E>1$ their relative rapidities are bounded by $\log B+2\operatorname{arcosh} E$, by comparison with the initial normals transported on their paths. Their electric tidal operators are bounded by $C_E R$, hence have bounded absolute integrals. The intrinsic input gives compact future closure of $P$, impossible since it contains, in its closure, the positive part of the endless curve. This proves the claim.

There is also a version without any shadow restriction along normalized affine families of bounded parameter with initial feet in a compact set. If $Q$ is bounded at the targets, (2) and (3) put the initial shadows within bounded intrinsic distance of the initial feet. In the draft topology the marked metrics are uniformly comparable to Euclidean for a converging sequence. Apply the preceding result. Unlike the variation infimum, $Q$ is continuous at regular points. And
$$
              Q(y)\le C_d \exp(C\mathcal V_\Sigma(y))               \tag{5}
$$
by [event variation, Theorem 1](event-variation.md), with universal $C$ and $C_d$ locally bounded on the critical marked data space. The comparison is one way. A uniform upper bound on all arrival rapidities gives information even in spacetimes where a coordinate supremum has not been estimated.
