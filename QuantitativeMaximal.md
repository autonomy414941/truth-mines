# Quantitative obstruction to finite-time breakdown of asymptotically flat maximal vacuum slices

Paper argument. This gives a stronger AF conclusion than either AF alternative in OneSidedContinuation.md, by a different route. The closed CMC case is outside the scope of this note. The parabolic flow below is used only on an individual spatial metric.

## Result

Let $t$ be asymptotically normalized maximal time in a smooth four-dimensional vacuum evolution on $\mathbb R^3$ with lapse tending to 1, on $[t_0,t_*)$. Use the smooth AF class in the first bullet of OneSidedContinuation.md (initial assumptions of Parlongue arXiv:1004.4309 Theorems 1.1.1–5, including (G1), and the stated classical decay on each compact time strip). Use normal transport for spatial identification. Put
$$
 v(g,r)=\min\left(1,\inf_{x,\,0<l\le r}
 \frac{|B_g(x,l)|}{(4\pi/3)l^3}\right),\qquad
 \mathcal E(t)=\int_{\Sigma_t} Q[W](T,T,T,T)\,d\mu_g ,
$$
where $W$ is spacetime curvature, $T$ is the normal and $Q$ the Bel–Robinson tensor. Set $P(t)$ equal to the slice supremum of the largest eigenvalue of
$$
 \begin{pmatrix} -2nk & -S\\ S & -2nk\end{pmatrix}
$$
in a spatial orthonormal frame, $S$ the skew matrix for cross product with $\mathcal Dn$, and $k=-(2n)^{-1}\partial_t g$. This is exactly the critical root of Burtscher–Grant–LeFloch on maximal slices. It is nonnegative by trace zero.

**Theorem.** If $t_*<\infty$ is an actual breakdown time of the smooth maximal evolution, then for every $t<t_*$ and any length $r>0$,
$$
 (t_*-t)(r^{-1}+\mathcal E(t))\ \ge\ c\, v(g(t),r)^2 . \tag{1}
$$
Here $c>0$ is universal in the stated normalization. In particular, with $I(t)=\int_{t_0}^t P(s)\,ds$,
$$
 \liminf_{t\uparrow t_*}
 \frac{I(t)}{\log((t_*-t_0)/(t_*-t))}\ \ge\ \frac16. \tag{2}
$$
No lower lapse bound, prescribed volume radius at late times, pointwise curvature hypothesis uniform at the endpoint, or injectivity hypothesis enters (2). The lower bound is not asserted optimal. This answers the finite-integral question in arXiv:1105.0168 §4 in this AF maximal class. It includes extremely concentrated spikes and gives an obstruction at **every** sufficiently late time up to an additive constant in $I$. It says nothing by itself about genericity or a horizon at infinite maximal time.

## A scale for noncollapse from spatial smoothing

We first show that for a smooth complete AF three-metric $h$ of bounded curvature, with $E=\int |\mathrm{Rm}(h)|^2<\infty$ and $v=v(h,1)>0$, one has
$$
 v(h,c_1 v^2/(1+E))\ge c_2>0 \tag{3}
$$
with numerical constants. The argument also works for closed three-manifolds.

Run the complete bounded-curvature Ricci flow $h(s)$ starting at $h$ using Shi's short-time theorem. Write $F(s)=\sup|\mathrm{Rm}(h(s))|$. Bootstrap, initially for short times,
$$
 s F(s)\le1,\qquad \int_0^s F(u)\,du\le c_3
$$
with $c_3$ a fixed small numerical constant. Metric and volume are then comparable to the initial ones with factors at most 2, by integration of $\partial_s h=-2\mathrm{Ric}$. In particular balls of radius $l\le1$ have volume at least $c v l^3$. Also
$$
 \int|\mathrm{Rm}(h(s))|^2\,d\mu_{h(s)}\le C E .
$$
Indeed $(\partial_s-\Delta)|\mathrm{Rm}|^2\le-2|\mathcal D\mathrm{Rm}|^2+C F|\mathrm{Rm}|^2$, and the volume derivative is bounded in modulus by $CF$ times the volume density. On the noncompact end use weights $\exp(-\lambda d_h(o,x))$ with gradient at most $C\lambda$ times the weight in the evolving metric. The integration by parts error costs half the gradient square and $C\lambda^2$ times weighted energy. One can first insert a squared radial cutoff of radius $N$, whose extra error is bounded by $C N^{-2}$ times weighted energy on its annulus. The Lipschitz weights suffice by weak integration by parts. For fixed $\lambda>0$ and a fixed compact bounded-curvature time interval the weighted integrals are finite and the annular error tends to zero by initial AF volume growth. Apply Gronwall and then let $\lambda\downarrow0$ by monotone convergence.

Shi's first derivative estimate on $[s/2,s]$ gives
$\|\mathcal D\mathrm{Rm}(h(s))\|_\infty\le C s^{-3/2}$ since the curvature there is at most $2/s$. If $F(s)>0$, use a point above $3F(s)/4$. On its ball of radius $l=c F(s)s^{3/2}\le c\sqrt{s}$ the norm is at least $F(s)/2$. For $s\le1$ this gives
$$
 c v F(s)^5 s^{9/2}\le C E,\qquad
 F(s)\le C(E/v)^{1/5}s^{-9/10}. \tag{4}
$$
Both bootstrap bounds improve strictly through $s_0=c_4(v/(1+E))^2$ for numerical $c_4$ sufficiently small. The estimate is uniform before any proposed stopping time. Continuity of the supremum away from zero follows on compact positive-time intervals from Shi's estimates through order two. A positive earlier maximal time is impossible by bounded curvature and the complete flow restart theorem. Thus $s_0$ is reached, including when $E=0$ by the flat flow.

At $s_0$ we have $|\sec|\le s_0^{-1}$. Apply the quantitative Cheeger–Gromov–Taylor injectivity estimate (1982, Theorem 4.7) with radius $a=c_5\sqrt{s_0}$, $c_5$ a sufficiently small numerical constant. The estimate is at least
$$
 c a\,\frac{|B_{h(s_0)}(x,a)|}{|B_{h(s_0)}(x,a)|+C a^3}
 \ge c' a v ,
$$
using the model volume at curvature $-s_0^{-1}$. Normal polar comparison with the upper curvature bound now gives Euclidean lower volume ratios on every radius up to $c v\sqrt{s_0}$ uniformly in $x$. The factor-two metric comparison transfers this lower bound, with a numerical reduction of radius, to $h$. This proves (3). There is no claim that Ricci flow preserves the vacuum constraints.

## Restarting the actual vacuum evolution

Apply (3) to $h=r^{-2}g(t)$. In dimension three the squared curvature integral rescales by $r$. The maximal-slice Codazzi integral estimate and Gauss give
$$
 \int_{\Sigma_t}\left(|\mathcal D k|^2+|k|^4+|\mathrm{Rm}(g)|^2\right)
 \le C\mathcal E(t).
$$
See Klainerman–Rodnianski–Szeftel (KRS), arXiv:1204.1767 Remark 2.4, or the integrated identity in OneSidedContinuation.md §1. Thus at physical scale
$$
 l=c_6\,v(g(t),r)^2/(r^{-1}+\mathcal E(t))
$$
the volume radius is bounded below numerically and $l\mathcal E(t)\le c_6$. Use the **original** data $(l^{-2}g,l^{-1}k)$ with time coordinate $(t'-t)/l$, not the smoothed metric. The normalized lapse stays the same. The $L^2$ norms of spatial Ricci and $\mathcal D k$ are bounded numerically and so is the reciprocal of $v(l^{-2}g,1)$.

Apply [KRS Theorem 2.2 and Remarks 2.3–4](https://arxiv.org/abs/1204.1767). Its existence time in these units is bounded below by an absolute $c_7>0$. Only the theorem at **fixed** noncollapse and bounded curvature energy is used. No polynomial dependence of its unspecified time function is assumed. For clarity one may use just its a priori estimates on the common interval. If $t_*-t<c_7 l$, the $m=1$ higher regularity estimate (2.8) together with the zeroth order estimate gives a uniform $L^2$ bound for $W,\nabla W$ to $t_*$ in physical units. This bound can depend on the fixed restart slice. The right hand side there is finite by smoothness and decay. We explain why this suffices even if one wishes to avoid using any uniqueness assertion about the time function at restart.

On the alleged remaining interval $v(g(t'),l)$ stays bounded below by a positive constant from the KRS conclusion. The $L^2$ Ricci bound stays finite by Gauss and the same maximal estimate. Hence the complete spatial harmonic coordinate theorem (KRS Theorem 2.5, applied after fixed rescaling) gives charts of fixed positive size with uniform metric comparison. Scalar inhomogeneous $H^1\to L^6$ and $W^{1,6}\to L^\infty$ estimates follow by local Euclidean estimates on smaller balls and a bounded-overlap cover. For the overlap take a maximal separated net at a small fraction of the chart radius and pack disjoint small balls in a larger chart using metric comparison. These constants need only be finite for this fixed time $t$.

Here are details for recovering inverse lapse and deformation bounds without a hidden uniform AF assumption. The maximal estimate bounds $\|k\|_4$ and $\|\mathcal D k\|_2$. Put $K=1+\|k\|_2$. Since $0<n\le1$, testing $\Delta n=n|k|^2$ with $1-n$ gives $\|\mathcal Dn\|_2\le K$. Scalar Bochner and interpolation as in §1 of the companion give $\|\mathcal D^2 n\|_2\le C K$, using only the inhomogeneous Sobolev constant. In differentiating $\int|k|^2$ use $\partial_t d\mu=0$ and
$$
 \partial_t |k|^2=-2k:\mathcal D^2 n+2n\mathrm{Ric}:k
$$
where cubic terms cancel. Thus $K'\le C K$, so $K$ is bounded. Section 2 of the companion gives $\|\mathcal D\log n\|_2+\|\mathcal D\log n\|_6\le C$ using only inhomogeneous estimates for this derivative. The spatial derivative estimates of (3) and §4 there now bound $k,\mathcal D n$ in $L^\infty$ from the finite $L^2$ bounds for $W,\nabla W$. In particular $\int L$ is finite on the remaining interval, where $L=\sup n|\nabla T|_G$. Metric comparison to the restart slice now supplies the **homogeneous** Sobolev inequality uniformly. Applying it to $\log n\to0$ at infinity, then $W^{1,6}\to L^\infty$, bounds $n^{-1}$. This order avoids deriving a global homogeneous inequality from local charts alone. Parlongue Theorem 1.1.4 applies, contradicting breakdown. This proves (1).

## From energy and distortion to the explicit logarithm

By [Burtscher–Grant–LeFloch Theorem 2.4](https://arxiv.org/abs/1105.0168), with the AF flux justified by spatial exhaustion,
$\mathcal E(t)\le\mathcal E(t_0)\exp(3I(t))$. Also $-2nk\le P g$ in quadratic form sense by the diagonal block. Hence $g(t)\le e^{I(t)}g(t_0)$, while the volume form is unchanged exactly. A ball of radius $l$ contains the initial ball of radius $e^{-I(t)/2}l$, so
$$
 v(g(t),r)\ge e^{-3I(t)/2} v(g(t_0),r).
$$
Inserting both into (1) yields
$$
 (t_*-t)(r^{-1}+\mathcal E(t_0))\ge c\,v(g(t_0),r)^2 e^{-6I(t)} .
$$
For fixed $r>0$ the initial volume ratio is positive by the AF hypothesis. Taking logarithms gives (2).

**Audit.** The square in (1) comes from one factor of volume ratio in the spatial smoothing length and one in injectivity. The two contributions of 3 to the denominator in (2) are the Bel–Robinson exponent and the squared three-dimensional volume ratio loss. No estimate at moving low volume radius is extracted directly from a qualitative compactness theorem. A small upper logarithmic mean square of $\tau P$ implies the first-power bound by Cauchy-Schwarz, but (2) also treats a small lower mean and places no square integrability requirement across an infinite sequence of narrow spikes. This is an argument based on named theorems, not a machine-checked solution.
