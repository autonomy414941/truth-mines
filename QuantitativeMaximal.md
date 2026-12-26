# Quantitative obstruction to finite-time breakdown of asymptotically flat maximal vacuum slices

Paper argument. This gives a stronger AF conclusion than either AF alternative in OneSidedContinuation.md, by a different route. The closed CMC case is outside the scope of this note. The parabolic flow below is used only on an individual spatial metric. MaximalGraphRestart.md supplies the restart step without identifying two globally chosen clocks. MemoryOfCompression.md improves the logarithmic coefficient by keeping a history.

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
 (t_*-t)(v(g(t),r)/r+\mathcal E(t))\ \ge\ c\, v(g(t),r)^2 . \tag{1}
$$
Here $c>0$ is universal in the stated normalization. Breakdown means failure to extend the smooth spacetime and its normalized maximal foliation in the sense of Parlongue. Loss of an auxiliary exterior decay condition alone does not qualify. In particular, with $I(t)=\int_{t_0}^t P(s)\,ds$,
$$
 \liminf_{t\uparrow t_*}
 \frac{I(t)}{\log((t_*-t_0)/(t_*-t))}\ \ge\ \frac16. \tag{2}
$$
No lower lapse bound, prescribed volume radius at late times, pointwise curvature hypothesis uniform at the endpoint, or injectivity hypothesis enters (2). The lower bound is not asserted optimal. The finite-integral implication in arXiv:1105.0168 §4 in this AF maximal class is already a consequence of the fixed-noncollapse restart and ordinary energy and metric comparison. The quantitative bound concerns divergent integrals. It includes extremely concentrated spikes and gives an obstruction at **every** sufficiently late time up to an additive constant in $I$. It says nothing by itself about genericity or a horizon at infinite maximal time.

## A scale for noncollapse from spatial smoothing

We first show that for a smooth complete AF three-metric $h$ of bounded curvature, with $E=\int |\mathrm{Rm}(h)|^2<\infty$ and $v=v(h,1)>0$, one has
$$
 v(h,c_1 v^2/(v+E))\ge c_2>0 \tag{3}
$$
with numerical constants. The argument also works for closed three-manifolds.

Run the complete bounded-curvature Ricci flow $h(s)$ starting at $h$ using Shi's short-time theorem. Write $F(s)=\sup|\mathrm{Rm}(h(s))|$. Bootstrap, initially for short times,
$$
 s F(s)\le1,\qquad \int_0^s F(u)\,du\le c_3
$$
with $c_3$ a fixed small numerical constant. For $F(0)>0$ both bounds start strictly on $0\le s\le c/F(0)$ by the initial bounded-curvature estimate $F\le C F(0)$ in Shi’s theorem, choosing $c$ small. The case $F(0)=0$ is stationary. Metric and volume are then comparable to the initial ones with factors at most 2, by integration of $\partial_s h=-2\mathrm{Ric}$. In particular balls of radius $l\le1$ have volume at least $c v l^3$. Also
$$
 \int|\mathrm{Rm}(h(s))|^2\,d\mu_{h(s)}\le C E .
$$
Indeed $(\partial_s-\Delta)|\mathrm{Rm}|^2\le-2|\mathcal D\mathrm{Rm}|^2+C F|\mathrm{Rm}|^2$, and the volume derivative is bounded in modulus by $CF$ times the volume density. On the noncompact end use weights $\exp(-\lambda d_h(o,x))$ with gradient at most $C\lambda$ times the weight in the evolving metric. The integration by parts error costs half the gradient square and $C\lambda^2$ times weighted energy. One can first insert a squared radial cutoff of radius $N$, whose extra error is bounded by $C N^{-2}$ times weighted energy on its annulus. The Lipschitz weights suffice by weak integration by parts. For fixed $\lambda>0$ and a fixed compact bounded-curvature time interval the weighted integrals are finite and the time-integrated annular error tends to zero by initial AF volume growth $|B_h(o,2N)|\le C_h N^3$ and uniform bounded curvature on that interval. Integrate the inequality in time first, discard the remaining nonpositive gradient term, and use dominated convergence at fixed $\lambda$ to remove the radial cutoff. Apply Gronwall to the resulting integral inequality and then let $\lambda\downarrow0$ by monotone convergence.

Shi's first derivative estimate on $[s/2,s]$ gives
$\|\mathcal D\mathrm{Rm}(h(s))\|_\infty\le C s^{-3/2}$ since the curvature there is at most $2/s$. If $F(s)>0$, use a point above $3F(s)/4$. On its ball of radius $l=c F(s)s^{3/2}\le c\sqrt{s}$ the norm is at least $F(s)/2$. For $s\le1$ this gives
$$
 c v F(s)^5 s^{9/2}\le C E,\qquad
 F(s)\le C(E/v)^{1/5}s^{-9/10}. \tag{4}
$$
In particular $sF(s)+\int_0^s F\le C(E/v)^{1/5}s^{1/10}$. Both bootstrap bounds improve strictly through $s_0=c_4(v/(v+E))^2\le1$ for numerical $c_4$ sufficiently small. The estimate is uniform before any proposed stopping time. Continuity of the supremum away from zero follows on compact positive-time intervals from Shi's estimates through order two. A positive earlier maximal time is impossible by bounded curvature and the complete flow restart theorem. Thus $s_0$ is reached, including when $E=0$ by the flat flow.

At $s_0$ we have $|\sec|\le C s_0^{-1}$. Apply the quantitative Cheeger–Gromov–Taylor injectivity estimate (1982, Theorem 4.7(i), coincident centers and all radii equal) with radius $a=c_5\sqrt{s_0}$, $c_5$ a sufficiently small numerical constant. The estimate is at least
$$
 c a\,\frac{|B_{h(s_0)}(x,a)|}{|B_{h(s_0)}(x,a)|+C a^3}
 \ge c' a v ,
$$
using the model volume at curvature $-C s_0^{-1}$. Normal polar comparison with the upper curvature bound now gives Euclidean lower volume ratios on every radius up to $c v\sqrt{s_0}$ uniformly in $x$. The factor-two metric comparison transfers this lower bound, with a numerical reduction of radius, to $h$. This proves (3). There is no claim that Ricci flow preserves the vacuum constraints.

## Restarting the actual vacuum evolution

Apply (3) to $h=r^{-2}g(t)$. In dimension three the squared curvature integral rescales by $r$. The maximal-slice Codazzi integral estimate and Gauss give
$$
 \int_{\Sigma_t}\left(|\mathcal D k|^2+|k|^4+|\mathrm{Rm}(g)|^2\right)
 \le C\mathcal E(t).
$$
See Klainerman–Rodnianski–Szeftel (KRS), arXiv:1204.1767 Remark 2.4, or the integrated identity in OneSidedContinuation.md §1. Thus at physical scale
$$
 l=c_6\,v(g(t),r)^2/(v(g(t),r)/r+\mathcal E(t))
$$
the volume radius is bounded below numerically and $l\mathcal E(t)\le c_6$. Use the **original** data $(l^{-2}g,l^{-1}k)$ with time coordinate $(t'-t)/l$, not the smoothed metric. The normalized lapse stays the same. The $L^2$ norms of spatial Ricci and $\mathcal D k$ are bounded numerically and so is the reciprocal of $v(l^{-2}g,1)$.

Apply the restart lemma of MaximalGraphRestart.md on the actual data, with $b$ the numerical lower ratio just obtained. Since $v\le1$, we have $l\mathcal E(t)\le1$, so $t_*-t\ge c_7 l$ for an absolute $c_7>0$. This gives (1). For emphasis, the restart uses [KRS arXiv:1204.1767](https://arxiv.org/abs/1204.1767) **Theorems 2.5 and 2.10** on spatial charts and small extensions. The original maximal slices are located by a graph estimate in auxiliary cylinders. No equality of lapses under gluing or polynomial dependence of large-data lifespan on a degenerating volume ratio is required. Parlongue Theorem 1.1.4 is used from the original initial slice, after splicing the regular compact-strip bounds.

## From energy and distortion to the explicit logarithm

By [Burtscher–Grant–LeFloch Theorem 2.4](https://arxiv.org/abs/1105.0168), with the AF flux justified by spatial exhaustion,
$\mathcal E(t)\le\mathcal E(t_0)\exp(3I(t))$. Also $-2nk\le P g$ in quadratic form sense by the diagonal block. Hence $g(t)\le e^{I(t)}g(t_0)$, while the volume form is unchanged exactly. A ball of radius $l$ contains the initial ball of radius $e^{-I(t)/2}l$, so
$$
 v(g(t),r)\ge e^{-3I(t)/2} v(g(t_0),r).
$$
Using $v\le1$ on the left in (1) and inserting both estimates yields
$$
 (t_*-t)(r^{-1}+\mathcal E(t_0))\ge c\,v(g(t_0),r)^2 e^{-6I(t)} .
$$
For fixed $r>0$ the initial volume ratio is positive by the AF hypothesis. Taking logarithms gives (2).

**Audit.** The square in (1) comes from one factor of volume ratio in the spatial smoothing length and one in injectivity. The two contributions of 3 to the denominator in (2) are the Bel–Robinson exponent and the squared three-dimensional volume ratio loss. No estimate at moving low volume radius is extracted directly from a qualitative compactness theorem. A small upper logarithmic mean square of $\tau P$ implies the first-power bound by Cauchy-Schwarz, but (2) also treats a small lower mean and places no square integrability requirement across an infinite sequence of narrow spikes. This is an argument based on named theorems, not a machine-checked solution.
