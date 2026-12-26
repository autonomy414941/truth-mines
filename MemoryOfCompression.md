# A breakdown lower bound with coefficient 1/3 and a separate history of compression

Paper theorem. This strengthens the logarithmic coefficient in QuantitativeMaximal.md and separates the cost of true spatial compression from growth of curvature. The key point is that a lower volume ratio can be propagated together with short-loop contraction, **without multiplying a fixed loss at each time step**. We use the same named classical results at fixed noncollapse as in that note.

## Statement

Use the smooth AF maximal vacuum class of QuantitativeMaximal.md and OneSidedContinuation.md, with normal transport and time normalized by the lapse at infinity. In particular the initial hypotheses of [Parlongue, arXiv:1004.4309, Theorems 1.1.1–5](https://arxiv.org/abs/1004.4309) hold and classical decay on proper compact strips is assumed. These are additional regularity and asymptotic hypotheses compared with general smooth complete AF data. Write
$$
 \mathcal E(t)=\int_{\Sigma_t} Q[W](T,T,T,T)\,d\mu_g,\quad
 C(t)=\sup_{\Sigma_t}\lambda_{\max}(n k),\quad
 J(s,t)=\int_s^t C(u)\,du,\quad
 I(t)=\int_{t_0}^t P(u)\,du .
$$
The conventions are $k=-(2n)^{-1}\partial_tg$, $\operatorname{tr}k=0$, $Q$ the Bel–Robinson tensor, $P$ the supremum of the largest eigenvalue of
$$
 \begin{pmatrix}-2nk&-S\\ S&-2nk\end{pmatrix},\qquad
 S v=\mathcal D n\times v
$$
in orthonormal spatial frames. This last eigenvalue is the critical root of [Burtscher–Grant–LeFloch, arXiv:1105.0168, Theorem 2.4 and Proposition 2.5](https://arxiv.org/abs/1105.0168). Both suprema are nonnegative.

For a three-metric let $G(g,r)$ mean the following two elementary properties.

1. Every open ball of radius $0<l\le r$ has volume at least half the Euclidean ball volume of radius $l$.
2. Every rectifiable closed curve based at any $x$ of length $0<L<2r$ is null-homotopic in the open ball $B_g(x,L)$.

Choose any $r_0>0$ with $G(g(t_0),r_0)$. Such a radius exists by smoothness on the compact part and ordinary uniform local geometry at infinity.

**Theorem.** At an actual finite breakdown time $t_*$ of the smooth maximal evolution, for **every** $t<t_*$ in the interval,
$$
 (t_*-t)\left[
  \frac{e^{J(t_0,t)}}{r_0}+
  \sup_{t_0\le u\le t} e^{J(u,t)}\mathcal E(u)
 \right]\ge c>0 . \tag{1}
$$
The constant is numerical. In particular
$$
 (t_*-t)(r_0^{-1}+\mathcal E(t_0))\ge c e^{-3I(t)},\qquad
 \liminf_{t\uparrow t_*}\frac{I(t)}{\log((t_*-t_0)/(t_*-t))}\ge\frac13. \tag{2}
$$
If $\int_{t_0}^{t_*}C<\infty$, the running maximum of curvature energy (plus $r_0^{-1}$) must blow up at least as fast as the inverse time remaining. If the curvature energy stays bounded, $J(t_0,t)$ itself must grow at least as fast as the logarithm with coefficient **one** up to a bounded additive error. There is no prescribed late volume radius, inverse lapse or pointwise curvature bound. These are necessary conditions and no claim of sharpness is made.

## The geometric improvement at an unchanged scale

We prove the following lemma for smooth complete AF three-metrics $h$. Fix $0<v<1/2$ and $D>1$. Suppose all balls of radii up to $r$ have at least $v$ times Euclidean volume, and every based loop of length $0<L<2r$ contracts in $B_h(x,D L)$. For a sufficiently small $\sigma(v,D)>0$,
$$
 r\int|\mathrm{Rm}(h)|^2\,d\mu_h<\sigma
 \quad\Longrightarrow\quad G(h,r). \tag{3}
$$
The conclusion uses the **same** radius $r$, not a fixed fraction of it. A vanishing curvature integral alone could leave a flat quotient with short noncontractible loops. The qualitative loop hypothesis at the larger filling factor rules out precisely that defect.

Rescale to $r=1$ and argue by contradiction along a sequence $h_i$ with curvature integrals tending to zero. We record why the needed flat limits exist. The short spatial Ricci flow estimate of QuantitativeMaximal.md (proof of (3)–(4)) applies at fixed $v$. Namely, write $E_i=\int|\mathrm{Rm}(h_i)|^2$ and $F_i(z)=\sup|\mathrm{Rm}(h_i(z))|$ at flow time $z$. Bootstrap $zF_i\le1$ and $\int_0^z F_i$ below a small constant. Metric and volume comparison preserve lower volume bounds with fixed factors. The curvature-square evolution and spatial exhaustion give $\int|\mathrm{Rm}(h_i(z))|^2\le C E_i$. Shi's derivative estimate is $|\mathcal D\mathrm{Rm}|\le C z^{-3/2}$. A ball of radius $c F_i(z)z^{3/2}$ at a point above $3F_i(z)/4$ gives
$$
 v F_i(z)^5 z^{9/2}\le C E_i.
$$
Thus both bootstrap bounds improve uniformly up to, say, time 1 for large $i$. Complete bounded-curvature continuation gives the flow to that time. In particular the smooth metrics $\bar h_i=h_i(1)$ obey
$$
 (1-o(1))h_i\le\bar h_i\le(1+o(1))h_i,\qquad
 \sup|\mathrm{Rm}(\bar h_i)|=o(1).
$$
Shi supplies bounds of all positive derivative orders, and Cheeger–Gromov–Taylor gives a uniform positive injectivity radius from the fixed lower volumes. Consequently for any choice of basepoints the pointed smooth compactness theorem gives a subsequence with complete flat limit. The smooth comparison embeddings on larger and larger balls have images covering any fixed metric ball at the base for large $i$, by distance to the boundary of the comparison domain. On such domains the original metrics converge in uniform quadratic-form comparison to the limit as well. The argument works also with an extra blowup by $l_i^{-2}$ for any $0<l_i\le1$, by the same bounded geometry at this scale. Equivalently one can start (3) with the smaller scale if a failure occurs there.

If the volume conclusion fails on balls of radii $l_i\le1$, rescale the original metrics to those radii and take their centers as basepoints. All hypotheses persist with scale 1 and curvature energy $l_i E_i\to0$. In the complete flat limit the base injectivity radius is at least 1. Otherwise a nonidentity deck transformation of the Euclidean universal cover displaces a lift of the base by less than 2, giving a noncontractible based loop of length less than 2. Transfer the loop to the original metrics. Its length remains below 2, so it has a filling in the ball of radius $2D$ there. The entire filling pulls back to the limit by the comparison embedding, an impossibility. Thus the limit open unit ball is Euclidean. The volumes of its concentric closed subballs of radius just less than one give the required contradiction by metric comparison.

If the contraction conclusion fails on loops of lengths $0<L_i<2$, rescale instead by $l_i=L_i/2$ in length units so their lengths are exactly 2. The hypothesis still gives fillings inside $B(x_i,2D)$, since the original lengths were strictly below 2. Pull the loops and fillings back to a pointed flat limit on a sufficiently large fixed ball. Constant speed parametrization and uniform metric comparison give a uniformly convergent subsequence of loops. Its limit is based and has length at most 2. This limit loop is null-homotopic in the flat manifold since the approximants are, and uniformly close curves there are homotopic by short segments on the common compact set. No compactness of the fillings is needed. Lift the limit loop to a **closed** loop in Euclidean space. It lies in the closed unit ball about the lifted basepoint by its length. Straight contraction and projection fill it in the closed unit ball in the flat manifold. The short-segment homotopies then fill the approximants within radius $3/2$, which transfers back within the open radius 2 in the rescaled original metrics. This contradicts failure. The distinction between loops of length strictly below the threshold and limits precisely at it avoids losing any scale in (3).

## Transport through arbitrarily many intervals

Fix $v=e^{-6}/2$ and $D=e^3+1$ in (3). Let $s\le t$ have $J(s,t)\le1$ and suppose $G(g(s),r)$ holds. Trace zero implies
$$
 -2 C(t) g\le nk\le C(t)g .
$$
Consequently
$$
 e^{-J(s,t)}d_s\le d_t\le e^{2J(s,t)}d_s
$$
with the same inequalities for curve lengths, and the volume form is unchanged. Write $r'=r e^{-J(s,t)}$. At any scale up to $r'$ the later ball contains the earlier ball with radius decreased by $e^{-2J(s,t)}$. The resulting lower volume factor is at least $e^{-6}/2$. For a later loop of length $L<2r'$, its former length is at most $e^{J(s,t)} L<2r$. Its earlier filling therefore remains inside the later ball of radius $e^{3J(s,t)}L$.

By the maximal Codazzi integral and Gauss,
$$
 \int |\mathrm{Rm}(g(t))|^2\le C_1\mathcal E(t)
$$
with $C_1$ numerical, as in [Klainerman–Rodnianski–Szeftel (KRS), arXiv:1204.1767, Remark 2.4](https://arxiv.org/abs/1204.1767). Thus for a sufficiently small absolute $a>0$ the property $G$ at the later time holds through radius
$$
 \min\left(r e^{-J(s,t)},\,a/\mathcal E(t)\right).
$$
The second entry means infinity at zero energy. There is no per-step constant in the first entry.

Subdivide $[t_0,t]$ into finitely many intervals with $J\le1$, possible by regularity on proper compact strips. Iteration, also limiting the initial radius by $a/\mathcal E(t_0)$, gives $G(g(t),l)$ at
$$
 l=\left[\max\left\{r_0^{-1}e^{J(t_0,t)},
        a^{-1}\sup_{u\in[t_0,t]} e^{J(u,t)}\mathcal E(u)\right\}\right]^{-1}. \tag{4}
$$
One can take the supremum over the continuous interval since that only decreases the radius. At this scale both the reciprocal volume ratio and the scaled squared curvature energy are bounded numerically. Apply the fixed-scale KRS restart of QuantitativeMaximal.md on the actual unsmoothed data. Specifically $l\mathcal E(t)\le a$, the maximal estimate bounds the scaled spatial Ricci and derivative of $k$ in $L^2$, and $v(l^{-2}g,1)\ge1/2$. KRS Theorem 2.2 supplies a fixed positive time in these units. Equivalently if breakdown were earlier, the common-interval higher estimate (2.8) and fixed noncollapse give finite $W,\nabla W$ in slice $L^2$ and uniform local Sobolev constants through the supposed endpoint. The lapse and spatial argument in the restart section of QuantitativeMaximal.md then gives the hypotheses of Parlongue Theorem 1.1.4. Hence $t_*-t\ge c_1 l$, proving (1).

Finally, the diagonal block of the critical matrix implies $-2nk\le P g$, so by trace zero $C\le P$. BGL Theorem 2.4 gives $\mathcal E(u)\le\mathcal E(t_0)e^{3I(u)}$. Therefore
$$
 e^{J(u,t)}\mathcal E(u)
 \le \mathcal E(t_0)e^{I(t)-I(u)+3I(u)}
 \le\mathcal E(t_0)e^{3I(t)} .
$$
This proves (2) and its logarithmic consequence. The factor 3 is now entirely the curvature-energy exponent.

## Checks and relation to earlier continuation results

* This is a statement about a finite endpoint of the normalized AF maximal foliation. It does not address all slicings, all decay rates, naked-singularity instability, or generic weak cosmic censorship. The time normalization matters to the restart. The short spatial Ricci flow is only a comparison device.
* The finite-integral AF consequence alone is close to an immediate consequence of KRS at fixed volume and curvature by metric comparison and BGL. The question here concerns divergent distortion, including narrow spikes, and a numerical lower rate. A direct restart at late times from the initial volume inequality alone gives no polynomial dependence of the qualitative KRS time on a degenerating volume ratio. The one-step spatial smoothing argument of QuantitativeMaximal.md gives coefficient $1/6$. It does not give (1), because it pays volume deterioration at each end of the smoothing argument. The exact propagation in (3)–(4) is used to replace that loss. No uniform bound on curvature at the initial time other than the finite input norms is used in the numerical coefficients.
* Simply assuming a lower volume ratio would not allow (3). For example flat products with a short circle can have a positive fixed lower volume ratio on scale 1 and smaller volume than the desired improvement. Conversely, using only short-loop contractions can miss collapse by small simply connected factors. Both inputs were explicitly retained.
* This proof uses substantial named theorems. It is intended as an independently auditable paper result and a harvesting target, not as a certificate in lieu of their formal proofs.
