# Entropy from the full score and information about the original Wilson field

30 December 2026, w-9c5a. Proof for review. For the actual homogeneous periodic 4D SU(2) Wilson hierarchy the mutual information per terminal site between the **original bare orbit** and the terminal orbit has a positive lower bound through strides $m=o(\sqrt B)$. Through $m=o(B^{3/10})$ with a period condition we identify its limit. In contrast the collapse criterion would force this information density to vanish on the corresponding physical-scale diagonal under its moment and thermal hypotheses. We also give a one-link score test for that criterion.

## 1. Results

Use normalized product Haar entropy $h$ and the notation of [the growing prediction estimate](memory.md). The number of terminal sites is $N$, and
\[
 \mathscr H_B(V\mid\mathcal C)=-N^{-1}h(V\mid\mathcal C)-\tfrac92\log B .
\]
Omit $\mathcal C$ for a marginal. Let $B=\beta\to\infty$, $m=2^K\to\infty$. Assume finite periodic tori with blocking divisibility and $\log B=o(L)$ for the shortest terminal period $L$, and the precision hypotheses of (1) there. In the following link covariance symbols **include** the variance factor $1/\gamma$ on the noises. Let $E_N$ be the infinite accumulated noise symbol $E^{[\infty]}$ of that estimate (the subscript $N$ here means noise). Let $E_M$ be the continuum Maxwell contribution to the Gaussian limit in (1) of [the Gaussian calculation](gaussian.md). Put $E_*=E_N+E_M$ and for a diagonal symbol $E$ set
\[
 f(E)=\sum_{i=0}^3 s_i\prod_{k\ne i}E_k,\qquad
 H(E)=c_H-\tfrac32\int\log f(E),\qquad
   s_i=|h_i|^2,\quad h_i=e^{iq_i}-1 .
\]
Here $c_H=3\log(2\pi^2)-\tfrac92\log(2\pi e)$ and momentum integrals use probability Haar measure. Write $H_{\rm noise}=H(E_N)$, $H_*=H(E_*)$ and $H_\ell=H(E^{[\ell]})$. The near-zero behavior of $f(E_*)$ is comparable to $|q|^{-4}$, so all logarithms used in these constants are integrable.

**Conditional entropy.** If $m\log^3 B=o(B)$ and $1\le\ell\le K$ with $m2^\ell=o(B)$, then
\[
              \mathscr H_B(V\mid[U^{K-\ell}])=H_\ell+o(1).
 \tag{1}
\]
This includes growing depths. In particular (1) holds for **all** $1\le\ell\le K$ if $m=o(\sqrt B)$.

**Retained information.** For $m=o(\sqrt B)$,
\[
 \begin{split}
 \limsup\mathscr H_B(V)&\le H_*,\\
 \liminf N^{-1} I([U^0];[V])&\ge H_{\rm noise}-H_*\\
 &\ge \tfrac92\log\left(1+\frac{9\gamma}{4\pi^4}(e/\pi)^{16}\right)>0 .
 \end{split}
 \tag{2}
\]
At $\gamma=8$ the last lower bound exceeds $0.0806$ nats per terminal site. Neither (1) nor (2) assumes bounded scaled terminal moments. If $m=o(B^{3/10})$ and the minimum bare period is at least $16 B^{2/5}$, then
\[
 \mathscr H_B(V)\to H_*,\qquad
 N^{-1}I([U^{K-\ell}];[V])=H_\ell-H_*+o(1)
                       \quad(1\le\ell\le K).
 \tag{3}
\]
In particular one can take $\ell=K$ in (3). The limit of the information about the original bare orbit is $H_{\rm noise}-H_*$.

We first give a general upper bound on relative entropy that uses only unscaled local concentration, the last normalized kernel and the full score. It also applies with conditional gauge-invariant laws.

## 2. Entropy and the marginal score

Let $\mathcal C$ be trivial or a recorded ancestor orbit. Write $S_e$ for the normalized last conditional score as in [the Fisher estimate](fisher.md), and use
\[
         J_e=\mathbb E[S_e\mid V,\mathcal C].
\]
The conditional law is invariant under terminal gauge rotations, since a terminal gauge lifts to the ancestor without changing its orbit. Assume every fixed plaquette chord tends to zero in probability, with stationarity, and final precision at most $CB$. Then the framed score covariances have subsequential stationary transverse limits, by the proof of (14) of that estimate. Only boundedness of the score moments (from the cap bound) and convergence to zero of fixed loop chords are needed for this statement. Use one-color covariances, so the full real matrix on a fixed box has three equal copies by simultaneous color symmetry. Suppose a subsequential spectral measure is bounded above by $J_0(q)\,dq$ with a bounded positive semidefinite link matrix $J_0$. Write $J_{0,\rm sp}$ for the three-by-three principal submatrix omitting direction 0. Along that subsequence,
\[
          \limsup\mathscr H_B(V\mid\mathcal C)
               \le c_H+\tfrac32\int\log\det J_{0,\rm sp}(q).
 \tag{4}
\]
A right side of $-\infty$ is allowed. This is a statement along sequences with $\log B=o(L)$.

### Euclidean inequality with conditioning

For a smooth compactly supported density of finite Fisher matrix $J$ in dimension $D$, differential entropy satisfies, for every positive definite $M$,
\[
             h_{\mathbb R}\ge
     \tfrac D2\log(2\pi)-\tfrac12\log\det M +D
                          -\tfrac12\operatorname{Tr}(M^{-1}J).
 \tag{5}
\]
For completeness apply the Gaussian log-Sobolev inequality with precision $M$ to the density relative to that Gaussian. Expansion of the relative Fisher information and integration of $\int x\cdot\nabla p=-D$ cancel the second moment terms and give (5). A short proof after linear reduction to standard Gaussian is to evolve the relative density $f$ by $P_t f(x)=\mathbb E f(e^{-t}x+\sqrt{1-e^{-2t}}Z)$, $Z$ standard normal. Gaussian integration by parts gives entropy derivative $-\int|\nabla P_t f|^2/P_t f$. By Cauchy–Schwarz and $\nabla P_t=e^{-t}P_t\nabla$ this integrand integrates to at most $e^{-2t}\int|\nabla f|^2/f$. The entropy tends to zero by bounded convergence for bounded $f$. Integrate and approximate zeros by a small constant mixture. This proves the required inequality. A common $M$ in (5) allows averaging over conditional laws before optimizing it.

### Coordinates near the identity

For a fixed side-$a$ cube of spatial **link bases** in four dimensions take all three positive spatial links at each base, $r=3a^4$ links in total. Let $D=3r$. Condition on $\mathcal C$ and all remaining original links. Work away from the first time slice and the temporal seam. Express these $r$ links in frames from one root, using spatial links on the slice immediately preceding the cube and temporal links to reach both endpoints. These frame paths are fixed under variations of the selected links. The framed links converge to identity in probability since each resulting loop has a fixed finite filling. Haar measure is preserved. The conditional link scores in these coordinates are exactly the transported $J_e$, because the normalizing constant for the block conditional law has no dependence on the varied links. The conditional block density is bounded by $C_a B^{D/2}$ relative to product Haar. Indeed it is a posterior mixture of products of independent last draws with this cap.

We claim that for its averaged conditional Haar entropy $h_a$, writing $P_a$ for the compression of the limiting three-color spatial score covariance to the block,
\[
       \liminf\left[h_a+r(\tfrac32\log B+\log(2\pi^2))\right]
                      \ge \tfrac D2\log(2\pi e)
                               -\tfrac12\log\det(P_a+\epsilon I)
 \tag{6}
\]
for every $\epsilon>0$. Here the expectation over the exterior is taken **before** the limit. To justify (6) use a smooth fixed group cutoff $\chi$, equal to one near identity, zero outside a small product exponential chart, $0\le\chi\le1$. Split the density $p$ into the normalized parts of $\chi^2 p$ and $(1-\chi^2)p$, with conditional masses $1-u$ and $u$. Entropy is concave. By the cap the contribution of the second part, after adding its share of the displayed dimension term, is at least $u(\log u-C_a)$. Its mean tends to zero since $\mathbb E u\to0$. Omitting this part before allocating that dimension term could leave an error proportional to $u\log B$.

Use $x=\sqrt B\log Y$ on the first part. Haar entropy there after the dimension addition is Euclidean entropy plus the expectation of
$\log\prod_e(\sin(|x_e|/\sqrt B)/(|x_e|/\sqrt B))^2$. This term is bounded on the chart and tends to zero in the averaged, mass-weighted expectation. The similarly weighted average of the Euclidean Fisher matrices converges to $P_a$. Indeed the chart differential in left coordinates, after the scale factor, is bounded and tends to identity, and derivatives of the log Jacobian are $O_a(B^{-1/2})$. The cutoff score $2\nabla_x\chi/\chi$ has weighted second moment $O_a(1/B)$ by the square cutoff. Fourth moments of $J$ give convergence of the remaining covariance and allow removing the cutoff errors. The block frame paths can be used in place of the defining score paths because fixed loop chords vanish. Apply (5) with $M=P_a+\epsilon I$, multiply by the mass and average. Since $\operatorname{Tr}(M^{-1}P_a)\le D$ this proves (6).

### Counting the temporal directions

List the temporal links first. Each temporal column with its last edge omitted belongs to a forest, jointly uniform product Haar by gauge invariance even given $\mathcal C$. The last edge per column costs at most $\tfrac32\log B+C$ in negative conditional entropy by the last-draw cap. Tile the spatial link bases by the preceding blocks, leaving the first slice and the seam and any remainders. The conditional entropy of each block in the chain rule is at least its conditional entropy given **all** the other links and $\mathcal C$. Apply (6). The leftover fraction $O(a/L)$ costs at most $O(a\log B/L)$ per site by the cap. Taking the large lattice limit at fixed $a$, the constants in (6) give exactly $c_H$, since there are three spatial links and nine real tangent coordinates per site.

Use monotonicity of the regularized log determinant under positive matrix order to replace $P_a$ by the compression of the three copies of $J_{0,\rm sp}$. The normalized log determinant at fixed $\epsilon$ tends to the momentum integral. This follows for finite-range kernels by polynomial approximation and boundary counting, then for bounded symbols by positive Fejér smoothing and the normalized Hilbert–Schmidt estimate in Section 2 of [the entropy calculation](entropy_rate.md). Let $\epsilon\downarrow0$ by monotone convergence after subtracting a constant. This proves (4).

## 3. A universal noise ceiling on the score

For diagonal link covariance $E$ put
\[
      \mathcal H(E)= E^{-1}-
       \frac{E^{-1}hh^*E^{-1}}{h^*E^{-1}h}.
\]
For any fixed $\ell$ assume only that the plaquette chords at the ancestor and each subsequent step tend to zero in probability on every fixed box, and that the last $\ell$ precisions divided by $B$ tend to $\gamma$. This is valid under (1) of the prediction estimate by [the unscaled bound](runs.md). It also holds on the physical weak diagonals under (M) of the collapse argument. For $\mathcal C=[U^{K-\ell}]$, every limiting full conditional score has spectral measure
\[
                  \mathsf J(dq)\le\mathcal H(E^{[\ell]})(q)\,dq .
 \tag{7}
\]
The same upper bound holds for the marginal, or for an earlier recorded orbit.

Here is the short proof to clarify the role of the conditioning. Work on the last $\ell$ transitions and choose a fixed local frame from the ancestor links, by bounded paths covering the finite supports. Hold the ancestor fixed and start with zero direction. Add compact shifts $z_l$ of the link directions at the respective last offsets using the adapted rotation (9) of the Fisher estimate. Stop at the first input outside a fixed small identity chart in the inherited frame on the required boxes, at the ancestor before any shift if necessary. The ancestor exit probability tends to zero by the fixed fillings. The entire sequence in these frames tends to identity on the fixed boxes by the concentrated kernels. At a first stop all directions thereafter are zero. If an arriving direction is nonzero and some needed mean has length below $1/2$, the preceding step must have jumped from the small chart to a fixed distance away from identity. This has probability $O(e^{-c B})$ by the cap bound on the previous good means, choosing the stopping threshold sufficiently small. Hence the crude $O(B)$ score cost there is negligible. The other first-stop costs are bounded at fixed depth and their probabilities tend to zero.

Before a stop the angular part cancels except for the shifts and the radial variance costs $O(1/B)$, as in (12)–(13) of the Fisher estimate. Thus the total second moment tends to $\gamma\sum_{l<\ell}\|z_l\|^2$. Projection onto $(V,\mathcal C)$ eliminates all prior rotations since no ancestor variable was varied. The terminal direction in a common frame tends to $\sum_{l<\ell} C_1^l z_l$ and the ancestor paths can be replaced by terminal paths by the unscaled convergence. This gives the analogue of (14) there. The same proof permits extra conditioning on an earlier orbit, or its omission, since it is held fixed. In the limiting transverse quadratic form replace $C_1^l$ by $S_1^l$ modulo gradients. Optimizing gives (7). Explicitly on conserved tests the dual squared norm is $\gamma^{-1}\sum_{l<\ell}\|S_1^{l*}u\|^2$ and is infinite off the conserved space. The last shift supplies a bounded upper bound on the primal, so the same Hilbert space duality as in (15)–(16) there applies.

In a hierarchy with arbitrarily many fixed offsets obeying these assumptions, the **marginal** therefore satisfies
\[
                          \mathsf J\le\mathcal H(E_N)\,dq .
 \tag{8}
\]
This conclusion concerns unscaled flattening. It requires neither a Maxwell input nor a bound on the thermal trace.

## 4. Combining the entropy bounds

The spatial cofactor of the projected precision is
\[
                  \det\mathcal H(E)_{\rm sp}=s_0/f(E).
 \tag{9}
\]
Indeed apply the rank-one determinant identity to the spatial block. Since $\int\log s_0=0$, (4) with (7) gives the upper bound in (1) for every fixed $\ell$. For $\ell\to\infty$ the same upper bound follows by using each fixed number of last transitions in (7) and then sending that number to infinity. Alternatively the orbit Markov chain implies that conditioning on a more distant input gives smaller relative entropy. The reverse bound for both cases is (3) of the prediction estimate. The cases of varying depth follow by subsequence extraction. This proves (1).

For $m=o(\sqrt B)$ the full score estimate (2) of [the Fisher proof](fisher.md) improves (8) to $\mathsf J\le\mathcal H(E_*)\,dq$. Formulae (4) and (9) give the first inequality of (2). Conditional on the ancestor orbit, terminal gauges have the invariant disintegration on each orbit. Thus $I([U];V)=I([U];[V])$ for any ancestor in (1), as in (3) of the earlier orbit calculation. Subtract the normalized entropies in (1) and (2) with $\ell=K$ to obtain the information bound.

In the smaller range, [the three-tenths curvature comparison](three_tenths.md) gives the limiting temporal face covariance in a common frame:
\[
         Q(q)=s_0\operatorname{diag}(E_{*,1},E_{*,2},E_{*,3})
                           +E_{*,0}h_{\rm sp}h_{\rm sp}^* .
\]
This is a bounded symbol, since $E_{*,i}\le C(1+|q|^{-2})$. Its determinant is $s_0^2 f(E_*)$. The lower bound (7) in Section 2 of the entropy calculation applies using bounded scaled second moments. Namely the change to rooted temporal plaquette coordinates is triangular Haar preserving, and the maximum entropy bound on their finite boxes gives $c_H-\tfrac32\int\log\det Q$. The seam is negligible by $\log B=o(L)$. This is $H_*$, proving (3).

### A quantitative margin

Set $r_i=2\sin(q_i/2)/q_i$ by continuity on $[-\pi,\pi]$. The central continuum alias gives $(E_M)_i\ge r_i^2\prod_k r_k^4/|q|^2$, and $(E_N)_i\le4/(3\gamma)$. Since $r_i\ge2/\pi$, every ratio $(E_M)_i/(E_N)_i$ is at least
\[
                     a(q)=\frac{3\gamma}{\pi^2 |q|^2}\prod_k r_k^4 .
\]
Thus $f(E_*)/f(E_N)\ge(1+a(q))^3$. Use convexity of $\log(1+e^x)$, $\int\log r_i=1-\log\pi$ and $\int\log |q|^2\le\log(4\pi^2/3)$ to obtain the last bound in (2). For the one-dimensional identity integrate $\log(2\sin(q/2))$ on $[0,\pi]$ (mean zero) and subtract the mean of $\log q$. The numerical strict inequality uses just $\pi<22/7$, $e>\sum_{k=0}^8 1/k!$ and $\log(1+x)\ge x-x^2/2$ applied to the resulting smaller argument at $\gamma=8$.

## 5. A one-link test on the proposed physical trajectory

Take the slow diagonals under (1)–(2) of [the collapse proof](collapse.md) with finite $\gamma$ and cubic periods. If the physical gaps diverge, its pure-noise conclusion gives limiting face density $D E_N D^*$ with $D v=h\wedge v$. The mixed Ward identity for the limiting $F,J$ needs only (M) and the last-score fourth moments. Positivity of their joint spectral matrix gives $\mathsf J_{\rm ac}\ge\mathcal H(E_N)$ by the Schur complement. This argument uses the second moments **of the limiting field**, supplied by its Gaussian law, without passing unbounded second moments through weak convergence. The opposite measure inequality (8) forces equality and no singular part. In particular for **each direction**
\[
        \frac13\mathbb E |J_{0,\mu}|^2
             \ \longrightarrow\
             \int \mathcal H(E_N)_{\mu\mu}(q)\,dq .
 \tag{10}
\]
Thus a strict upper bound below this constant for even one direction in the iterated upper limit suffices under those hypotheses to bound the physical gap from above. Equivalently one can use a strictly larger mean posterior conditional variance of the normalized last score, since $\mathbb E|S_{0,\mu}|^2/3\to\gamma$. The latter follows from the tangent-plane covariance at the last draw and the fact that its input mean length tends to 1 in probability, with uniform integrability by the cap estimate.

There is an information version. Under the same collapse hypotheses and $\log B=o(L)$, [the fixed-depth identity](information.md) gives $I([U^{K-\ell}];[V])/N\to H_\ell-H_{\rm noise}$ on that diagonal for each fixed $\ell$. The entire bare-orbit information is at most this by data processing on orbits. Sending $\ell\to\infty$ forces the latter density to zero. A positive lower bound such as (2) **at the required physical strides** would therefore suffice. Our unconditional bounds stop at polynomial strides in $B$. In particular the constants in (2) do not justify projecting the information across the much longer unproved portion of the trajectory.

`saturation_checks.py` checks the rational lower bound, the two distinct cofactors, the central alias estimate and a continuous Gaussian-mixture entropy test. The sampled estimate from the central alias alone is a diagnostic. Only the analytic lower bound and the displayed rational calculation are used for the margin.
