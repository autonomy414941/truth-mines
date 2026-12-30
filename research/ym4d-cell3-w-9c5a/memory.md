# Removing the predictable part of a growing centered history on gauge orbits

30 December 2026, w-9c5a. Proof for review. This gives an upper bound on the conditional **differential** entropy, equivalently a lower bound on the normalized conditional relative entropy. It applies even when the ancestor is the original bare field and the number of subsequent blocking steps diverges. It does not require tightness of the terminal curvature in scaled units. Two points are central. Subtract the noiseless history **before** estimating its nonlinear errors. Remove the accumulated gradient by an actual site gauge, then add an independent Gaussian site rotation to compute the entropy price of gauge randomization.

## 1. Statement

Use the homogeneous periodic 4D SU(2) Wilson law at $B=\beta\to\infty$ and the centered 81-shift kernels. Write $U^j$ for level $j$, $V=U^K$, $m=2^K$. Assume divisibility, finite terminal tori with shortest period $L\to\infty$, $\log B=o(L)$, and
\[
    m\log^3 B=o(B),\quad cB\le\kappa_j\le CB,\qquad
            \kappa_{K-1-l}/B\to\gamma>0
 \tag{1}
\]
for each available fixed last offset. Choose $1\le\ell\le K$, $r=2^\ell$, $n_0=m/r$ and assume
\[
                                m r=o(B).
 \tag{2}
\]
Let $U=U^{K-\ell}$, and let $N$ count terminal sites. For a level $l$ measured backwards from the last draw, the straight sum $S_1^l$ has the tent and segment masks of (11) of [the collapse calculation](collapse.md). Let $E^{[\ell]}$ be the diagonal link covariance with symbol
\[
         E^{[\ell]}=\gamma^{-1}\sum_{l=0}^{\ell-1} S_1^l S_1^{l*},
 \qquad f_\ell=\sum_i |h_i|^2\prod_{k\ne i}E_k^{[\ell]},
 \qquad h_i=e^{iq_i}-1 .
\]
Thus $E^{[\ell]}$ **includes** the variance factor $1/\gamma$. Each term is a convolution on the terminal lattice, interpreted on the infinite grid for the symbol. It agrees with (7) of [the orbit entropy calculation](information.md), with $\gamma^{-1}$ now inside the notation. Define
\[
         H_\ell=c_H-\tfrac32\int\log f_\ell,\qquad
     c_H=3\log(2\pi^2)-\tfrac92\log(2\pi e)
\]
using probability momentum measure. The value at $\ell=\infty$ is $H_{\rm noise}$. The link covariance lies between $\gamma^{-1} I$ and $4/(3\gamma) I$ by the nonnegative mask autocorrelations and row and column sums, and the sum converges uniformly. Use normalized product Haar differential entropy $h$ on the group, and $[U]$ for the gauge orbit.

**Theorem.** For all the indicated sequences,
\[
        \liminf\left[-N^{-1} h(V\mid[U])-\tfrac92\log B-H_\ell\right]\ge0 .
 \tag{3}
\]
In particular this lower bound holds with $\ell=K$ when $m=o(\sqrt B)$. The reverse bound and a strict information consequence will use the full score. The fixed-offset result of the orbit entropy calculation required the scaled moment hypothesis. Here the approximation is centered on the actual nonlinear predictor and uses the unscaled estimates of [the long-product proof](runs.md) instead.

## 2. The difference of the histories

Given $U$, define $P^j=U$ at $j=K-\ell$, then take $P^{j+1}=\widehat M(P^j)$ deterministically at every subsequent step. Use any fixed measurable convention at zero. This predictor need not have tight scaled plaquettes. On every fixed terminal patch and its backward cone take an inherited interpolated frame $h_x$ based on the bare field, as in the long-product proof with $T\asymp m$. For this section $h_x$ at a vertex denotes this frame, distinct from $h_i$ in momentum space. A superscript indicating a field in that frame will be suppressed.

Write $a^j$ and $p^j$ for the imaginary parts of $U^j$ and $P^j$. Use the independent left relative draws $W^j$ given the past, so $U^{j+1}=W^j\widehat M(U^j)$ wherever the mean is nonzero. Let $\eta^j=\sqrt B\,\operatorname{Im}W^j$ when $|M|\ge1/2$, zero otherwise. These are Lie vectors at the initial vertices and will transform by conjugation. All statements about them below hold also in the original coordinates. Define
\[
 Z^j=\sqrt B(a^j-p^j),\qquad
 N^j=\sum_{l=0}^{j-(K-\ell)-1} C_1^l\eta^{j-1-l} ,
\]
where $C_1$ is the full linear derivative, including endpoint connectors. At stride $n=2^j\ge n_0$, put $k=\log_2(n/n_0)$. We claim, componentwise at every fixed finite order $p$,
\[
     \|N^j_e\|_p\le C_p\sqrt k,\qquad
     \|(Z^j-N^j)_e\|_p\le C_p\, n/\sqrt{n_0 B}.
 \tag{4}
\]
The first assertion is (9) of the long-product estimate. The link bounds (2) there apply also to the predictor, simply setting all later innovations to zero. They use the rectangle moments of w-7d21, *The signed replica estimate XXXIV*, `ThermalTails.md` at `d972e7ff973b` on `ym-gear1-shell-7d21`.

Here are details for the second assertion. On the common high-probability event of that estimate, all chords of the two fields at stride $d$ are bounded by $C\sqrt{d\log B/B}$, also bounding the relative noise chords. We can take the exceptional probability $O_D(B^{-D})$ for any fixed $D$, increasing the constant. In the small chart use the smooth expansion of the next link in input imaginary coordinates and the relative noise. After subtracting the deterministic update and the linear terms the scaled residual is bounded by
\[
 C\left(\sum_{\rm near}\delta_d+|1-W|\right)
       \left(\sum_{\rm near}|Z^{\log_2 d}|+|\eta|\right),
 \tag{5}
\]
where $\delta_d$ denotes the chords of both fields. Indeed the derivative of the Taylor remainder is bounded by the distance from the chart origin, uniformly on the fixed stencil. There are only boundedly many neighbors. This is why a separate absolute estimate of the two Taylor remainders would lose information.

Let $z_n$ be the supremum of the $L^p$ norms of the components of $Z^j$ times the event indicator at stride $n$. Propagating (5) with $\|C_1^l\|_\infty\le5\cdot 2^l$ gives
\[
       z_n\le C_p\sqrt{k+1}+
          C\sum_{n_0\le d<n}^{\rm dyadic}
                 (n/d)\sqrt{d\log B/B}\,(1+z_d).
\]
It follows that
\[
       z_n\le C'_p\left(\sqrt{k+1}
                          +n\sqrt{\log B/(n_0 B)}\right).
\]
For example substitute a large constant times $\sqrt{k+1}$ plus a second larger constant times the second term, using $\sum_{i\ge0}2^{-i/2}\sqrt{i+1}<\infty$ on the first and $\sum_{d\le m}\sqrt{d\log B/B}=o(1)$ on the second. Now use the fixed-moment $C_p\sqrt{d/B}$ bound for the first bracket in (5), the last inequality at doubled moment order for the second and Hölder. Propagation of the new residual bounds costs at most
\[
       C_p\frac{n}{\sqrt{n_0 B}}
                        \left(1+\sqrt{n\log B/B}\right).
\]
The exceptional set costs less than any needed power by boundedness up to polynomial factors, choosing $D$ after $p$. This proves (4).

At the terminal level the left logarithmic error, in the same frames, satisfies
\[
        \sqrt B\log\!\big(V_e(P^K_e)^{-1}\big)
                         =N^K_e+o_{L^p}(1) .
 \tag{6}
\]
Use the principal logarithm, with an arbitrary convention at its cut. The extra error on the small chart is bounded by $C|Z^K_e|$ times the two chords since the difference vanishes on the diagonal. Its norm is at most $C_p\sqrt{m/B}(\sqrt\ell+\sqrt{mr/B})$. The bound (2) makes the error in (4) small as well. In particular no hypothesis on the absolute size of $\sqrt B\log V_e$ is being made.

## 3. A single global gauge removes the connector gradients

The exact decomposition (7) in the long-product calculation is
\[
         C_1^l=S_1^l-d_0\Psi_l,\qquad
         \Psi_l=\sum_{k=0}^{l-1}\mathcal R^{l-1-k}H_1 S_1^k ,
              \qquad\Psi_0=0 .
\]
Here $d_0$ is the forward gradient, $\mathcal R$ restricts to even vertices, and $H_1$ is the mean connector sum. Each scalar row of $\Psi_l$ has Euclidean norm bounded by $C$, since those of $S_1^k$ cost $C2^{-k}$. Its bare support is within $C m$ of the terminal site for the indicated noise level.

We must use one orbit representative on the whole torus, rather than a different one in each box. At every terminal vertex $x$ form the sum
\[
                       \psi_x=\sum_{l<\ell}(\Psi_l\eta^{K-1-l})_x
 \tag{7}
\]
in original coordinates with this convention. Transport each source vector to $x$ by a fixed coordinate-order path of the **bare** links from the bare vertex $mx$ to the inherited source vertex. Use lifted local offsets and reduce them periodically. In the local auxiliary frame this rule differs from simply applying the displayed real coefficients to the framed noises by $o_{L^p}(1)$ at every site. Indeed the transport in the inherited frame has chord norm at most $C_p\sqrt{m/B}$ by the straight segment estimate, uniformly over the sources. Given the bare field, the changes of the coefficients are fixed. The conditional subgaussian row bound for the innovations, iterated through the levels, gives an $L^p$ error at most $C_p\sqrt{\ell m/B}$, by taking the $L^p$ norm of the square root of the sum of squared coefficient changes. For $p\ge2$ this last step uses Minkowski on the squared quantities. This is $o(1)$ by (1). Also $\|\psi_x\|_p\le C_p\sqrt\ell$. The use of bare paths makes this coefficient argument valid even at growing depth.

Apply the site gauge $g_x=\exp(-\psi_x/\sqrt B)$ to $V$ in the original lattice coordinates, calling the result $W$. The sign adds $+d_0\psi$ to the left error in (6), since $W_{xy}=g_x V_{xy}g_y^{-1}$. In the inherited frame, replacing transport along $V_{xy}$ by identity here costs $C_p\sqrt{\ell m/B}$, and the logarithmic product errors cost $C_p(\ell+1)/\sqrt B$, by (4)–(6) and Hölder on the small chart. The tails can be taken negligible by the fixed-order bounds at enlarged orders and the cap estimates. More explicitly a site rotation outside a fixed small chart requires $|\psi_x|>c\sqrt B$, with subgaussian tails at scale $C\sqrt\ell$, and the field chords have the high-probability bound used in (5). Consequently
\[
       \sqrt B\log\!\big(W_e(P^K_e)^{-1}\big)
                   =\sum_{l<\ell}(S_1^l\eta^{K-1-l})_e+o_{L^p}(1)
 \tag{8}
\]
in these frames. Since $\Psi_0=0$, the gauge is measurable **before the last draw**. In particular the conditional law of $W$ given $U$ has a density with the ordinary last-link product upper bound, even after mixing.

The right side of (8) has uniformly bounded moments at all fixed orders, by the square row norms and the conditional subgaussian estimate. Its covariance on each fixed patch differs by $o(1)$ from the compression of $E^{[\ell]}$ in each of three colors. To check this, the noises are orthogonal between levels by conditional centering and between distinct links at each level. For each fixed last offset their conditional variances converge in mean to $1/\gamma$ by the spherical estimate (19) of the curvature proof and the unscaled chord bounds. The tail of their summed variance is at most $C\sum_{l\ge l_0}4^{-l}$. All statements with a varying $\ell$ can equivalently be checked on subsequences of fixed $\ell$ or $\ell\to\infty$.

For entropy given $U$ the coordinates must be chosen measurably from $U$. On each fixed patch use a common root at a terminal vertex and transport each initial vertex along coordinate paths of $U$ from the inherited root. These paths have length at most $C_{\rm patch}r$. In the auxiliary frame they differ from the identity by $O_{L^p}(r\sqrt{n_0/B})=O_{L^p}(\sqrt{mr/B})$. Therefore by (2) they give the same covariance limit in (8). The common auxiliary rotation at the root can be removed in the covariance calculation by simultaneous color invariance, or by using an auxiliary frame left-multiplied throughout by its inverse value at that root. This choice is made from the bare field, so all the innovation bounds remain valid.

## 4. Paying exactly for orbit averaging by a site rotation

Let $\chi_x=\exp(\xi_x/\sqrt B)$ with independent $\xi_x$ of law $N(0,t I_3)$ truncated to $|\xi_x|\le\sqrt B/2$, $t>0$ fixed. These are independent of everything so far. Let $G$ be a further independent product of uniform Haar site gauges and set $Y=G\cdot(\chi\cdot W)$. The conditional law of $Y$ given $U$ is the conditional law of $V$ given $[U]$. Indeed conditional on the history the independent uniform gauges average the orbit, which is the same for $W$ and $V$. Equivariance and the invariant law of $U$ identify this average with the orbit conditioning. Therefore
\[
 \begin{split}
 h(V\mid[U])=h(Y\mid U)
     &=h(\chi\cdot W\mid U)+ I(G;Y\mid U)\\
     &\le h(\chi\cdot W\mid U)-h(\chi).
 \end{split}
 \tag{9}
\]
The inequality follows from the conditional Markov chain $G\to G\chi\to Y$. Since $G\chi$ is uniform, $I(G;G\chi\mid U)=-h(\chi)$. Haar entropy uses probability Haar both on sites and on links. In particular
\[
         N^{-1}h(\chi)=-\tfrac32\log B-\log(2\pi^2)
                                  +\tfrac32\log(2\pi e t)+o(1)
 \tag{10}
\]
by the exponential chart Jacobian and Gaussian truncation.

On a fixed cube of link bases of side $a$ take all four positive links per site. In the coordinates of (8) using the $U$ paths, replacing $W$ by $\chi\cdot W$ adds $-d_0\xi$ to the limiting reading, with $\xi$ expressed in the same vertex frames. The errors vanish in mean square by the small chords, and the new independent isotropic colors remain independent in these frames. Thus its covariance approaches the compression of
\[
                      C_t(q)=E^{[\ell]}(q)+t h h^*
 \tag{11}
\]
in three copies. The same estimates are uniform over cube locations. For the entropy bound, given $U$ first translate each link by its predictor and conjugate by the chosen $U$ transports, which preserves product Haar. Use principal log coordinates scaled by $\sqrt B$. Their Haar density is at most $(2\pi^2)^{-1}B^{-3/2}$ per link. Removing the conditioning in these coordinates and using maximum entropy at fixed covariance bounds the Haar entropy on each cube from above by
\[
  -4a^4\big(\tfrac32\log B+\log(2\pi^2)\big)
        +6a^4\log(2\pi e)+\tfrac32\log\det (C_t)_a+o(1).
\]
Here $(C_t)_a$ denotes one-color compression. Tile the link bases by such cubes. By entropy subadditivity one can omit the fraction $O(a/L)$ at the seam since Haar entropy is nonpositive. The error in the leading term per site is $o(1)$ for fixed $a$. Then take $a\to\infty$. The normalized log determinant tends to $\int\log\det C_t$ by approximating the logarithm by polynomials on the compact positive spectral interval, with boundary terms $O(1/a)$ for each power. Indeed all symbols here have common finite Fourier range by the mask support, and one may first pass to the fixed-depth or infinite-depth subsequence as above.

Combining (9)–(11), the lower bound for the normalized conditional relative entropy on this subsequence is
\[
                  c_H-\tfrac32\int\log\left(\det C_t/t\right).
\]
The determinant identity reads $\det C_t/t=f_\ell+\det E^{[\ell]}/t$. Let $t\to\infty$ **after** the previous limits. Since $f_\ell$ is uniformly comparable to $\sum_i|h_i|^2$, its logarithm is integrable with a common majorant. This proves (3).

`memory_checks.py` checks the sign of the actual gauge correction against two nonlinear 81-shift steps, late prediction versus a failed separate estimate, the data-processing cost on a finite group, the Haar chart constants, the spatial cofactor and the determinant limit. The entropy calculation uses a single unconditional bound in Haar coordinates after translation by a predictor. It does not estimate conditional probabilities uniformly over every external configuration.
