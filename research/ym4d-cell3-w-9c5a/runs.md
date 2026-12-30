# Long products and the actual centered hierarchy through nearly linear strides in beta

30 December 2026, w-9c5a. Proof for review. A binary split of straight products, together with the squared row norms of the centered masks, improves the crude link estimate of [the curvature calculation](undifferenced.md). This also gives a longer range of **unscaled** small-field control. The distinctions between an individual link in a specified frame, a scaled circulation and a joint large-field estimate are important here.

## 1. Conclusions

Use homogeneous periodic 4D SU(2) Wilson input with $B=\beta\to\infty$ and $K$ centered 81-shift steps, $m=2^K$, $cB\le\kappa_j\le CB$. The shortest period is at least a sufficiently large constant times $m$, with blocking divisibility. One may use the time vacuum by the finite-period estimates. Work on fixed terminal patches with all their necessary backward cones. Use the interpolated frame of Section 2 of [the Fisher estimate](fisher.md) in a dyadic box of size comparable with $m$, or of larger size $T$ with the stated period margin. It is inherited at each coarser lattice vertex. The grid may have any fixed shift. Suppose
\[
              m\lesssim T,\qquad T(\log B)^3=o(B).
 \tag{1}
\]
We can take $T=m$ up to the necessary box constants. All the following bounds hold for each fixed moment order $p$, with constants also depending on the fixed patch and precision bounds.

For stride $n=2^j$ let $\delta^j$ be the chord of a link to 1 in this frame, $a^j$ its imaginary part. Then
\[
      \max_e\|\delta_e^j\|_p\le C_p\sqrt{n/B},\qquad
      \Pr\!\left(\max_{j,e}\frac{\delta_e^j}{\sqrt{n\log B/B}}>C_D\right)
                            \le C_D B^{-D}\quad(D>0).
 \tag{2}
\]
The probability concerns the fixed patch and its cones, uniformly in the total lattice volume. More explicitly for $T\asymp m$, $2\le p\le c B/(m\log^2(2m))$ and sufficiently small absolute $c$ (with the patch and precision bounds fixed),
\[
 \Pr\left(\exists j,e:\ \delta_e^j>C\sqrt{np/B}\right)
                               \le C m^4 e^{-p}.
 \tag{2a}
\]
This is a one-patch tail. It yields no multiplicative penalty per marked link.

Put $A=\sqrt B\,a^0$ and let $\eta^j$ be $\sqrt B$ times the imaginary part of the relative draw, set to zero at mean lengths below $1/2$, as in Section 4 of the curvature calculation. With $C_1$ the true linear link map one has, per component,
\[
 \left\|\sqrt B\,a^K-C_1^K A-
             \sum_{l<K} C_1^l\eta^{K-1-l}\right\|_p
                \le C_p\,m(1+\log m)/\sqrt B .
 \tag{3}
\]
In particular for a terminal face in the inherited frame, or transported by bounded terminal paths to the same frame at the root,
\[
 \sqrt B\,\operatorname{Im}\bar V^K_p
       =(\mathcal A^K d A)_p+
             \sum_{l<K}(\mathcal A^l d\eta^{K-1-l})_p+
             O_{L^p}\big(m(1+\log m)/\sqrt B\big).
 \tag{4}
\]
Here $\mathcal A$ is the linear face map in (9) of [the collapse proof](collapse.md), and $d$ is the forward curl. For a fixed finite linear combination, replacing the noise terms on the right successively by independent Gaussian innovations of variance $B/\kappa_j$ costs at most $C |t|^2 m/B$ in the characteristic function at frequency $t$, also with a bounded input multiplier of modulus at most one. These estimates do **not** replace the initial $d A$ by the bare scaled curvature. Their difference is a separate nonlinear problem.

## 2. The binary product estimate

We use the Gaussian rectangle bound of w-7d21, *The signed replica estimate XXXIV. Gaussian tails for thin Wilson rectangles on arbitrary periodic tori*, `ThermalTails.md` at `d972e7ff973b` on `ym-gear1-shell-7d21`. The interpolation argument in Section 2 of the curvature calculation gives, on every coordinate segment of length $l$ in the box,
\[
 \|h_x U_{[x,y]}-h_y\|_{p}\le C\sqrt{p\,l/B},\qquad p\ge2 .
 \tag{5}
\]
The constant is independent of $p$. The proof sorts boundedly many pairs of dyadic runs per scale and couples the longitudinal rounding in the edge recursion with a factor $1/2$ outside the norm. It uses only Minkowski and the $C\sqrt{p\,l/B}$ rectangle estimates. Prefix mismatches on a full frame path have bound $C\sqrt{pT/B}$ with respect to coordinate-order paths. Thus the probability of the frame normalization being inexact somewhere in the box is at most $CT^4 e^{-cB/T}$, which is $O_D(B^{-D})$ by (1). In (5) one uses the smooth radial frame. In what follows use the unit event indicator for bare estimates, with arbitrary measurable unit frames when this event fails. The exceptional set is negligible at every fixed order after multiplication by any fixed polynomial in $B$.

Let $z_e$ be the framed group link along such a run, with inverses for negative traversals. For any two unit quaternions,
\[
 |\operatorname{Im}(xy)-\operatorname{Im}x-\operatorname{Im}y|
          \le |x-1|\,|y-1|
\]
by expanding $(x-1)(y-1)$. Split the run in halves, recursively down to unit links. The $L^p$ cost at a node of length $d$ on the unit event is at most $C p\,d/B$ by (5) applied to the two subruns and Hölder. Each generation costs at most $C p\,l/B$, including non-dyadic lengths by splitting as evenly as possible. Thus
\[
 \begin{split}
 \left\|\mathbf1_{\rm unit}
        \left(\sum_e\operatorname{Im} z_e-\operatorname{Im}\prod_e z_e\right)
                   \right\|_p&\le C p\, l\log(2l)/B,\\
 \left\|\mathbf1_{\rm unit}\sum_e\operatorname{Im} z_e\right\|_p
       &\le C\left(\sqrt{p\,l/B}+p\,l\log(2l)/B\right).
 \end{split}
 \tag{6}
\]
In particular for $p\le C_0\log B$ the second bound is $O(\sqrt{p\,l/B})$ by (1). The first bound also holds for a concatenation of boundedly many runs of length $O(d)$ at each dyadic size $d\le l$ in descending order. First sum (6) on the runs. In multiplying them, the extra pair cost is bounded by $C p(\sum_d\sqrt d)^2/B$ by the triangle inequality for product chords and (5). The same proof works for reversed order.

Using only individual link bounds would instead permit a term proportional to $l^2/B$. For example $n$ equal rotations about one axis followed by $n$ about a perpendicular axis, with angles $\epsilon/n$, give a perpendicular imaginary component of magnitude $\sin^2\epsilon$. The linear sum misses this entire term. The long subrun bound is essential.

## 3. Linearized links have two different bounds

Write $C_1=S_1-d_0 H_1$ as in (21) of [the first estimate](window.md), with $S_1$ the shifted straight sum and $H_1$ the mean connector sum. Since $C_1$ restricts gradients exactly,
\[
             C_1^j=S_1^j-\sum_{l=0}^{j-1}
                        d_0\,\mathcal R^{j-1-l}H_1 S_1^l ,
 \tag{7}
\]
where $\mathcal R$ restricts a scalar field to even sites at each application. The absolute row bound is $5\cdot2^j$ by the mean connector length two. For a bare input the first term averages straight runs of length $2^j$. Each summand in the other terms uses runs of length $2^l$ with sum of absolute outer coefficients at most four. Thus (6) and geometric summation give
\[
       \max_e\|\mathbf1_{\rm unit} (C_1^j a^0)_e\|_p
                          \le C\sqrt{p\,n/B},\qquad 2\le p\le C_0\log B .
 \tag{8}
\]
This proof estimates the actual average of links inside the chosen frame.

For the innovations we use a different norm. Every row of $S_1^l$ has squared Euclidean norm
\[
 \left(\frac{2d^2+1}{3d^3}\right)^3
          \frac{11d^4+5d^2+4}{20d^3}\le C d^{-2},\qquad d=2^l ,
\]
by (11) of the collapse proof. Thus the row Euclidean norms of $C_1^j$ are bounded by an absolute constant by (7). Individual truncated innovations are conditionally centered and subgaussian with absolute scale by the spherical cap bound. For example a directional component is symmetric and has conditional even moments bounded by $(C k)^k$ at order $2k$, so expanding the exponential gives a conditional moment generating function bounded by $e^{C t^2}$. Independence within a draw gives the same bound for a row, with the exponent multiplied by the squared row norm. Iterating over the past yields
\[
 \max_e\left\|\left(\sum_{l<j} C_1^l\eta^{j-1-l}\right)_e\right\|_p
                   \le C\sqrt{p j}.
 \tag{9}
\]
All these noises are the ones generated by the actual inputs. No linearization of their conditional variances has been used.

## 4. Bootstrap and comparison

By (8)–(9) with $p$ a sufficiently large multiple of $\log B$, the full linearized reading at every stride, in unscaled imaginary units, is bounded by $A_D\sqrt{n\log B/B}$ outside an event of probability $O_D(B^{-D})$. Use a union bound over the $O(m^4)$ links and include the individual initial chords and the truncated relative noise chords at their respective bounds. Include also the unit event. These are the only tests defining the event for the bootstrap.

In the small identity chart the true recursion is
\[
     a^{j+1}=C_1 a^j+B^{-1/2}\eta^j+e^j,\qquad
     |e^j_f|\le C\left(\sum_{e\ {\rm near}\ f}|\delta^j_e|^2+
                                     |1-W^j_f|^2\right),
\]
with $W^j_f$ the relative noise. This is the finite-stencil Taylor estimate in the curvature calculation. If previous chords are bounded by $A\sqrt{n\log B/B}$ for fixed $A$ then the means are near 1, the relative noise is untruncated and the next output is on the small chart. Propagating the quadratic errors using the **absolute** row bound in (7), the total up to stride $n$ is bounded by
\[
        C A^2\sum_{d<n}^{\rm dyadic}(n/d)\,d\log B/B
                   \le C' A^2 n\log(2n)\log B/B .
\]
Its ratio to $\sqrt{n\log B/B}$ is $o(1)$ by (1). Take $A$ large compared with $A_D$ and use chord at most twice the imaginary norm here. This closes the induction and gives the probability assertion in (2).

For (2a) repeat the same argument with $p$ instead of a multiple of $\log B$. In (6), (8) the ratio of the second straight-run term to the first is bounded by $C\sqrt{pm/B}\log(2m)\le C\sqrt c$. At an individual reading Markov with threshold $e$ times the norm bound gives $e^{-p}$. The frame failure bound is covered by the same rate after decreasing $c$. The ratio of the propagated nonlinear error to the target bound is at most $C A^2\sqrt c$. Choose the large absolute induction constant $A$ first and then decrease $c$ again. This proves (2a).

On the preceding high-probability event for (2) let $Z$ be the largest per-edge $L^p$ norm of the chord times the event indicator, divided by $\sqrt{n/B}$ at each stride. In the same calculation bound one factor of each quadratic error by the proved sup bound and the other in $L^p$. For relative noise use the cap bound. This yields
\[
              Z\le C_p+
                C A\sqrt{m\log B/B}\,\log(2m)(1+Z).
\]
Absorb the last coefficient, then include the negligible complement, choosing $D$ after $p$. This proves (2). The unscaled quadratic error now has norm at most $C_p n/B$ with fixed enlarged moment orders. Summing it with the absolute row bound proves (3). The identity $d C_1=\mathcal A d$, expansion on a single square and the $O_{L^p}(\sqrt{m/B})$ terminal path chords give (4). The scaled errors from these last two operations cost only $C_p m/\sqrt B$.

Finally in the one-link innovation estimate (19) of the curvature calculation the factor $1/B+1-|M^j|$ now has norm $O_p(n/B)$, by (2) and the squared deviation bound for a convex combination of unit vectors. For one scalar combination of (4) the squared coefficient norm at offset $l$ is at most $C4^{-l}$ by the curl variance. Replace from the last transition backwards, conditioning on the unreplaced past. The conditional product estimate of that calculation therefore gives $C|t|^2 m/B$ in total. This completes the proof.

`runs_checks.py` tests the binary inequality on noncommuting quaternion products, the two coherent runs, exact gradient restriction and connector expansion against a finite difference of the nonlinear 81-shift means, the squared row sums and the bootstrap exponents. The result gives small chords in a growing window. The global conditional polymer estimate and the physical-scale problem require further input.
