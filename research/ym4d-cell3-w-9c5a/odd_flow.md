# First non-Abelian correction through growing centered stochastic histories

30 December 2026, w-9c5a. Proof for review. We transport [the bulk cubic coefficient](odd.md) through the actual 81-shift hierarchy. At first order the noise enters through its linear response **and** through the quadratic term in multiplying the noisy links. We do not need a Gaussian limit for all the framed links.

## 1. Result

Use the homogeneous periodic SU(2) Wilson law with the minimum period and box conventions of the bulk calculation, $B=\beta\to\infty$, $g=B^{-1/2}$, $T\asymp B^{2/5}$. Use $K$ centered steps with the independent shortest connectors and spherical draws of [the classical calculation](classical.md), blocking divisibility, $cB\le\kappa_j\le CB$. Write $m=2^K$. Take a bounded number of terminal plaquettes and paths as in the bulk calculation, now measured in terminal steps with maximum length $l$. Their cones must fit inside the inner bare box of radius $T/1000$. Assume
\[
                       m\le B^{1/20},\qquad l\le B^{1/20}.
\]
The same result holds in the time vacuum, and for any fixed number of randomized histories of the same input. Use the actual transported terminal readings $Y_i$ of $g^{-1}\operatorname{Im}V^K_i$, and polynomial $O$ with the invariant groups of the bulk calculation. We define the two derivatives needed in the formula.

* For bare links $\exp(tA)$ and relative draws $\exp(t\xi_j)$, perform all steps deterministically, multiplying the normalized mean **on the left by the draw**, $V^{j+1}=\exp(t\xi_j)\widehat M^j$. Expand the transported imaginary plaquettes as $t\mathcal L+t^2\mathcal R+O(t^3)$ at zero. Thus $\mathcal R$ is the full quadratic coefficient, including the transports. Imaginary input coordinates give the same coefficients. Use the actual map, not a new randomization.
* With the linear face masks of [the curvature comparison](undifferenced.md) we have
\[
 \mathcal L(A,\xi)=P\,dA+N\xi,\qquad
        P=\mathcal A^K,\qquad N\xi=\sum_{j<K}\mathcal A^{K-1-j}d\xi_j
\]
restricted to the indicated readings. In multiple histories duplicate the incoming rows and use disjoint innovation coordinates. Write $W$ for the diagonal innovation covariance, $B/\kappa_j$ on each link and color at step $j$.
* For a colored terminal test $\theta$ set
\[
    \phi=P^*\theta,\quad u=d^*G\phi,\quad r=du=\Pi\phi,\quad
                     e=W N^*\theta .
\]
Use $\mathcal T$ for the bare quadratic plaquette of the bulk calculation. Let $\mathcal G_Y$ be centered Gaussian with covariance $P\Pi P^*+N W N^*$, in each of three independent colors. Define
\[
   \frac16\mathsf C[\theta^3]=
          \langle\theta,\mathcal R(u,e)\rangle-
                     \langle r,\mathcal T(u,u)\rangle .
 \tag{1}
\]
Then uniformly
\[
 \boxed{\displaystyle
 \mathbb E O(Y)=\mathbb E O(\mathcal G_Y)
    +\frac{g}{6}\mathsf C:\mathbb E O'''(\mathcal G_Y)
    +O(m^2 B^{-3/5}).}
 \tag{2}
\]
This extends the signed, first-order comparison to $m=o(B^{1/20})$. At the upper endpoint the error can be of the order of the correction itself. The leading, unsigned approximation reaches much larger strides in [the three-correction result](three_tenths.md).

## 2. Bounds for the bare masks

Use the interpolated frames and the same symbols as in the bulk calculation. We give details of uniformity since a sum of errors over all triples of bare plaquettes would lose extra powers of $m$. Below $L=\log(2B)$ and $O_p$ denotes a bound at every fixed finite moment order.

The rows of $P$ have mass $m^2$, height $O(m^{-2})$, first differences $O(m^{-3})$ and support radius $O(m)$ by the explicit masks in [the two-copy calculation](replica.md). For $\theta$ bounded and $Z=\langle\phi,F\rangle$, the fixed moments of $Z$ are bounded by Section 6 of the three-correction result. With $H=\max(m,\operatorname{dist}(x,\text{mask centers}))$, the kernels there give
\[
         |u|+|w|\le C m^2 H^{-3},\qquad
               |r|+|\psi|\le C m^2 H^{-4}
 \tag{3}
\]
at $x$, where $w=d_2G\phi$, $\psi=\phi-r$. Inside a mask use one difference on the mask to bound $r$, outside use the second Green difference. Thus $\|r\|_2+\|\psi\|_2\le C$, $\|u\|_2+\|w\|_2\le Cm$. Here and below $\ell^2$ on a deterministic lattice field includes the lattice sum.

Apply the **linear** directions of (3) of the bulk calculation with these sources. Their score and divergence errors are $O_p(m^2 B^{-3/5})$. Indeed use the point bounds with absolute weights from each row, choosing the shift by the weighted sum of their deterministic majorants. This works for the finitely many rows simultaneously. For the leading path response $\lambda_x$ use (3) on each run to get $|\lambda_x|\le C L$ without any shift averaging. We need the following versions of (5) there:
\[
 \begin{split}
 \partial A_f&=u_f+\Gamma\lambda_f+O_p(m^2 B^{-3/10} L),\\
 \partial F_i&=r_i+g\{L_0(A,u)_i-
           (\Pi\mathfrak B(A,(u,w)))_i+[\lambda_{x_i},F_i]\}
                        +O_p(m^2 B^{-4/5} L).
 \end{split}\tag{4}
\]
Here $L_0$ is the map called $L$ in (4) of the bulk calculation, to distinguish it from the logarithm. The first line holds in the inner link region there and the second for all faces of the masks. For the first line sum the individual $g\sqrt T\log(2T)$ errors against the absolute coefficients. For the second, before rounding up to the score error the individual errors in that proof are $O_p(g^2\sqrt T\log(2T)+gT^{-3})$. This is uniform for any source point and target point in the indicated box. The leading derivatives use $v_0$ on the support of its unit cutoff. The outer direction and radial errors use only sums on frame paths, bounded independently of the target. Summing gives (4).

For the pairing $\partial Z$ the first-order term is exactly $D(A,F)$ of Section 4 in that proof. Its coefficients in $A$ have absolute sum $O(m)$ by (3) and Cauchy–Schwarz, those in $F$ at most $C m^2L$. For one fixed target the projected coefficient of $A$ is bounded in absolute sum by $C$ by Cauchy–Schwarz using $|u|+|w|\le C$ and the radial decay in (3) (or by summing $H^{-3}m^2$ against the projection locally and on shells). Explicitly the kernel sum within radius $m$ of that target costs $C\log(2m)/m$, and beyond use $\|\Pi(\cdot)\mathbf1_{|\cdot|>m}\|_2\le C m^{-2}$ and (3). The truncation outside radius $T/32$ in the pairing has coefficients of total mass at most $C m^4T^{-3}$. The paired remainder $O_p(m^4 B^{-4/5}L)$ in (4) is $O_p(m^2 B^{-3/5})$.

In particular $\partial Z-\sigma^2=O_p(g m^2 L)$, with $\sigma^2=\langle\phi,r\rangle$. For each fixed $a$, integration by parts as in (6) of that calculation gives the mixed $A_f Z^a$, $F_i Z^a$ formulas there with errors $O(m^2 B^{-3/10} L^2)$. The direction for this integration by parts is always that of the **whole mask**. The mixed formula is uniform in the single link or face. It follows also that for two bare links
\[
 \mathbb E[(A_f\times A_h) Z^a]=a(a-1)
   (u+\Gamma\lambda)_f\times(u+\Gamma\lambda)_h\,
         \mathbb E\mathcal Z^{a-2}+O(m^2 B^{-3/10} L^3),
 \tag{5}
\]
where $\mathcal Z$ is normal of variance $\sigma^2$. Indeed the base expectation at $a=0$ is zero by common color invariance. Differentiating the two link factors gives the two mixed recursions just proved, differentiating $Z^{a-1}$ gives $(a-1)\sigma^2$ times the term two orders lower up to the same error. This proves (5) by induction with the Gaussian moment recursion. A scalar dot product in place of the cross product would in general have an additional contraction.

Finally (7)–(8) of the bulk calculation apply with these masks. The mixed errors there, including the prefactor $g$, now cost at most $C m^4 B^{-4/5}L^4$ and the discarded tails cost $C g m^4 T^{-3}L$. Both fit the error in (2). Thus the framed bare linear reading $PF$ has the expansion in (2) **before** taking invariants, with the cubic form divided by six given by
\[
               \langle\psi,\mathcal T(u,u)\rangle+
                            \langle\phi,[\lambda,r]\rangle .
 \tag{6}
\]
The estimates use bounded combinations of finitely many masks, so they polarize uniformly.


## 3. Taylor expansion and replacement of innovations

In the inherited frames use $\eta_j$ equal to $g^{-1}$ times the imaginary part of the left relative draw, truncated at mean norms below $1/2$ as in [the run calculation](runs.md). The time-zero of the recursion is the bare link field. Put
\[
       \mathcal D(A,\xi)=\mathcal R(A,\xi)-P\mathcal T(A,A).
\]
After rotating each group to the corresponding root frame we have
\[
       Y=PF+N\eta+g\mathcal D(A,\eta)
                     +O_p(g^2 m^3(1+l)^2).
 \tag{7}
\]
Every component of $\mathcal D$ is a sum of cross products of the input vectors with deterministic coefficients of total absolute value at most $C m^2(1+l)$.

Here are details of the bounds. At stride $n$ the linear and quadratic link coefficients have absolute sums $O(n)$ and $O(n^2)$. For the first use the absolute row bound $5\cdot2^j$ for the iterated linear link map from (7) of the run calculation, including a geometric sum for all injections. For the second, the one-step quadratic term has bounded coefficients and uses two linear inputs, and $\sum_{d<n}(n/d)d^2\le Cn^2$ on dyadic strides. Each quadratic term in the imaginary component is a cross product. Normalizing a quaternion mean contributes no such term since its norm is $1+O(t^2)$. At a face, transport adds only the bracket of its linear reading with the linear sum along its path, giving the claimed coefficient bound.

For the Taylor remainder the actual input link divided by $g$ in imaginary coordinates has fixed moments $O_p(\sqrt n)$ by (2) of the run calculation, and differs from its linear expression by $O_p(g n\log(2n))$ by (3) there. The one-step scaled cubic remainder is $O_p(g^2 n^{3/2})$ on the near-identity chart, and replacing the inputs of its quadratic term by the linear inputs costs $O_p(g^2 n^{3/2}\log(2n))$. Propagate with the same absolute row bound to get at most $O_p(g^2 m^3)$ including the face. For path transport use the chord of each link of size $O_p(g\sqrt m)$ and the twice telescoped product, as in Section 5 of the bulk proof. In the bracket replace the face and path sums by their linear parts, with the same accumulated quadratic bounds. This gives the stated $l$ dependence. All estimates hold at single readings uniformly in location by using their individual cones. A union over the polynomially many links used here preserves negligibility of the exceptional event. Lastly $PdA=PF-gP\mathcal T(A,A)+O_p(g^2m^2)$, which gives (7).

Expand $O$ through first order in (7). The leading linear readings have bounded fixed moments and the quadratic terms have $O_p(m^2(1+l))$ bounds by their absolute coefficients. Thus the extra errors cost at most $C g^2 m^4(1+l)^2=O(m^2 B^{-3/5})$. Replace all remaining $\eta$ by independent centered Gaussians of covariance $W$, independent of the bare law, from the last level backwards. The cost in a fixed joint moment of the $N\eta$ and at most two additional individual innovations, with bounded-moment bare factors, is at most $Cm/B$. Indeed the innovations are conditionally independent at a step with fixed-order one-link moment errors $O_p(n/B)$ for input stride $n$, by the run calculation. Each combined deterministic row of $N$ and the two extra unit rows has bounded $\ell^2$ norm by the squared curl bounds in the curvature comparison. In the conditional moment expansion only repeated links occur, so the sum of absolute coefficients is bounded at fixed degree by the corresponding power of this norm. Telescope the moment errors and use Hölder before summing over indices, then sum $n/B$ over dyadic $n<m$. Previous partial sums have bounded moments by the conditional subgaussian bound. Multiplying by $1+g m^2(1+l)$ is harmless.

With the resulting Gaussian innovations the leading term has (6) with covariance enlarged to that of $\mathcal G_Y$. The quadratic term in (7) contributes to the cubic form divided by six exactly
\[
                 \langle\theta,\mathcal D(u+\Gamma\lambda,e)\rangle .
 \tag{8}
\]
In fact (5), the analogous one-link formula and ordinary Gaussian integration by parts contract the two factors in each cross product against separate linear readings. The covariance of two innovations is scalar in color, so their contraction within a cross product vanishes. On a scalar power $n$ the choice of the quadratic insertion and these two readings gives $n(n-1)(n-2)$ as required. The mixed errors in (8), including the prefactor and coefficient sum, cost at most $C m^4(1+l) B^{-4/5}L^3$. This is $O(m^2B^{-3/5})$ since $m^2(1+l)\le 2B^{3/20}$. No analytic differentiation of the law of the innovations is required.

## 4. Cancellation under the nonlinear block map

Write $\lambda_{\rm rt}$ for the rotations at the group roots, and $\lambda_{\rm in}$ for the restriction to the bases of the innovation links at the relevant strides. Equivariance gives
\[
 \begin{split}
 \mathcal D(u+\Gamma\lambda,e)-\mathcal D(u,e)
   =[\lambda_{\rm rt},P r+N e]-P[\lambda,r]-
                                      N[\lambda_{\rm in},e].
 \end{split}\tag{9}
\]
Indeed on the deterministic curve defining the derivatives perform the site transformations $\exp(t\lambda_x)$. The new first-order links are $u+\Gamma\lambda$. The innovations, as left factors, change at second order by $[\lambda_{\rm in},e]$. In the expansion of the difference between the transported faces and the $P$-mapped bare faces, every second-order **bare link** change cancels since their first-order maps agree. Expanding the two conjugations of the outputs and moving the innovation change to the right proves (9).

Pair with $\theta$. The last term is zero since $e=W N^*\theta$ with color-scalar diagonal $W$. The middle term cancels the moving-frame term in (6). The root term has the same form as (9) of the bulk proof with covariance $P\Pi P^*+N W N^*$. Its contraction against a group-invariant polynomial vanishes by the differentiated common-rotation identity there. In particular the frame response to a basis source again has parallel color. What remains is
\[
 \langle\psi,\mathcal T(u,u)\rangle+\langle\theta,\mathcal D(u,e)\rangle
     =\langle\theta,\mathcal R(u,e)\rangle-\langle r,\mathcal T(u,u)\rangle .
\]
This proves (1)–(2). Equivariance of the noise law is essential even though the last pairing is zero.

`odd_flow_checks.py` calculates the imaginary Taylor coefficients by ordered products for all 81 shifts through two steps, compares with finite quaternion perturbations, and checks (9) as a vector identity. In its test the norm of the last term in (9) exceeds 360, even though its final pairing is zero. Keeping only the projected bare cubic gives a different answer from the full coefficient. The checks also show the time component generated by connector gradients from a purely magnetic response.
