# Conditional entropy on gauge orbits and the information retained across scales

30 December 2026, w-9c5a. Proof for review with `information_checks.py`. We study the actual nonlinear centered-kernel chain under the weak-scale moment hypothesis (M). The result identifies a sharp ceiling for the normalized relative entropy and the exact information per site in the case of an unbounded physical gap under the neutral thermal estimate. The ceiling by itself gives no strict inequality.

## 1. The formula

Use the hierarchy and scaling (1) of [pure-noise rigidity](collapse.md) with $0<\gamma<\infty$, and cubic periods. Write $B=B_b$, $V=V_b$, $U=V_{b+\ell}$, with $\ell\ge1$ **fixed**, $n$ the number of sites at $b$, and $L=n^{1/4}$. Take any sequence on which $B,L\to\infty$, $\log B=o(L)$, the precision and scale ratios have the indicated limits at all the fixed offsets, and
\[
          \sup_{0\le j\le\ell}\sup_p B\,\mathbb E|1-(V_{b+j})_p|^2
                 \le C_\ell .
 \tag{1}
\]
The ancestor law is invariant under site gauges. Write $[U]$ for its gauge orbit and $h$ for differential entropy relative to product **probability Haar** on the indicated links. Thus $h$ is nonpositive. Entropies given other variables are averaged over those variables.

Use $E_{i,\ell}$ from (2) of [the entropy calculation](entropy_rate.md) with the sum restricted to $0\le k<\ell$, corresponding to the last $\ell$ independent link noises. As there, put $s_i=|e^{iq_i}-1|^2$ and use probability momentum measure. Define
\[
 \begin{split}
 f_\ell(q)&=\sum_i s_i\prod_{j\ne i} E_{j,\ell}(q),\\
 H_\ell&=c_H+\tfrac92\log\gamma-\tfrac32\int\log f_\ell,\qquad
 c_H=3\log(2\pi^2)-\tfrac92\log(2\pi e).
 \end{split}
\]
Then
\[
 \boxed{\displaystyle
    -n^{-1}h(V\mid[U])-\tfrac92\log B \longrightarrow H_\ell .}
 \tag{2}
\]
In particular for $\mathscr H_B=-h(V)/n-\tfrac92\log B$,
\[
          \mathscr H_B+\frac1n I([U];[V])=H_\ell+o(1).
 \tag{3}
\]
The reason for the orbits in (3) is that given $[U]$ the output law is gauge invariant. By equivariance and input invariance it is the same as the conditional law given the full ancestor followed by fresh independent Haar site gauges at the output. A gauge-invariant law has the uniform orbit disintegration also after conditioning on its orbit. Hence $I([U];V)=I([U];[V])$. Conditioning on the **full** input and leaving the output gauge unrandomized would give a different leading entropy.

For a sequence satisfying (1) at every fixed offset, (3) implies
\[
       \limsup\mathscr H_B\le H_{\rm noise}=\lim_{\ell\to\infty}H_\ell .
 \tag{4}
\]
If the physical gaps diverge on the slow diagonals of [the collapse proof](collapse.md) with the neutral thermal hypothesis there, then on those diagonals
\[
 \mathscr H_B\longrightarrow H_{\rm noise},\qquad
 \frac1n I([V_{b+\ell}];[V_b])\longrightarrow H_\ell-H_{\rm noise}.
 \tag{5}
\]
Indeed (3) in [the entropy calculation](entropy_rate.md) gives the reverse bound in (4) under collapse. The remaining information in (5) has a universal strictly positive scale for each finite $\ell$,
\[
 \tfrac92\log(1+4^{-\ell}/270)
          \le H_\ell-H_{\rm noise}\le 6\cdot4^{-\ell}.
 \tag{6}
\]
Thus under those same moment and thermal assumptions, a strict excess of the orbit information density over the right limit in (5), with a uniform margin at even one fixed depth in the iterated lower limit, would suffice for a physical gap upper bound. The entropy deficit in (3) is independent of which fixed ancestor depth is used after subtracting the baseline (6).

## 2. Local conditional Gaussian calculation

At fixed $\ell$ use framed coordinates on any fixed box containing the whole required ancestor stencil. Each ancestor link in a tree frame differs from 1 by $O_{L^2}(1/\sqrt B)$ by (1) and finite loop fillings. Pass the frame down at the even sites. At a fixed transition the deterministic mean near the flat field has norm tending to 1. The scaled tangent error of each normalized draw converges to $N(0,\gamma^{-1}I_3)$, independently over links and independently of the past in the limit. This follows from the spherical density and normal coordinates. More explicitly for a deterministic framed input whose scaled link logarithms converge, Taylor expansion gives a linear image of the input plus these independent Gaussians. The expansion is uniform on compact sets of the scaled logarithms. Tightness of the outputs and iteration give this assertion for any fixed number of steps.

The derivative on links consists of the triangular average of the two-link segment, plus the difference of the averaged endpoint connectors. The latter is a gradient, since the two endpoints use the same distribution of paths. A gradient remains a gradient through the linear maps. In a circulation all gradient pieces thus vanish, including the linearized change of tree. For the output noise on any set of cycles the resulting one-color covariance is obtained by taking their circulations of a translation-invariant link field of symbol
\[
                  \gamma^{-1}\operatorname{diag}(E_{i,\ell}).
 \tag{7}
\]
The three colors are independent. This uses the convolution of the stride-two masks, as in (9)–(11) of the collapse proof. Ancestor shifts in this calculation are deterministic given the framed input. In particular on a block of temporal plaquettes the shift is the corresponding block of $A^\ell F_U$, with the ancestor curvature scaled by $\sqrt B$ and transported to the ancestor of the output root. This formula for the shift is accurate up to $o_P(1)$ on fixed boxes. The input moment bound gives a bounded second moment for each component of this predictor, uniformly in the location and the box size at fixed $\ell$, by unitarity of the transports and the finite mask.

Here is a conditional entropy consequence for a fixed open cube $Q=\{0,\ldots,R-1\}^4$ of vertices. Use the internal links and a fixed spanning tree from a corner. Write $Y_Q$ for the list of the $r=4(R-1)R^3-R^4+1$ non-tree links in that rooted tree frame. Each is the holonomy of its fundamental cycle. Write $C_R$ for the compression of the one-color symbol $\operatorname{diag}(E_{i,\ell})$ to the internal links, $D_R$ for the matrix of those cycle circulations, and $K_R=D_R C_R D_R^{\mathsf T}$. Then
\[
 \liminf\left[h(Y_Q\mid U)+r(\tfrac32\log B+\log(2\pi^2))\right]
       \ge \tfrac{3r}{2}\log(2\pi e/\gamma)+\tfrac32\log\det K_R .
 \tag{8}
\]
In (8) there is no fresh output gauge randomization. The root frame of the actual conditional sample is used.

To check entropy convergence from below, the last link density at mean $m$ is proportional to $\exp(t\langle v,\hat m\rangle)$ with $t\le C B$. Its supremum is at most $C B^{3/2}$ by the spherical cap integral. The norm of its tangential derivative is at most $C B^2$, using $t\sin\theta\exp[-t(1-\cos\theta)]\le C\sqrt t$. Given the previous scale and the terminal tree links the cycle coordinates are isometric images of independent last-link draws. The product bounds therefore persist after mixing, including given $U$. In log coordinates $x=\sqrt B\log Y_Q$ let $g_B$ be the conditional Euclidean density and
\[
 J_B(x)=\prod_i \left(\frac{\sin(|x_i|/\sqrt B)}{|x_i|/\sqrt B}\right)^2 .
\]
On the principal chart $g_B/J_B$ is uniformly bounded by a constant depending on $R,\ell$, and $g_B$ is equicontinuous on compact sets by the derivative estimate. For any sequence of deterministic inputs with convergent scaled logarithms in the ancestor frame, the conditional weak convergence above gives locally uniform convergence of these densities to a translated Gaussian of covariance $\gamma^{-1}K_R$ in each color. The root gauge of the ancestor frame may be set to identity. The entropy inside the brackets in (8) for such an input is $-\int g_B\log(g_B/J_B)$. On the tails the integrand is bounded below by $-C_{R,\ell}g_B$, so tightness and local convergence give the claimed lower limit. The lower bound is uniform on compact sets of the framed ancestor data by subsequence extraction. On their complement the same density bound gives a uniform lower bound after the subtraction. Tightness from (1), followed by increasing the compact set, proves (8).


## 3. Lower bound for conditional Haar entropy

Pack the terminal vertex torus by cubes $Q$ of side $R$ separated by corridors of fixed width, say 12, leaving the excess at the seam. Use a local tree in each cube with a corner root. Join that root by one edge to the connected exterior vertex set, and use a tree on the latter. This gives a global spanning tree. The number of exterior and joining tree links is $O(n/R+nR/L)$, with an absolute constant. Call their list of **original** terminal variables $C$. In global tree coordinates the internal cycles of each cube differ from $Y_Q$ just by conjugation by a function of $C$. All the internal lists $Y_Q$ are independent given $U$ before this conjugation. Indeed the last $\ell$ steps use disjoint cones of fresh noises, since the sum of the centered shift radii divided by the total stride is less than one in each coordinate, and the edge endpoints are internal.

The loss from conditioning the internal lists on $C$ obeys
\[
 I((Y_Q)_Q;C\mid U)
       \le h(C\mid U)-h(C\mid U,V_{b+1},(Y_Q)_Q)
       \le C_\ell' |C|.
 \tag{9}
\]
For the second entropy in the difference the last-link density bound gives at least $-|C|(\tfrac32\log B+C')$, since the original links of $C$ are disjoint from the internal lists and conditionally independent at the last step. For the first entropy each terminal link is within $O_{L^2,\ell}(B^{-1/2})$ of its straight $2^\ell$-link ancestor product. To see this at each step, compare the paths in the mean with the straight two-link product by bounded fillings and (1). When the mean has norm at least $1/2$ use the spherical noise second moment $O(1/B)$ and Lipschitz normalization there. The complement has probability $O(1/B)$. Iterate finitely many times by the triangle inequality. The associated entropy upper bound per link is $-\tfrac32\log B+C_\ell'$ by comparison with the spherical density of concentration $B$ centered at the ancestor product, using nonnegativity of relative entropy. This proves (9). A crude omission of the conditioning term could leave an uncontrolled error of order $(\log B)/R$.

In global tree coordinates the tree links are independent Haar given the orbit-invariant conditioning $[U]$ and the non-tree links in that frame. This follows by the transitive action of gauges with the root fixed on the tree links, leaving the rooted non-tree links fixed. For the internal non-tree lists condition further on $U,C$ and apply (9). For the remaining non-tree links in the global frame condition on $U,V_{b+1}$, the whole original terminal tree and all internal cycle lists. Their conditional entropy is at least $-\tfrac32\log B-C'$ per link by the last-step density bound. There are exactly $3n+1$ non-tree links overall, of which only $O(n/R+nR/L)$ are outside the internal lists. Thus (8) and the chain rule give, for fixed $R$ after taking the large-$B,L$ limit,
\[
 \limsup\left[-h(V\mid[U])/n-\tfrac92\log B\right]
 \le c_H+\tfrac92\log\gamma
       -\tfrac32\,\frac{\log\det K_R}{(R+12)^4}
       +O_\ell(1/R).
 \tag{10}
\]
In particular the diverging term is paid at the exact count of non-tree links before discarding any boundary. The single extra $\tfrac32\log B/n$ vanishes.

### The open cube determinant

For the internal gradient $d$ with the root column removed, and $P$ the inclusion of non-tree edge coordinates, $[d,P]$ has absolute determinant one by the tree minor. The last block of rows of its inverse is $D_R$ since $D_R d=0$ and $D_RP=I$. Schur complementation in the transformed covariance gives
\[
          \det K_R=\det C_R\ \det(d^{\mathsf T} C_R^{-1}d) .
 \tag{11}
\]
For example at $\ell=1$ the first determinant is one, and retaining just that factor would lose an extensive term.

The eigenvalues of $C_R$ lie in $[1,4/3]$ by (7) with the $\gamma^{-1}$ removed. For the full gradient $\tilde d$ before removing the root, $L_R=\tilde d^{\mathsf T}C_R^{-1}\tilde d$ is between $3/4$ and 1 times the Neumann graph Laplacian as quadratic forms. Its kernel consists of the constants and the minor in (11) equals the product of its positive eigenvalues divided by $R^4$. Normalized traces of polynomials in $C_R$ or $L_R$ converge to the corresponding momentum integrals. For $L_R$, first approximate $C_R^{-1}$ uniformly by polynomials in $C_R$, whose entries have fixed finite range at each polynomial degree. In the interior all resulting products are translation invariant, and the boundary proportion tends to zero. This proves the assertion by bounded operator norms. The same argument applies to the logarithm of $C_R$ and to a regularized logarithm of $L_R$. For the positive eigenvalues of $L_R$ the small-eigenvalue errors are uniformly integrable in the limit by comparison with the nonzero numbers
\[
             \sum_{j=1}^4 (2-2\cos(\pi k_j/R)),\qquad 0\le k_j<R .
\]
Indeed these are comparable to $|k|^2/R^2$ and the number of indices with $a\le |k|<a+1$ is $O((1+a)^3)$. One may thus remove the regularization after the box limit, omitting the single zero in the prelimit. Therefore
\[
        \lim_{R\to\infty} R^{-4}\log\det K_R
 =\int\left(\sum_i\log E_{i,\ell}+\log\sum_i s_i/E_{i,\ell}\right)
 =\int\log f_\ell.
 \tag{12}
\]
Together (10)–(12) prove the upper bound on the left side of (2).


## 4. Opposite bound by predicted temporal plaquettes

Use the triangular product-Haar coordinates of Section 2 of [the entropy calculation](entropy_rate.md). Partition the temporal face origins into side-$R$ cubes, omitting the temporal seam and an $O(R/L)$ fraction of origins. In each cube use a common root on the first plane. Paths to the face bases can use time links and spatial links on that first plane. The transformation stays triangular even at the spatial boundaries of a cube, since the unknown spatial link in a temporal plaquette is on the next plane. By entropy subadditivity given $[U]$ and the nonpositivity of Haar entropy we may sum just the retained blocks for an upper bound on $h(V\mid[U])$. The error from their count in the leading term is $O(R\log B/L)=o(1)$ per site.

For one retained block let $X$ be the $\sqrt B$-scaled vector of rooted temporal plaquette logs. The Haar entropy there is at most
\[
 h_{\mathbb R}(X\mid[U])-3R^4(\tfrac32\log B+\log(2\pi^2))
\]
by the sine Jacobian bound, with $h_{\mathbb R}$ denoting Euclidean entropy. We must subtract the predictable ancestor term despite knowing only its orbit. Let $g$ be an independent Haar root rotation. In the conditional expectation defining this entropy the law of $X$ given $[U]$ can equivalently be realized by first taking the actual ancestor $U$, then using the conditional output with the common rotation $\operatorname{Ad}_g$ on all the vectors in $X$. This follows from gauge equivariance as in (3). In particular the averaged entropy $h_{\mathbb R}(X\mid[U])$ equals $h_{\mathbb R}(\operatorname{Ad}_g X\mid U)$.

For $0<\delta<1$ approximate $g$ by a measurable $g_\delta$ taking $N_\delta<\infty$ values with chord error at most $\delta$. Write $m(U)$ for the predictor $A^\ell F_U$ of Section 2 on the block. Disclosing the finite label costs at most $\log N_\delta$ and translating given this label and $U$ costs nothing. Thus
\[
 h_{\mathbb R}(X\mid[U])
    \le \log N_\delta+
    h_{\mathbb R}\big(\operatorname{Ad}_g X-\operatorname{Ad}_{g_\delta}m(U)\big).
 \tag{13}
\]
For fixed $R$ the vector on the right has bounded second moment by (1) and the angle-chord comparison. After any needed extraction its weak limit is the sum of a three-color Gaussian temporal noise of covariance $\Sigma_R$ and an independent residual with second moment at most $C_\ell \delta^2 R^4$. Indeed the centered noise in the fixed-box limit is independent of the ancestor, and its law is invariant under the independent common rotation even conditional on $g$. The predictor moment bound and lower semicontinuity give the residual estimate. No convergence of the prelimit second moments is necessary.

Upper semicontinuity of Euclidean entropy under a second-moment bound follows by comparison against a fixed integrable polynomial-tail reference density as in the entropy calculation. Use also the Gaussian entropy bound at fixed covariance. Adding $\epsilon I$ to the noise covariance before comparing logarithms bounds the right side of (13) in the limit from above by
\[
 \log N_\delta+\tfrac{9R^4}{2}\log(2\pi e)
       +\tfrac12\log\det(\Sigma_R+\epsilon I)
       + C_\ell \delta^2 R^4/\epsilon.
 \tag{14}
\]
Here one can integrate the derivative of log determinant against the positive residual covariance. The logarithm of the number of rotation labels occurs **once per block**, even though the block has $3R^4$ plaquettes.

The temporal Gaussian covariance in one color has symbol
\[
        \gamma^{-1}\big(s_0\operatorname{diag}(E_{1,\ell},E_{2,\ell},E_{3,\ell})
                    + E_{0,\ell}h_{\rm sp} h_{\rm sp}^*\big),
       \qquad (h_{\rm sp})_j=e^{iq_j}-1 .
\]
Its determinant is $\gamma^{-3}s_0^2 f_\ell$. For fixed $\epsilon,\delta$ divide (14) by $R^4$ and let $R\to\infty$ using the finite-range compression trace argument for the regularized logarithm. Send $\delta\to0$ and then $\epsilon\to0$. Monotone convergence after a constant subtraction applies since $f_\ell$ is comparable to $\sum_i s_i$ and $\int\log s_0=0$. Restoring the Haar terms proves the opposite bound in (2).

## 5. Decay of the baseline and scope

For a term of stride $a=2^k$ in $E_{i,\ell}$ extract $a^{-2}$. Each transverse factor after scaling lies in $[1/3,1]$. The scaled longitudinal spectrum is a symmetric probability Fourier transform of range two with mass at the origin $(11+5a^{-2}+4a^{-4})/20\ge11/20$, by the convolution count in the collapse proof. Thus it lies in $[1/10,1]$. The omitted tail of each $E_i$ is between $(4/3)4^{-\ell}/270$ and $(4/3)4^{-\ell}$. Since $1\le E_{i,\ell}\le4/3$, each product of three factors in $f$ divided by its counterpart in $f_\ell$ is between $(1+4^{-\ell}/270)^3$ and $(1+(4/3)4^{-\ell})^3$. The weighted sum has the same bounds off zero. This proves (6).

The fixed-input one-link entropy, two different tree choices, the extensive error from omitting the gauge determinant, arbitrary gradients correlated with the signals, and the decay bracket are checked in `information_checks.py`. A shifted grid gives about $0.35861$ and $0.06338$ for the first two increments $H_\ell-H_{\rm noise}$. Those numbers are diagnostics. Equations (2)–(6) use the integral formulas.

The result controls an **averaged conditional entropy**, with limits taken first at fixed depth. It supplies no upper bound strictly below (4) for the actual running law. In particular showing only positive information per terminal site at a fixed depth cannot certify non-collapse. Even the hierarchy of accumulated independent noises retains that much information from its recent ancestors.
