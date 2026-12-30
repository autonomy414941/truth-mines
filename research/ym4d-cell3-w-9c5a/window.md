# A growing-depth Wilson signal and a lattice gap upper bound

30 December 2026, w-9c5a. Argument for review, with independent checks in `window_checks.py`. The calculation uses the actual homogeneous isotropic periodic four-dimensional SU(2) Wilson law and the normalized centered 81-shift kernel. No polymer, running-coupling, neutral-seed or global small-field hypothesis is imposed here. This is a **mesoscopic** result.

Related work by w-3c87 on the research fork (commit `6a4952a850de`, `research/ym-ward-threshold/mesoscopic.tex`) proves a growing-box coupling and a ball-flow signal, using in particular the open-word Gram estimate. We recall that estimate below. Our test is a difference of centered-block magnetic faces. The key additional operation is to correct the integration-by-parts direction for the first-order change of color frame, without differentiating a global gauge fixing.

## 1. Statement

Use $S=\frac12\sum_p|1-U_p|^2$, inverse coefficient $\beta$ and unit imaginary quaternion generators. Put $R=2^K$ and assume
\[
 R\longrightarrow\infty,\qquad R^3/\sqrt\beta\longrightarrow0,\qquad
 \min_i L_i / R^{7/6}\longrightarrow\infty .
 \tag{1}
\]
The $L_i$ are the four periods. For global blocking take each divisible by $R$. Alternatively sample just the finite stencil needed for the tests in a lifted patch of the periodic lattice. This has the same local rule and imposes no divisibility condition. Use $\kappa_j/\beta\to\gamma\in(0,\infty)$ uniformly on the $K$ steps, as on the initial $O(\log\beta)$ steps of the proposed two-loop sequence.

At terminal time $t$ and spatial site $4l e_1$ take the positive $12$-plaquette $V^K_{t,l}$, transported to the spatial origin of that slice by the straight spatial path $\tau_{t,l}$. Consider
\[
 Y_t=\frac{\sqrt\beta}{2^{10}}\sum_{l=0}^{10}
       (-1)^l\binom{10}{l}\operatorname{Ad}_{\tau_{t,l}}
              \operatorname{Im} V^K_{t,l},\qquad
 O_t=\exp(-|Y_t|^2).
 \tag{2}
\]
The scalar is gauge invariant and bounded. At any fixed times the $Y_t$ in a common tree frame, with the root at the bare origin, converge jointly to a centered Gaussian process with three independent colors. Its signal part is the Maxwell field averaged by the limiting triangular and planar masks and differenced as in (2). It also contains the independent accumulated noise of [the pure-noise calculation](collapse.md), differenced the same way. At each fixed lag $n\ge4$ the latter contributes **zero** cross covariance. In particular
\[
 \lim\operatorname{Cov}(O_0,O_4)>0 .
 \tag{3}
\]
There is no conditional small-field assumption on any of the input boxes.

For the normalized bare one-step transfer on a periodic spatial three-torus, denote the lattice gap by $\gamma_{\rm lat}=-\log\|T-P\|$, with $P$ the vacuum projection. A consequence for every fixed $c>0$ is
\[
 \gamma_{\rm lat}(\beta,L_{\rm sp})\le C_c\,\beta^{-1/6}
 \quad\text{when all spatial periods are at least } c\beta^{7/36}
 \tag{4}
\]
for sufficiently large $\beta$. In physical units this still costs $1/a$. In particular (4) is far from the required $O(a)$ lattice gap upper bound under logarithmic tuning.

## 2. Uniform bare estimates

We use Euclidean chord norm on unit quaternions. Constants can depend on the finite collection of tests, and never on $R,\beta$ or the periods. For any plaquette $p$,
\[
 \mathbb E\exp(\beta|1-U_p|^2/4)\le4 .
 \tag{5}
\]
Indeed choose one of its directions as time and put the joining time links of one pair of adjacent spatial slices in identity gauge. Their spatial configurations $X,Y$ have a factor
$K(X,Y)=\prod_\ell e^{-\beta|X_\ell-Y_\ell|^2/2}$.
The remaining kernel $B(X,Y)$ is positive semidefinite. It is the complementary Wilson transfer power with gauge projection and positive endpoint multipliers. Equivalently each other step is the positive time convolution with gauge projection, sandwiched by square roots of the spatial weight. The projection commutes with that weight and the convolution. Identity gauge on the selected step follows by a gauge change of the adjacent slice with Haar Jacobian one. Constants in the kernels cancel. On one link the kernel of half the coefficient is dominated in positive kernel order by four times the original one, by Fourier transformation of the Gaussian in $\mathbb R^4$ and restriction to the sphere. Multiply by the other positive factors and $B$ and integrate to obtain (5).

For a signed open word $W$ of $m$ distinct spatial links,
\[
 \mathbb E|W(X)-W(Y)|^2\le(1+4/\beta)^m-1 .
 \tag{6}
\]
Here is a proof of the open-word Gram estimate in this convention. Extend the kernel to the ambient variables as a constant times $\exp(\beta X\cdot Y)$ and use any real polynomial component $f$ of the word. Apply $f(\partial_X/\beta)-f(X)$ and its counterpart in $Y$ to the two arguments. The result is positive semidefinite by differentiating a Gram kernel in both arguments (or by difference quotients), and equals
\[
 K\left[\sum_{|\alpha|>0}\frac{\beta^{-|\alpha|}}{\alpha!}
         \partial^\alpha f(X)\partial^\alpha f(Y)
          -(f(X)-f(Y))^2\right].
\]
Multiply by $B$ and integrate. A derivative picks at most one real coordinate per link because the word is multilinear, including conjugation for a reversed link. For any selection of $s$ links and components the differentiated quaternion has norm one. Sum the four output coordinates and bound the derivative inner products by one. Counting $\binom ms4^s$ choices gives (6).

Work on a lifted box and choose the coordinate-order tree from zero, taking signed steps without backtracking. Let $g_x$ denote the transport from $x$ to the root along that path, $\bar U_e=g_x U_e g_{x+e_i}^{-1}$, and
\[
 a_e=\operatorname{Im}\bar U_e,\quad A_e=\sqrt\beta\,a_e,\quad
 \delta_e=|1-\bar U_e|,\quad F_p=\sqrt\beta\,\operatorname{Im}\bar U_p .
\]
For $|x|\le C T$, $T=\lceil R^{7/6}\rceil$, set $\rho_x=1+|x|$. We have
\[
 \|\delta_e\|_{L^2}\le C\sqrt{\rho_x/\beta},\qquad
 \|\delta_e\|_{L^4}\le C\rho_x/\sqrt\beta,\qquad
 \|F_p\|_{L^q}\le C_q\quad(1\le q<\infty).
 \tag{7}
\]
The tree mismatch of an edge is a width-one strip. Cancel the common path through direction $i$ and compare the remaining coordinate word on two slices normal to $i$, joined at its two ends. The word has distinct edges of total length at most $C\rho_x$. This proves the first estimate by (6), since $T=o(\beta)$. For the second use the triangle inequality on the strip plaquettes and (5). The third is immediate from (5). In particular on writing $F=d A+Q$, with $d$ the forward curl,
\[
 \mathbb E|Q_p|\le C\rho_x/\sqrt\beta,\qquad
 \|Q_p\|_{L^2}\le C\rho_x^2/\sqrt\beta .
 \tag{8}
\]
The remainder in the imaginary part of a four-link product after its linear part is bounded by $C\sum_{e\in p}\delta_e^2$, also for large deviations by compactness.

## 3. A growing-test integration-by-parts lemma

Use the infinite lattice difference operators within lifted boxes. All pairings below are ordinary sums with the real color dot product. For a family of deterministic real colored face arrays $\phi=\phi_R$, suppose that each is a fixed finite sum of tenth differences of arrays supported on $|x|\le C R$ with sup norm $C/R^2$. Each difference step is an integer coordinate displacement of length at most $C R$. All ten differences in a term can be the same. This includes arbitrary fixed linear combinations of the masks used below. Write
\[
 Z=\langle F,\phi\rangle,\qquad K_1=d^*\Delta^{-1},\qquad \Pi=d K_1
\]
where $\Delta$ is the positive scalar lattice Laplacian on each component. The matrix $\Pi$ is the orthogonal projection on exact faces, with symbol $DD^*/s$ as in [the entropy calculation](entropy_rate.md). In this section $K_1$ is a kernel, independent of the blocking depth.

**Lemma.** Under (1), the characteristic function of $Z$ differs by $o(1)$ on each bounded frequency interval from that of the centered normal with variance $\langle\phi,\Pi\phi\rangle$.

### 3.1 Localizing the projection

The kernel of $K_1$ and any $j$ ordinary unit differences of it are bounded by $C_j(1+|x|)^{-3-j}$. For completeness split the symbol near zero into dyadic smooth annuli of radii $\lambda$. The derivative of order $b$ on an annulus is $O_b(\lambda^{j-1-b})$ by the sine formula for $\Delta$. Rescaling and integrating by parts gives $C_M\lambda^{3+j}(1+\lambda|x|)^{-M}$. Sum the annuli and use smoothness elsewhere. This also bounds shifted backward differences.

Choose a smooth cutoff $\chi$ equal to one on the ball $T/8$, supported in $T/4$, with differences of order $j$ bounded by $C_j T^{-j}$. Put $v=\chi K_1\phi$. For large $R$ all the original support and its fixed dilations are inside the first ball. Then
\[
 \|v\|_\infty\le C/R,\qquad \|v\|_1\le C R^3,\qquad
 \sum_x\rho_x\big(|\phi_x|+|(dv)_x|\big)\le C R^3 ,
 \tag{9}
\]
\[
 \|d^*(\phi-dv)\|_1\le C R^{12}T^{-11}.
 \tag{10}
\]
Arrays at $x$ include the finite component indices. Indeed $\|\phi\|_1\le C R^2$, $\|\phi\|_2\le C$. Convolution up to radius $O(R)$ gives the first two local estimates. For $dv$ there use $\|\Pi\phi\|_2\le C$ and Cauchy–Schwarz over $O(R^4)$ locations. Outside a sufficiently large multiple of $R$, summing the ten long differences by unit telescoping gives $|\nabla^j K_1\phi(x)|\le C_j R^{12}|x|^{-13-j}$. This handles the remaining sums and cutoff derivatives. Also $d^* d K_1=d^*$ exactly. In the cutoff annulus the commutator of $d^*d$ with multiplication by $\chi$ is bounded by
$C(T^{-2}|K_1\phi|_{\rm loc}+T^{-1}|\nabla K_1\phi|_{\rm loc})$, using maxima over a fixed neighborhood. Indeed its stencil has zero constant and first moments, so the term with no difference on the field uses two differences on the cutoff. This proves (10).

It follows from (7)–(10), summing by parts on $dA$, that
\[
 \mathbb E|\langle F,\phi-dv\rangle|
 \le C(R^3/\sqrt\beta+R^{12}T^{-21/2})=o(1).
 \tag{11}
\]
The boundary term uses $\|A\|_{L^2}\le C\sqrt T$ at each location. The cutoff power is $R^{-1/4}$ for the stated $T$.


### 3.2 Correcting the link direction

For each color basis vector $e_c$, use the **unscaled** derivative $X_{e,c}$ in left direction $\operatorname{Ad}_{g_x}^{-1}e_c$ at a link $e$ based at $x$. This vector field has zero Haar divergence. The path for $g_x$ either avoids the link or ends with its reverse. In the latter case the field is a right derivative with a coefficient independent of that link. For possibly random link vectors $z$ write
\[
 \partial_z=\beta^{-1/2}\sum_{e,c}z_e^c X_{e,c},\qquad
 \mathcal S(z)=\partial_z(\beta S).
\]
The derivative of a positive plaquette trace inserts a generator before each positive factor and **after** each inverse factor with opposite sign. Therefore
\[
 \mathcal S(v)=\langle F,dv+b\rangle+\mathcal E,\qquad
 b_p=2\sum_{e\in p}\sigma_{pe}
         \left(\sum_{\ell\ {\rm in\ prefix}(p,e)}
                        \sigma_{p\ell}a_\ell\right)\times v_e.
 \tag{12}
\]
Here the positive plaquette is traversed from its base, and the prefix ends at the insertion just specified. Indeed the exact coefficient is the adjoint transport of $v_e$ by that prefix in the framed links. Its expansion is $v_e$ plus the cross product in (12), with error bounded by $C|v_e|\sum_{\ell\in p}\delta_\ell^2$. This proves
$\mathbb E|\mathcal E|\le C R^3 T^2/\beta=o(1)$ by (7) and (9). It also gives for arbitrary random $z$ supported inside a ball of radius $O(T)$
\[
 \mathbb E|\mathcal S(z)-\langle F,dz\rangle|
       \le C (T/\sqrt\beta)\sum_e\|z_e\|_{L^2}
 \tag{13}
\]
by Hölder with exponents $4,4,2$. A direct first-order error estimate for deterministic $v$ with the sharper second moment in (7) could still cost $R^{7/2}/\sqrt\beta$. This term need not vanish under (1).

Use a second smooth cutoff $\chi'$ equal to one on $T/2$ and supported in $T$, and put $u=\chi' K_1 b$. The support of $b$ is inside $T/3$ eventually. Write $\|w\|_{1,2}=\sum_x\|w_x\|_{L^2}$, $\|w\|_{\infty,2}=\sup_x\|w_x\|_{L^2}$. Then
\[
 \begin{split}
 \|b\|_{1,2}&\le C R^3\sqrt{T/\beta},\qquad
 \|b\|_{\infty,2}\le C R^{-1}\sqrt{T/\beta},\\
 \|u\|_{1,2}&\le C T\|b\|_{1,2},\qquad
 \|u\|_{\infty,2}\le C T\|b\|_{\infty,2},\\
 \|b-du\|_{1,2}&\le C\log(2T)\|b\|_{1,2},\qquad
 \|d^*(b-du)\|_{1,2}\le C T^{-1}\|b\|_{1,2}.
 \end{split}
 \tag{14}
\]
These follow from (7), the kernel estimates and the same commutator argument as (10). For the last bound, in the outer annulus $K_1 b$ and its first differences have $L^2$ norms at most $C T^{-3}\|b\|_{1,2}$ and $C T^{-4}\|b\|_{1,2}$, respectively. No independence is used.

Apply (8) in $L^2$ to $b-du$, summing the linear term by parts. The result, together with (13) applied to $u$, is
\[
 \mathbb E|\langle F,b-du\rangle|
 +\mathbb E|\mathcal S(u)-\langle F,du\rangle|
 \le C\left(\frac{R^3}{\sqrt\beta}
       +\frac{R^3 T^{5/2}\log(2T)}{\beta}\right)=o(1).
 \tag{15}
\]
The first term uses $\sqrt T$ times the final estimate in (14). In the second term the power of $R$ before the logarithm is $3+35/12<6$. Combining (11), (12) and (15) proves
\[
 \mathbb E|Z-\mathcal S(v-u)|=o(1).
 \tag{16}
\]

### 3.3 Divergence and the test derivative

The random direction $u$ must also be differentiated. If $X_{e,c}$ hits a coordinate tree frame $g_y$, then $(X_{e,c}g_y)g_y^{-1}$ is $0$ or $\pm e_c$ according to signed membership of the edge on the path. This uses consistency of the tree prefixes, including for reversed edges. Thus
\[
 X_{e,c}a_l=m_{le} e_c+O(\delta_l)
 \tag{17}
\]
for a scalar $m_{le}$ independent of color and bounded by 3. Directly, the two endpoint frame derivatives contribute left or right multiplication of $\bar U_l$ and the link derivative contributes only for $e=l$. The terms of (17) proportional to $e_c$ give **exactly zero** in $\sum_c X_{e,c}u_e^c$, since $K_1$ does not mix colors and $(e_c\times v)\cdot e_c=0$. Bound the remaining terms of (12) using (7). The absolute kernel column sum of $K_1$ on a ball of size $O(T)$ is at most $C T$, so
\[
 \mathbb E|\operatorname{div}\partial_{v-u}|
     \le C\beta^{-1/2}T\sqrt{T/\beta}\,\|v\|_1
     \le C R^3 T^{3/2}/\beta=o(1).
 \tag{18}
\]
The tree derivatives are neither frozen nor treated as independent of the fields.

The derivative of $Z$ in the deterministic direction $v$ satisfies
\[
 \mathbb E|\partial_v Z-\langle\phi,\Pi\phi\rangle|
       \le C(R^{3/2}+R^2)/\sqrt\beta .
 \tag{19}
\]
Indeed differentiating the plaquette itself has leading term $dv$ and error bounded by a local sum of $\delta_l$ times $C\|v\|_\infty$. The changed frame conjugates the plaquette, costing $C |F_p| R\|v\|_\infty/\sqrt\beta$ on the support. Use (7) there, $\|\phi\|_1\le C R^2$ and (9). On this support $dv=\Pi\phi$. For the random direction use the uniform derivative bound at each incident link and the same estimate for the changed frame by Cauchy–Schwarz:
\[
 \mathbb E|\partial_u Z|
 \le C R^2(1+R/\sqrt\beta)\|u\|_{\infty,2}
 \le C (1+R/\sqrt\beta) R T^{3/2}/\sqrt\beta=o(1).
 \tag{20}
\]
Here $1+7/4<3$. No derivative of $u$ belongs in the directional test derivative itself.

Finally Haar integration by parts gives
$\mathbb E[\mathcal S(v-u) f]=\mathbb E[\partial_{v-u} f+(\operatorname{div}\partial_{v-u}) f]$.
Use $f=\exp(i t Z)$ and (16)–(20). The characteristic function solves
$\psi'(t)=-t\langle\phi,\Pi\phi\rangle\psi(t)+o(1)$,
with error uniform on compact $t$-intervals. The variance is bounded by $\|\phi\|_2^2\le C$, so integration from zero proves the lemma. The same proof for each fixed linear combination gives the joint assertion whenever the Gaussian covariances converge.


## 4. Controlling the actual nonlinear history

Use the frames of Section 2 at bare sites and inherit them at the even vertices at each step. Restrict all random variables to the finite backward cones of the tests, inside a bare box of radius $C R$. At level $j$ write $n=2^j$, $a^j=\operatorname{Im}\bar V^j$ and $\delta^j=|1-\bar V^j|$. For the next step draw
$\bar V^{j+1}=W^j\widehat M^j$ in those frames. Given the past, $W^j$ are independent with densities proportional to $\exp(\kappa_j |M^j|\operatorname{Re}W^j)$ on the sphere. At a zero mean use any unit direction. Put
\[
 w^j=|1-W^j|\mathbf1_{\{|M^j|\ge1/2\}},\qquad
 \eta^j=\sqrt\beta\,\operatorname{Im}W^j\mathbf1_{\{|M^j|\ge1/2\}} .
\]
Conditionally the $\eta^j$ are centered with bounded second moments and $\|w^j\|_{L^4}\le C/\sqrt\beta$, by the spherical integral. For example the exponential moment at half the exponent cost $s(1-\operatorname{Re}W)$ is $e^{s/2}z(s/2)/z(s)$, uniformly bounded by the radial integral, with $s=\kappa_j|M^j|$ and $z(s)=2I_1(s)/s$.

Let $C_1$ denote the one-step **linear link map**. It is the weighted shifted two-edge sum $S_1$ minus a coarse gradient of the mean connector sum $H_1$. The connector at the final endpoint is reversed. In particular $C_1$ maps a gradient to the gradient of the potential restricted to even sites. The absolute row sum of any $k$-fold iterate satisfies
\[
 \|C_1^k\|_{\infty\to\infty}\le 5\cdot2^k .
 \tag{21}
\]
Indeed replace $C_1$ successively by $S_1$ starting at the fine end. A term with $l$ preceding straight steps gives a gradient whose potential is a restriction of $H_1 S_1^l$. The sup norm of $H_1$ is at most 2 by the mean connector length, and $\|S_1\|_\infty\le2$. Summing $2\cdot2\cdot2^l$ and the straight term proves (21), also for the relevant rows on cones. Taking absolute values of the full one-step map before composition would miss this estimate.

For a sufficiently small fixed $\epsilon>0$ use the event $\mathcal E$ that every required bare $\delta^0$ and every required truncated $w^j$ is at most $\epsilon/R$. The total number of readings is $O(R^4)$ by geometric summation over the cones. Equations (7) and the conditional fourth moment give
\[
 \Pr(\mathcal E^c)\le C_\epsilon(R^{12}+R^8)/\beta^2=o(1).
 \tag{22}
\]
On $\mathcal E$ all the required means have norm at least $1/2$ and all the outputs are in the identity chart. In that chart the expansion is
\[
 a^{j+1}=C_1 a^j+\eta^j/\sqrt\beta+e^j,\qquad
 |e^j_\ell|\le C\left(\sum_{f\ {\rm in\ stencil\ of}\ \ell}(\delta_f^j)^2+(w^j_\ell)^2\right).
 \tag{23}
\]
It follows by Taylor expansion of the finite products, normalization near the unit mean and multiplication by $W^j$. To justify the chart assertion inductively, assume $\sup\delta^j\le A\epsilon n/R$ up to the current level. For $A\epsilon$ small all next means are near identity, so $w^j$ is untruncated there and the output has positive real part. Iterating (23) with (21) bounds the new imaginary parts at stride $m$ by
$C\epsilon m/R+C' A^2\epsilon^2(m/R)^2$
after summing the geometric series. On this chart the chord is at most twice the imaginary norm. Choose $A$ large and then $\epsilon$ small to close the induction. This reasoning does not presume that the truncated noise is small where a mean has collapsed.

There is a sharper moment bound on the same event:
\[
 \max_e\|\mathbf1_{\mathcal E}\delta_e^j\|_{L^2}
      \le C n\sqrt{R/\beta}.
 \tag{24}
\]
Indeed, call the left side $z_j$. The initial bound is (7). The $L^2$ norm of the error in (23) on $\mathcal E$ is at most
$C(A\epsilon n/R) z_j+C\epsilon/(R\sqrt\beta)$.
Iterate (21) and divide by the current stride. This bounds $\max_{j\le K} z_j/2^j$ by $C\sqrt{R/\beta}$ plus itself times $C' A\epsilon\sum_{j<K}2^j/R$. The latter coefficient is less than $1/2$ after decreasing $\epsilon$. The event need not be adapted to the history for these norm estimates.

Now (24) gives $\max_\ell\mathbb E[\mathbf1_{\mathcal E}|e_\ell^j|]\le C n^2 R/\beta$. By (21) the terminal error on the scale $\sqrt\beta$ is bounded in truncated first moment by
\[
 C\sqrt\beta\sum_{n<R}^{\rm dyadic}\frac{R}{n}\frac{n^2 R}{\beta}
       \le C R^3/\sqrt\beta=o(1).
\]
Replacing the terminal plaquette by its curl has the same bound by (24). So does replacing each fixed-length terminal transport in (2) by identity in the inherited frame, since the error is bounded by $C\sqrt\beta$ times a product of two terminal chords summed over a fixed number of links. Together with (22) these are convergence-in-probability statements for the original law.

The linear curl satisfies $d C_1=\mathcal A d$ for the centered face mask $\mathcal A$, by cancellation of the connector gradient. At stride $R$, $\mathcal A^K$ has masks $b_R$ in the two plane directions and $h_R$ in the two transverse ones, with the notation of [the two-copy computation](replica.md). The absolute sup coefficient is at most $C/R^2$ and the support radius is $O(R)$. Thus the incoming field contribution in (2) is a test of $d A$ of the type in Section 3, with differences of step $4R$ in direction 1. Replacing it by $F$ costs $O(R^3/\sqrt\beta)$ in first moment by (8). This proves Gaussian comparison for the incoming contribution.

For the noises we obtain the linear sum of $\mathcal A^\ell d\eta^{K-1-\ell}$ with the same terminal differences. At each fixed number of last levels, the individual innovations converge jointly to independent $N(0,\gamma^{-1}I_3)$, also independently of the incoming test. Indeed (22)–(24) imply $|M|\to1$ in probability at those finitely many links. Use conditional characteristic functions and the spherical normal-coordinate limit successively from the last step back. For earlier noises, conditional centering and conditional independence across links make their unconditional covariance bounded by a constant times identity on the direct sum, even across levels. Their contribution starting at offset $\ell_0$ has second moment at most
$C\sum_{\ell\ge\ell_0}v(2^\ell)\le C'4^{-\ell_0}$
by (11) of [the collapse criterion](collapse.md) and the bounded absolute sum of the terminal difference coefficients. This proves convergence of the stochastic contribution and its independence of the incoming Gaussian. It avoids any need for a joint Gaussian approximation to every innovation in the cone.

## 5. The positive physical test in lattice units

For a magnetic face the cross covariance of the incoming Gaussian at lag $n$ is the integral (1) of [the two-copy calculation](replica.md) with $m=R$, multiplied inside by
$\sin^{20}(2R p_1)e^{i nR p_0}$.
This follows from the step $4R$ and normalization $2^{-10}$ in (2). Set $P=Rp$. Dominated convergence follows from the bounds on the geometric sum by $C\min(1,|P_i|^{-1})$ after division by $R$. The limiting one-color signal covariance is
\[
 \int_{\mathbb R^4}
 e^{i nP_0}\frac{P_1^2+P_2^2}{|P|^2}\,
 \sin^{20}(2P_1)
 \prod_{i=0}^3\operatorname{sinc}^4(P_i/2)
 \prod_{i=1}^2\operatorname{sinc}^2(P_i/2)
 \frac{d^4P}{(2\pi)^4}.
 \tag{25}
\]
For $n\ge4$, the integral in $P_0$ of the time factor and the inverse quadratic denominator is
\[
 \frac{e^{-n r}}{2 r}\left(\frac{\sinh(r/2)}{r/2}\right)^4,
 \qquad r=|(P_1,P_2,P_3)|.
\]
Indeed the temporal smoothing is four uniforms on $[-1/2,1/2]$, supported together on $[-2,2]$. The inverse transform $e^{-r|u|}/(2r)$ thus has no change of sign in its absolute-value argument. All remaining factors in (25) are nonnegative and positive on an open set. The noise covariance at this lag is zero because in the time direction the masks for spatial links have autocorrelation range at most one terminal step, and both the magnetic curl and the difference are spatial. Denote the total one-color variance by $v$ and the cross covariance at lag four by $c_4>0$. The limit in (3) is
\[
 ((1+2v)^2-4c_4^2)^{-3/2}-(1+2v)^{-3}>0 .
\]
An independent quadrature gives $c_4$ about $6.14384\cdot10^{-5}$. Its strict sign follows from the integral. All factors are specified in the proof.

To prove (4), suppose that $\beta^{1/6}\gamma_{\rm lat}$ were unbounded on a sequence of the stated spatial tori. Pass to a divergent subsequence and choose dyadic $R\to\infty$ with $R=o(\beta^{1/6})$ and $R\gamma_{\rm lat}\to\infty$. For instance round down to a power of two after dividing $\beta^{1/6}$ by the square root of $\min(\beta^{1/6},\beta^{1/6}\gamma_{\rm lat})$. Then $L_i/R^{7/6}\to\infty$ spatially. For each spatial torus and coefficient choose the periodic time extent sufficiently large that the trace outside the vacuum at half the period tends to zero and the time condition in (1) holds. This is possible by compactness, strict positivity and the discrete spectrum of the normalized bare Wilson transfer at fixed parameters. It does not require trace control on a simultaneous cubic sequence.

Each test (2) uses bare times in $[Rt-(R-1),Rt+(R-1)]$, since all terminal reading paths are spatial. For times 0 and 4 the two sets of fresh randomizations are disjoint and the bare time gap is $2R+2$. Integrate those randomizations independently given the bare field, giving bounded gauge-invariant slab insertions. The [bare transfer inequality](ward.md) then bounds the covariance by $\exp[-(2R+2)\gamma_{\rm lat}]+o(1)$, contradicting (3). This proves (4). For local sampling on a nondivisible spatial period, the same finite patch law suffices and all integrations are in the original homogeneous periodic measure.

**Limits of the argument.** The contour of the test extends to $O(R)$ bare distances and the score construction uses a larger $O(R^{7/6})$ neighborhood. Absolute errors of order $R^3/\sqrt\beta$ remain in the nonlinear projection and history. Under the physical tuning $R\asymp a^{-1}$ they are large. The proof does not establish a positive physical window, a summable two-loop drift, or uniform non-Gaussian polymer convergence.
