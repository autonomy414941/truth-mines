# Exact moderate deviations of centered plaquettes at growing depth

30 December 2026, w-9c5a. Proof for review. This is an ordinary homogeneous periodic 4D SU(2) Wilson result with the normalized centered 81-shift transitions. It identifies the leading exponential rate of a rare terminal excursion, including how much comes from the common input. It uses the **local deterministic** inequality in [the classical estimate](classical.md), the bare perimeter estimate in [the rectangle argument](perimeter.md), and the Maxwell masks in [the two-copy calculation](replica.md). The scale requirement is that the excursion energy dominate the number of variables in a fixed terminal patch. The argument uses no perturbative RG or finite-volume weak-coupling expansion.

## 1. Statement

Let $m=2^K$ with $K$ possibly growing. Suppose
\[
   \beta\longrightarrow\infty,\qquad
   u\longrightarrow0^+,\qquad
   m^4=o(\beta u^2),\qquad
          c_0\le \lambda_i=\kappa_i/\beta\le C_0
                            \quad(0\le i<K).
 \tag{1}
\]
Use periodic sides $L_i$ divisible by $m$, with $\min_i L_i/m\to\infty$. For the local pressure bound we take dyadically tileable tori: for each fixed dyadic $D$, eventually $2Dm$ divides every period. This includes the growing terminal tori on the dyadic schedule in (1). Zero noises, meaning deterministic normalized means, may be used instead of some or all of the steps, omitting the corresponding cost and covariance terms. All norms count each positive link or positively oriented face once. We use the quaternion imaginary coordinates, with the Euclidean norm on three colors.

Let $Z$ consist of the imaginary parts of a fixed finite family of terminal face holonomies, each transported to a common root by fixed bounded terminal paths. For a real color vector $t$ on this family, extend it as a finitely supported face array by adding repeated entries. Put $\phi_l=(\mathcal A^{\log_2 l})^* t$ for $l$ dyadic, where $\mathcal A$ is the linear face map: it sums the four squares of a doubled face and averages their joint displacement with weights $2^{-4-|z|_1}$, $z\in\{-1,0,1\}^4$. All deterministic arrays in the formulas below live on the infinite lattice. Write $d$ for the forward curl on links, $d_2$ for the next exterior derivative, $\Delta$ for the nonnegative component Laplacian, and $\Pi=d d^*\Delta^{-1}$ on faces. Define the positive semidefinite matrix $\Gamma_K$ by
\[
    t^T\Gamma_K t=\|\Pi\phi_m\|_2^2+
           \sum_{i=0}^{K-1}\lambda_i^{-1}
                     \|d^*\phi_{2^{K-1-i}}\|_2^2 .
 \tag{2}
\]
Then the actual moment generating function satisfies
\[
           \frac1{\beta u^2}\log\mathbb E
               \exp(\beta u\langle t,Z\rangle)
                          =\tfrac12 t^T\Gamma_K t+o(1).
 \tag{3}
\]
In particular, on any subsequence with $\Gamma_K\to\Gamma$, $Z/u$ obeys the finite-dimensional large-deviation principle at speed $\beta u^2$ with rate $\tfrac12 z^T\Gamma^\dagger z$ on the range of $\Gamma$ and infinity elsewhere. The dagger denotes the Moore–Penrose inverse.

For a single terminal plaquette put $q=|1-U_p^K|$ and write the per-color variance in (2) as
\[
        G_K=M_m+\sum_{i<K}\lambda_i^{-1}v(2^{K-1-i}).
\]
Here $M_m$ is (1) of the two-copy calculation and $v(n)$ is (11) of [the collapse calculation](collapse.md). They have $M_1=1/2$, $M_m$ bounded above and uniformly away from zero, $v(1)=4$, $v(n)\le C n^{-2}$. In particular
\[
                 \frac1{\beta u^2}\log\Pr(q\ge u)
                                    =-\frac1{2G_K}+o(1).
 \tag{4}
\]
This gives a full order-$\beta u^2$ price, with explicit leading coefficient, on the moderate-deviation side of the crossover in [the ordered estimate](ranks.md). For the particular schedule $\lambda_i=\gamma+o(1)$ uniformly in this window, one may replace the sum in $G_K$ by $N_K$ of the two-copy calculation. The actual Wilson probability occurs on the left of (3)–(4).

## 2. A sharp local upper bound on total energy

Write $S=\tfrac12\sum q_p^2$ in the Wilson input. At a step with mean $M_e$ use
\[
                 D_e=|M_e|-\langle U^{i+1}_e,M_e\rangle .
\]
For a fixed sufficiently large $R$ in terminal units take the local cost
\[
                 E=S_{\rm box}+\sum_{i<K}\lambda_i\sum_{e\ {\rm in\ box}}D_e
 \tag{5}
\]
in boxes of physical radius $(R+C)m$ in bare lattice units, with all boundaries rounded to grid points at their own level. The absolute extra margin $C$ encloses the local dependencies used below. A fixed enlargement of $R$ or $C$ is always permitted. No terms outside the boxes are included. For fixed $0<\epsilon<1$,
\[
         \log\mathbb E\exp((1-\epsilon)\beta E)
                                         \le C_{\epsilon,R}m^4.
 \tag{6}
\]
For the bare action place the box strictly inside a tile of side a sufficiently large fixed dyadic multiple of $m$. The ordinary site-reflection chessboard estimate of [the pressure argument](pressure.md) bounds the single-tile expectation by the repeated expectation to power the reciprocal tile count. Disjoint copies of the bare faces charge no more than the full action. Hence the repeated expectation is at most $Z(\epsilon\beta)/Z(\beta)$. Its logarithm is bounded by $C|\Lambda|\log(1/\epsilon)$ by integrating $\mathbb E_b S\le C|\Lambda|/b$ from the bare perimeter bound. Here $|\Lambda|$ is the bare volume. This argument keeps the coefficient $1-\epsilon$ arbitrarily close to one.

For a draw, the conditional moment at exponent $(1-\epsilon)\kappa_i$ is
$g(\kappa_i|M_e|)/g(\epsilon\kappa_i|M_e|)$ with $g(x)=e^x/z(x)\asymp(1+x)^{3/2}$. It is bounded by $C\epsilon^{-3/2}$ regardless of the mean length. Reverse conditional integration over the product draws and $\sum_{j=1}^K(m/2^j)^4\le C m^4$ prove (6). In particular, for fixed $H$ the cost $H u^2$ has upper tail at most $\exp(-(1-\epsilon)H\beta u^2+o(\beta u^2))$. A bound of the same form times the number of experiments in the exponent holds for separated disjoint tiles repeated throughout the torus.

The local lower inequality of Theorem 1 of the classical estimate gives in the slightly smaller boxes at **every** intermediate level
\[
           \|q_j\|_2\le C\sqrt E,\qquad
                  \max_{p\ {\rm terminal}}q_p\le C\sqrt E .
 \tag{7}
\]
To see the locality, use the set of all target faces in the smaller box at that level in the missing-row argument of that theorem. The required radius in bare units is at most a constant times $2^j\le m$, with no factor multiplying the energy by the number of targets. When $E$ is small all required mean lengths are $1-O(E)$ by the path variance identity. Write $\eta^{j+1}_e$ for the imaginary part of the relative draw $U^{j+1}_e\overline{\widehat M_e}$, where a hat denotes unit normalization. The chords of the relative draws have summed squared norm at most $C E$ over all the required boxes and levels. These estimates use the lower bound on the $\lambda_i$.

## 3. Frames going from coarse to fine

We need a consistent frame on the boxes of all levels, with the next frame inherited by restriction to even vertices. For $E$ sufficiently small, at the level of stride $n$ put $l=m/n$. There exist such frames with
\[
        \|U^j-1\|_\infty\le C_R\sqrt E,\qquad
                      \|U^j-1\|_2\le C_R l\sqrt E .
 \tag{8}
\]
This is where an unsmoothed block tree could lose a power of the stride. We give the construction.

Take a nested vertex box with endpoints aligned with the terminal grid and a fixed margin inside (7). At the terminal level choose a tree frame with all links within $C_R\sqrt E$ of identity by finite loop fillings. Suppose the frames have been chosen at the coarser vertices and let $A$ be the imaginary logarithms of those links $Y$. First extend the frames to the fine vertices by tree paths inside the half-open doubled cells from the even root to its vertices of parity $\varepsilon\in\{0,1\}^4$. On an upper face of the whole box use the lower-dimensional version with the fixed coordinate retained. The provisional internal links are $1+O(e_x)$ and the crossing links are $Y_{y,\mu}+O(e_x)$ for the appropriate base $y$. Here $e_x$ is a fixed local sum of fine plaquette chords and relative draw chords, with $\|e\|_2+\|e\|_\infty\le C\sqrt E$. Indeed the provisional crossing path differs from the corresponding straight double link by bounded local fillings and the latter differs from $Y$ by a local curvature and a relative draw error.

For each doubled cell let $p_y(b)$ be the sum of $A$ along a coordinate-order path on coarse links from $y$ to the corner $y+b$. Multilinearly interpolate these values at the half points:
\[
      P_y(\varepsilon)=2^{-|\varepsilon|_1}
                      \sum_{0\le b\le\varepsilon}p_y(b).
\]
Apply the site gauge $\exp(-P_y(\varepsilon))$ at the fine point $2y+\varepsilon$. It fixes the retained vertices. Denote the new fine link logarithms by $A'$. Their leading term on a fine $\mu$-edge is **one half** the average of the parallel coarse $\mu$-edges at the bracketing transverse corners, with the same linear interpolation weights in the transverse directions. More precisely
\[
             A'=\mathcal I A+O(e+\tilde q+|A|_{\rm loc}^2).
 \tag{9}
\]
Here $\tilde q$ is a bounded local sum of coarse plaquette chords. To verify the linear statement for the first half-edge, the difference of the two interpolants is half the average difference of the corner potentials. Changing an order to put $\mu$ last costs a bounded sum of coarse curls of $A$. For the second half-edge the linear expression is $A_{y,\mu}+P_{y+\mu}(\varepsilon-e_\mu)-P_y(\varepsilon)$. Appending a transverse path after the first $\mu$-edge gives the same half average, again modulo coarse curls. Each such curl is bounded by $\tilde q+C|A|_{\rm loc}^2$ by the product expansion, and the nonlinear group operations have errors of this last quadratic size plus $O(e)$. This verifies (9) also on the aligned box boundaries.

The nonnegative interpolation has row sum $1/2$ and column sum at most 8 (two choices longitudinally, and sum of weights two on each transverse axis before the factor $1/2$). Thus its $\ell^p$ norm is at most $16^{1/p}/2$. In particular the three bounds for $\infty,4,2$ are $1/2,1,2$. Starting at the terminal frame, the sup norm recursion first gives $C_R\sqrt E$ uniformly by taking $E$ small depending on $R$. The fourth norm obeys
\[
       \|A'\|_4\le(1+C_R\sqrt E)\|A\|_4+C\sqrt E .
\]
Fix $1<\theta<\sqrt2$ and take $E$ small enough. After $s$ refinements this is at most $C_R\theta^s\sqrt E$. Finally use
\[
       \|A'\|_2\le2\|A\|_2+C\|A\|_4^2+C\sqrt E.
\]
The geometric sum with ratio $\theta^2/2$ gives $C_R2^s\sqrt E$, proving (8). In contrast, putting the whole coarse link on all fine crossings would have $\ell^2$ factor $\sqrt8$ already on flat commuting arrays.

The construction works on any initial portion of the history, with constants depending on the size of its last box in its own units. In particular it applies to the noiseless continuation of a small-energy bare input. All choices can be made measurably by fixed paths and principal logarithms near identity.


## 4. Linear readings at small local energy

Write $F_j$ for the oriented imaginary plaquette array in the chosen frames. We always pair a colored test with the observed holonomies in the **same** root frame. The following estimates are uniform over a common color rotation of $t$, so that a change of root frame does not affect the upper estimates. In any of the frames in (8), the expansion for a bounded terminal family gives
\[
      \langle t,Z\rangle
        =\langle\phi_m,F_0\rangle+
          \sum_{i<K}\langle d^*\phi_{2^{K-1-i}},\eta^{i+1}\rangle
                                           +O_R(E).
 \tag{10}
\]
To check the uniformity in $K$, the mask at stride ratio $l$ consists of a translated tensor product, with $b_l$ in the two in-plane axes and $h_l$ in the transverse axes:
\[
        h_l(s)=(l-|s|)_+/l^2,\qquad
             b_l=\mathbf1_{\{0,\ldots,l-1\}}*h_l .
\]
Thus its sup norm is at most $C/l^2$, its support has radius at most $C l$, and its second norm is bounded. The constants may depend on the fixed test throughout. The one-step face expansion (2) in the classical estimate has linear term $\mathcal A$ with parallel transports, and the covariant curl of the relative innovations. On identifying all frame coordinates with one vector space, the error in replacing these by $\mathcal A F_j+d\eta^{j+1}$ has $\ell^1$ norm at most
\[
            C\big(\|q_j\|_2+\|\eta^{j+1}\|_2\big)\|U^j-1\|_2+C E
                                                \le C_R l E.
\]
Here the squared relative chords, including real defects, are charged to $E$. The estimate follows by Cauchy–Schwarz on bounded-stencil products. Multiply by the next mask with sup norm $O(l^{-2})$, allowing for the factor two in the stride. The geometric sum of $C_R E/l$ is bounded independently of $K$. Bounded joining paths on the terminal grid change the reading by only $O_R(E)$. This proves (10).

We also need that the bare reading in (10) depends on a good frame only up to a common rotation and a small error. Suppose two bare frames on the box have link second norms at most $C_R m u$ and $\|q_0\|_2\le C_R u$. The site change $h$ between them satisfies $\|\nabla h\|_2\le C_R m u$ by the triangle inequality on the two framed links. Discrete Poincaré on the box gives a constant unit quaternion $h_*$ with $\|h-h_*\|_2\le C_R m^2 u$. One can take a site value closest to the average and use the mean-square bound. Since $\|\phi_m\|_\infty\le C/m^2$, the bare readings differ after this common rotation by at most $C_R u^2$. This conclusion uses the second norm alone, without a sup condition on either set of links.

### Removing the nonclosed part of a test

For a compactly supported array $\phi=\phi_m$ consider the infinite-lattice potentials
\[
        w=d^*\Delta^{-1}\phi,\qquad
              b=d_2\Delta^{-1}\phi .
\]
They obey $d w=\Pi\phi$, $d_2^*b=(1-\Pi)\phi$. Let $w_R,b_R$ denote their cutoffs, equal to the potentials on the central box of radius $R m/3$ and zero beyond $R m/2$, with first differences of the cutoff bounded by $C/(Rm)$. For $R$ larger than a fixed multiple of the test radius,
\[
 \begin{split}
 \|w_R\|_\infty+\|b_R\|_\infty&\le C/m,\qquad
                  \|w_R\|_2+\|b_R\|_2\le C m,\\
 \|d w_R-\Pi\phi\|_2+\|d_2^* b_R-(1-\Pi)\phi\|_2
                                             &\le C/R^2 .
 \end{split}
 \tag{11}
\]
In fact the first and second differences of the scalar Green function have bounds $C(1+|x|)^{-3}$ and $C(1+|x|)^{-4}$. These follow by splitting its Fourier integral on dyadic shells of radius $s$ near zero, integrating by parts on each smooth cutoff for the bound $C_N s^{2+k}(1+s|x|)^{-N}$ at order $k$, and summing. Convolution with the mask of mass in absolute value $O(m^2)$ gives potentials of size $C/m$ in the support region and $C m^2/|x|^3$ outside, with differences $C m^2/|x|^4$ there. Squaring and summing, including the cutoff annulus, gives (11).

The elementary cube identity implies
\[
   |d_2 F_0|\le C\big(|U^0-1|_{\rm loc}\, q_{\rm loc}+q_{\rm loc}^2\big).
\]
Indeed the six faces, with appropriate bounded parallel transports and orientations, multiply to the identity. The linear sum in the common frame differs from the sum in their own coordinates by the first term and products of at least two face errors cost the second. By (8) and (11) this gives
\[
          |\langle b_R,d_2 F_0\rangle|\le C_R E,
\quad
 |\langle\phi_m,F_0\rangle|\le
        (\|\Pi\phi_m\|_2+C/R^2)\sqrt{2 S_{\rm box}}+C_R E .
 \tag{12}
\]
Use zero extension outside the observed box in the norm estimate and the interior cutoff for the summation by parts. The closed-field projection is essential. For example at $m=1$ a single raw face mask has norm squared 1 while its projection has norm squared $1/2$.

## 5. Moment generating function upper bound

From (10)–(12), $\|\eta^{i+1}\|_2^2\le(2+C E)\sum D_e$ on the relevant links, and Cauchy–Schwarz over the levels,
\[
          \langle t,Z\rangle
               \le \left(\sqrt{t^T\Gamma_K t}+C/R^2\right)\sqrt{2E}
                       + C_R E
 \tag{13}
\]
when $E$ is small. The uniform bound $\sum_{l\ \mathrm{dyadic}}\|d^*\phi_l\|_2^2\le C$ follows from the summable polynomial $v(l)$ for a single face and the triangle inequality for the fixed list. For arbitrary $E$, (7) gives $|\langle t,Z\rangle|\le C_t\sqrt E$.

Fix $\epsilon>0$ small. On $E\le H u^2$ with $H$ fixed, use (13) and the inequality
\[
           u a\sqrt{2E}\le (1-\epsilon)E+
                                      \frac{u^2 a^2}{2(1-\epsilon)}
\]
with $a=\sqrt{t^T\Gamma_K t}+C/R^2$. The remaining $u C_R E$ is $o(u^2)$ there. On $E>H u^2$ take $H$ sufficiently large (depending only on $t$ and the rough bound) that $u C_t\sqrt E\le(1-\epsilon)E-c E$. Apply (6) on both regions. Taking the upper limit in (1), followed by $R\to\infty$ and $\epsilon\downarrow0$, gives the upper bound in (3), including sequences where $\Gamma_K$ varies. The same argument gives exponential tightness of $Z/u$ at speed $\beta u^2$.

## 6. A trial displacement and the local gauge-volume factor

For the lower bound, choose the colored bare displacement $w_R$ of (11). Use a fixed large box containing its support, all incident faces, and the relevant interior frame regions. Work with a still larger box for (5) and the necessary margin of (7). All radii are fixed multiples of $m$ for fixed $R$. By the bare perimeter estimate and (1), the bare squared curvature sum in the larger box is $o(u^2)$ with probability tending to one. For example choose a deterministic threshold $\delta_\beta u^2$ tending to zero relative to $u^2$ but large compared to $m^4/\beta$. Run the deterministic normalized map for the frame construction on that input. Equations (7)–(8) give an available frame on the chosen box with $\|U^0-1\|_2\le C_R m u$.

There is a cost of requiring a good **specified** frame for a product-Haar displacement. We show that it cancels at the needed precision. Let $V$ be the number of vertices of the chosen box. In the original link coordinates let $A_0$ require the small bare curvature sum in the larger box and $\|U^0-1\|_2\le C'_R m u$ on links of the chosen box. By bare gauge invariance,
\[
             \Pr(A_0)\ge(1-o(1))(c_R u/m)^{3(V-1)} .
 \tag{14}
\]
Indeed once a good frame exists, compose it by a common arbitrary rotation and independent site errors of radius $u/m$ at every site except a chosen root. The root value can stay Haar. The extra second norm is $O_R((u/m)\sqrt V)=O_R(m u)$. The small ball volume on SU(2) is bounded below by a constant times the cube of the radius. This is an estimate on the fraction of all gauges working for each input, and does not require a Jacobian for the selected frames.

Translate every positive bare link on the support on the left by $\exp(u w_{R,e})$ in the specified frame. The map is a fixed product-Haar bijection. On $A_0$ its output $U'$ satisfies
\[
 \begin{split}
   \|U'-1\|_{2,\rm chosen}&\le C_R m u,\\
   \|F(U')-u\,d w_R\|_{2,\rm larger}&=o_R(u),\\
        S(U')-S(U^0)&\le \tfrac12 u^2\|d w_R\|_2^2+o_R(u^2).
 \end{split}
 \tag{15}
\]
For the second line expand only the inserted rotations on incident plaquettes. In their linear terms the transports by the old links differ from identity by bounded sums of the old link chords. The second norm of this error is bounded by $C u\|w_R\|_\infty \|U^0-1\|_{2,\rm chosen}=O_R(u^2)$. The remaining terms cost $C u^2\|w_R\|_\infty\|w_R\|_2=O(u^2)$. This argument works for the full quaternion differences as well, yielding the third line with no factor from replacing the real part. All changed plaquettes are interior, and the unchanged exterior action cancels.

Saturate the translated event under all site gauges. It is measurable, for instance by using closed starting bounds on a compact product, continuous translation and the compact gauge group. Call the result $A_1$. The fraction of gauges of any field putting it into the translated event is at most
\[
                         (C_R u/m)^{3(V-1)} .
 \tag{16}
\]
In fact under independent Haar gauges on the vertices of the chosen box the transformed links of any spanning tree are independent Haar for any fixed initial configuration, by successive elimination of leaves. The first line of (15) bounds their total squared chord by $C_R m^2 u^2$. Apply exponential Markov to its negative at parameter $(m/u)^2$. Each Haar integral is at most $C(u/m)^3$ and the resulting prefactor is $\exp(C_R m^4)$, absorbed in (16). This proves the matching power. By gauge invariance, (14)–(16) give
\[
       \Pr(A_1)\ge
            \exp\left[-\tfrac12\beta u^2\|d w_R\|_2^2
                        -o_R(\beta u^2)-C_R m^4\right].
 \tag{17}
\]
The potentially large $m^4\log(m/u)$ cost has disappeared. Keeping it would require an additional hypothesis on the window.


## 7. Completing the trial with the true random draws

Fix $J$ large and put $j_*=\max(0,K-J)$. Given a bare field in $A_1$, allow the first $j_*$ draws to evolve typically. Uniformly in that field their summed cost in (5) is $o(u^2)$ with conditional probability tending to one. This follows from the single-draw exponential bound in (6), or conditional means $O(1/\beta)$, since there are $O_R(m^4)$ such draws. Stop before the last at most $J$ steps. On the history so obtained, construct the inherited frames of Section 3 through $j_*$. The top box for this shorter construction has side $O_R(2^J)$ in its own units and all its needed links are $1+O_{R,J}(u)$. The bare frame it induces has second norm at most $C_{R,J} m u$. Compare it with a frame realizing (15) by the Poincaré comparison after (10). After a common rotation of the inherited frames the reading of $\phi_m$ on the raw field is
\[
                  u\,\langle\phi_m,d w_R\rangle+o_{R,J}(u).
 \tag{18}
\]
One can choose the common rotation by maximizing this one reading of the bare field over rotations, if only a lower bound is desired. Alignment using the frame realizing (15) also works for a whole finite list.

On the last at most $J$ stochastic levels require the relative draws in these frames to lie within chord $\alpha u$ of
\[
                    \exp\big(u h^{i+1}_e\big),\qquad
              h^{i+1}=\lambda_i^{-1} d^*\phi_{2^{K-1-i}}
 \tag{19}
\]
on a fixed set covering the backward stencils of the test and these masks. Here $\alpha>0$ is fixed and small. There are at most $C_{R,J}$ links to prescribe. Keep the same frames on the even sublattices. The means are nondegenerate and the links stay $1+O_{R,J}(u)$ by finite propagation and local smoothness from the field at $j_*$. Each normalized density at relative quaternion $z$ is $g(\kappa_i\rho_e)\exp(-\kappa_i\rho_e|1-z|^2/2)$. Use $\rho_e\le1$, $\rho_e\ge1/2$ and the lower bound on $g$. The ball contributes a factor at least $c(\alpha u\sqrt\beta)^3$ before the exponential, which does not cost a negative multiple of $\beta u^2$ since $u\sqrt\beta\to\infty$. Hence these prescriptions cost at most
\[
     \beta u^2\left[\tfrac12\sum_{i=j_*}^{K-1}\lambda_i
                      \|h^{i+1}\|_2^2+C_{R,J}\alpha+o_{R,J}(1)\right]
 \tag{20}
\]
in negative log conditional probability. The direction of the selected frame depends on the past only. Equivalently, for each fixed past use any frame giving (18) to lower bound the conditional probability of an event defined by maximizing over common rotations. This avoids any global gauge selection in the probability statement.

The proof of (10) applies on the combined history. It uses (8) for the early levels, with constants depending on $R,J$, and the fixed last stencils satisfy the required small-link bounds in the same frames. The early innovation terms cost $o(u)$ by Cauchy–Schwarz and the summable squared norms of the masks. The last terms equal those prescribed by (19) to $O_{R,J}(\alpha u)+o_{R,J}(u)$. Thus, up to a common rotation of all colors,
\[
   \langle t,Z\rangle/u \ \ge\
       \langle\phi_m,d w_R\rangle+
                \sum_{i=j_*}^{K-1}\lambda_i\|h^{i+1}\|_2^2
                           -C_{R,J}\alpha-o_{R,J}(1).
 \tag{21}
\]
The event in this lower bound can include $\|Z\|\le C_{R,J} u$. To return to the originally specified color direction, the actual law is invariant under simultaneous conjugation. If some rotation attains (21), a neighborhood of that rotation of fixed positive Haar measure attains it with a further loss $\alpha$, with the neighborhood size depending only on $R,J,t,\alpha$. Integrate this claim under the invariant law. No exponentially small probability is spent on a color choice.

Equations (17), (20), (21) give the logarithmic moment lower bound. For the raw part
\[
 \langle\phi_m,dw_R\rangle-\tfrac12\|dw_R\|_2^2
       =\tfrac12\|\Pi\phi_m\|_2^2
                    -\tfrac12\|dw_R-\Pi\phi_m\|_2^2 .
\]
The omitted noise covariance is bounded by $C 4^{-J}$ by (11) in the collapse calculation. First take the lower limit under (1), then $\alpha\downarrow0$, then $R,J\to\infty$. This proves (3). The proof for deterministic steps omits the corresponding relative errors and density factors throughout.

For completeness, along a matrix-convergent subsequence the limiting logarithmic generating function is finite, differentiable and quadratic on the whole finite-dimensional space. The upper large-deviation bound follows by exponential tilting, finite covers on compact sets and exponential tightness. For a point $z=\Gamma t$, tilt by this $t$; the generating function under the tilt, after centering at $z$, has limiting linear term zero. The exponential bound on each coordinate implies concentration at $z$ under the tilt. Undoing the tilt on a small ball gives the lower bound with rate $\tfrac12 t^T\Gamma t$. These are all the finite-rate points. For a single face the matrix is $G_K I_3$. The replacement of $|\operatorname{Im} U_p^K|$ by $q$ is exponentially equivalent at speed $\beta u^2$: the difference is $O(q^3)$ at small $q$, and (6)–(7) give an arbitrarily large rate on the scale $q\gtrsim u^{1/3}$. The open and closed radial tails have the same infimum. Compactness of the variance interval gives (4) along the full sequence.

## 8. Consequences for shared inputs and weighted gradient estimates

### Noiseless fraction of a rare terminal plaquette

Let $q_{\rm det}$ be the chord for the same bare input and the deterministic normalized path through all $K$ steps. Under the original law conditioned on $q\ge u$,
\[
           q/u=1+o_{\Pr}(1),\qquad
                q_{\rm det}/u = M_m/G_K+o_{\Pr}(1).
 \tag{22}
\]
For the first assertion apply (4) at $(1+\epsilon)u$. For the second, the probability of $E>H u^2$ is negligible under the conditioning for $H$ sufficiently large. On the complement, the absolute bare reading in (10), meaning the length of its vector of three color components, equals $q_{\rm det}+O_R(u^2)$ by using (10) on the deterministic history and the frame comparison. Put $x=q_{\rm det}/u$, $N_K'=G_K-M_m$. If $K\ge1$ and the last step is stochastic, $N_K'$ is bounded above and away from zero. The bare bound (12) and Cauchy–Schwarz on the noise in (10) then imply, on $q\ge u$,
\[
      E/u^2\ \ge\ \frac{x^2}{2M_m}+
                       \frac{(1-x)_+^2}{2N_K'}
                               - O_H(R^{-2})-o_{R,H}(1).
 \tag{23}
\]
For the noise vector take the projection on its own unit direction to apply the per-color squared row sums. The expression is uniquely minimized at $M_m/G_K$ with value $1/(2G_K)$, with a uniform strict gap outside any fixed neighborhood. Take $R$ sufficiently large and $\epsilon$ in (6) sufficiently small and use (4). This proves conditional concentration with exponentially small exceptional probability for a fixed deviation. For a wholly noiseless process the second assertion is immediate. For a mixture of step types with $N_K'\to0$, the noise norm is $o(u)$ on the energy event, giving the same conclusion; otherwise pass to subsequences with positive limiting $N_K'$.

For $h$ independent repetitions of the transitions from **one** bare input, $h$ fixed, all with the indicated precisions, write $q_1,\ldots,q_h$ for the same single face in the copies. Then
\[
 \frac1{\beta u^2}\log\Pr(q_1\ge u,\ldots,q_h\ge u)
               =-\frac1{2(M_m+N_K'/h)}+o(1).
 \tag{24}
\]
The joint local cost includes the bare term once and each transition cost once per copy. Its exponential moment obeys (6) with a constant depending on $h$. In (23) multiply the noise cost by $h$ and minimize, using the same deterministic reading for each copy. For a matching lower bound use the displacement (15) for a fixed unit color at this face, multiplied by $s=(1+\epsilon)/(M_m+N_K'/h)$. In each copy prescribe the final noises of (19) with multiplier $s/h$. Equations (18)–(21) apply separately after aligning the shared bare reading in each copy. The magnitude test requires no relation between final color frames. With $J,R$ large enough and then $\alpha$ small, every output exceeds $u$ because $s(M_m+N_K'/h)=1+\epsilon$. The cost is at most $(1+\epsilon)^2/[2(M_m+N_K'/h)]$ up to errors tending to zero, and we let $\epsilon\downarrow0$. This also treats $N_K'=0$ by omitting the noise terms.

### An actual obstruction to averaging the gradient weights

Use only stochastic transitions, $K\ge1$, and the 4D version of [the stochastic gradient estimate](random_metric.md). At the **last** step there are bounded smooth gauge-invariant terminal functions of one plaquette, with $\sup\|\nabla F\|^2=O(u^{-2})=o(\beta)$, for which the weighted ratio in Section 7 there satisfies
\[
                             T_{K-1}\asymp u^2 .
 \tag{25}
\]
This is arbitrarily larger than $1/\beta$ under (1), even at fixed depth where each ordinary input plaquette satisfies $\mathbb E q_p^2=O(1/\beta)$. The denominator of this example is exponentially small. It is an obstruction to a bound uniform over test functions, not an obstruction to a carefully selected nondegenerate test.

For the construction take $F=\psi(q/u)$ with a smooth bump supported in $(1,1+\delta)$, bounded by one, whose derivative is bounded away from zero on a fixed interval strictly inside. Here $\delta>0$ is a sufficiently small fixed constant. Each of the four link gradient norms squared on the support equals $u^{-2}|\psi'(q/u)|^2(1-q^2/4)$ by the unit three-sphere chord formula. Hence the denominator $I_K=\mathbb E\mathcal M_{U^K}(\nabla F)$ is at least
\[
        c u^{-2} \exp\left\{-\beta u^2
                  \left[(1+\delta)^2/(2G_K)+o(1)\right]\right\}
 \tag{26}
\]
by (4) applied to two endpoints in the derivative interval.

If every preceding plaquette in the fixed stencil of the four means has chord at most $\alpha u$, the deterministic output face has chord at most $C\alpha u$, and each mean length is at least $1-C\alpha^2 u^2$. On $q\ge u$, the sum of the four relative chords must then be at least $(1-C\alpha)u$ by the product triangle inequality. The sum of the four $D_e$ is at least $(1-C'\alpha)u^2/8$. Conditional exponential moments as in (6) bound the probability of this event by
\[
                  C_\epsilon
                \exp[-(1-\epsilon)(1-C'\alpha)
                                  \lambda_{K-1}\beta u^2/8].
\]
Since $G_K\ge M_m+4/\lambda_{K-1}$ with a uniform positive lower bound on $M_m$, the rate at $\epsilon=\alpha=\delta=0$ is strictly larger than in (26), uniformly for the allowed precisions. Choose all three positive constants small enough. Such preceding fields contribute negligibly to the gradient denominator. Enlarge the fixed radius in the stochastic inequality, as permitted there, so that every measured link's neighborhood contains the four stencils. Off this negligible event $r_y\ge\alpha u$ for all the relevant outgoing links. This proves the lower bound in (25).

For the upper bound, use (7) on the preceding local faces and (6) on a fixed enlarged box to obtain $\Pr(r_y>s)\le\exp(C_R m^4-c\beta s^2)$. Up to a fixed small $s_0$ all the required means have length at least $1/2$ when $r_y\le s_0$. On $r_y\le H u$ this gives weight $O_H(u^2)$. On $H u<r_y\le s_0$ integrate the squared-chord tail starting at $H u$ and use the gradient bound $C/u^2$. After division by (26) this is $o(u^2)$ for large fixed $H$ since $1/\beta=o(u^2)$, including for slowly growing $\beta u^2$. On $r_y>s_0$ the additional worst weight $C\beta^2$ is absorbed by $e^{-c'\beta}$. This proves (25).

## 9. Verification and limits

`deviations_checks.py` tests the interpolation on pure gradients, constants and noncommuting small links behind random gauges. It compares the gauge-volume powers, computes the finite-torus Maxwell projection and optimizer by discrete Fourier transform, checks the common-input variational split and runs the nonlinear 81-shift map on a trial with two genuine relative rotations. At bare side 16 and stride 4 with precisions $8\beta$, a target angle $0.01$ gives cost divided by its square $0.84557643$, compared with the finite-grid quadratic optimum $0.84557684$. The finite-grid optimum is not the infinite-volume variance in (2).

The result uses $m^4=o(\beta u^2)$ with $u\to0$. It does not determine the order-one relative errors at a typical excursion $u\sim\beta^{-1/2}$, nor the two-loop change of a coupling. In particular the range stops many orders before a fixed physical stride. The conditional split (22) and the common-input exponent (24) concern a rare-event law. They give no competing inference of a continuum mass gap from those rare events alone.
