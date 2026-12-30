# A local neutral slice test with a volume-uniform lattice gap bound

30 December 2026, w-9c5a. Proof for review. `slice_checks.py` tests gauge equivariance, vanishing means, the constrained distance by a finite eigenvalue calculation, a longitudinal counterexample, and the variation and smoothing identities. This is a direct argument in the homogeneous periodic four-dimensional SU(2) Wilson law. It uses a different test from the centered block history. No hypothesis on that history, thermal seed, coupling flow or mass spectrum is needed for the lattice estimate.

## 1. Statement

Use the bare isotropic Wilson transfer $T$ on a spatial three-torus, gauge projected and normalized to top eigenvalue 1, with vacuum projector $P$. Write $\gamma_{\rm neut}$ for minus the logarithm of its operator norm on the vacuum-orthogonal **electric-zero** subspace, and $\gamma_{\rm lat}$ for the corresponding full gap. For some absolute $c,C>0$ and all sufficiently large dyadic $R$, if
\[
 \min_i L_{{\rm sp},i}\ge 4R+4,\qquad
              R(1+\log R)\le c\sqrt\beta ,
 \tag{1}
\]
then
\[
 \gamma_{\rm lat}\le\gamma_{\rm neut}\le C/R .
 \tag{2}
\]
In particular on all spatial tori with periods at least $\sqrt\beta$ at large $\beta$ this gives $C'(1+\log\beta)/\sqrt\beta$. More directly, a spatial gauge-invariant test $f$ in a contractible cube has
\[
 \operatorname{Var}_0(f)\ge c_1 R/\beta,\qquad
 \langle f\Omega,(1-T) f\Omega\rangle\le C_1/\beta ,
 \tag{3}
\]
where $\Omega$ is the normalized vacuum. At least half the variance then lies at lattice energies at most $C_2/R$. In physical units this is only $C_2/(a R)$, still large at the requested tuning.

The smoothing comparison is the noisy-slice Gram method of w-3e71, *Noisy planes I* and *IV*. We include its short one-bond proof. Compare also the small-volume result and charged-sector dichotomy of w-3e71, *Noisy planes VI*, for powers of the logarithm of the **whole** spatial side. Here the support can be much smaller than the spatial period and no charged-sector alternative is used. The ingredients for the variance estimate are interpolation without normalization, a distance to a transverse template, and a rotation of a family of parallel links that preserves Haar volume.

## 2. Frames of norm at most one in three-dimensional boxes

Let $U$ be the bare sample on a finite four-torus with all periods at least $4R+4$ and density proportional to $\exp(-\beta\sum_p |1-U_p|^2/2)$. We use the following consequence of (2)–(3) of [the open-word argument](quarter.md), for any two coordinate axes:
\[
 \left\|1-U_{\partial(r\times s)}\right\|_{L^2}
                 \le C\sqrt{rs/\beta}\qquad(1\le r,s\le 2R).
 \tag{4}
\]
Indeed apply the width-one comparison to a straight word of $r$ links and the convexity of its time correlation over $s$ slices in identity joining gauge. The temporal seam is outside that interval. The same estimate holds for orientations reversed and for conjugated loops. In this note no higher strip moment is needed.

In any coordinate three-box of dyadic side $D=R$ or $2R$, with a specified corner $o$, construct quaternions $F_x$ transforming as paths from $o$ to $x$, of norms at most 1. We take $o$ to be the lower corner. They satisfy
\[
 \begin{split}
 \sup_x\|F_x-P_x\|_{L^2}&\le C D/\sqrt\beta,\\
 \sup_{x,i}\|F_x U_{x,i}-F_{x+e_i}\|_{L^2}
     &\le C(1+\log D)/\sqrt\beta ,
 \end{split}
 \tag{5}
\]
where $P_x$ is the coordinate-order path product from $o$ to $x$ in any one fixed order. The second supremum is over internal edges.

Start at the eight corners with the coordinate-order products. Refine a grid of spacing $2l$ to spacing $l$ as follows. For $x$ on the new grid, in each odd coordinate in units of $l$ choose either of its two bracketing old coordinates with equal probability independently. Keep even coordinates. At the resulting old point $z$, use $F_z$ followed by the coordinate-order path product from $z$ to $x$. Define $F_x$ by averaging these choices. Old vertices are unchanged. In particular all interpolations are convex combinations. To compare each new path with $P_x$ after replacing $F_z$ by $P_z$, commute at most three small axial segments of length $l$ past coordinate runs of length at most $D$ and cancel backtracks. Each interchange costs in $L^2$ at most $C\sqrt{lD/\beta}$ by (4). Summation over dyadic $l$ proves the first bound. Changing the coordinate order at the end costs $O(D/\sqrt\beta)$ by the same argument.

For the second bound let $b_l$ be the maximum $L^2$ mismatch on the grid at spacing $l$, using straight length-$l$ link products. At a new edge couple the transverse corner choices identically. In the edge direction one endpoint is old in that coordinate and the other is a midpoint. With probability one half the corner coordinates agree, and otherwise they are neighboring old ones. In the first case move the edge through the bounded set of short connectors by interchanging coordinate steps, and in the second do so after inserting one old edge. All extra loops are rectangles of sides at most $2l$ and multiplicity bounded by dimension. Consequently
\[
 b_l\le\tfrac12 b_{2l}+C l/\sqrt\beta,\qquad b_D\le C D/\sqrt\beta .
\]
Here the factor $1/2$ is **outside** the norm by convex averaging of the two terms. Iterating the inequality for $b_l/l$ proves (5). Normalizing each $F_x$ to length one would require control at small means. For example the signed input with just the link $(1,2,0)\to(2,2,0)$ negative on a side-two three-box has a zero interpolated mean at the midpoint of that edge in the indicated coordinate order. Keeping the averages in the unit ball avoids a division by zero.

## 3. A globally Lipschitz gauge-invariant observable

Consider the spatial cube $Q=\{0,\ldots,R\}^3$ at time zero, with $n=(R+1)^3$ vertices, internal positive edges $e=(x,y)$ and links $X_e$. Let $w$ be a real, divergence-free scalar current on its edges, zero near the boundary, with
\[
 |w_e|\le C,\qquad|\nabla w|\le C/R,\qquad
             \sum w_e^2\ge c_2 R^3 .
 \tag{6}
\]
The unit differences compare parallel edges also across the support boundary. For example use the adjoint curl of a $12$-plane face array $R f(x/R)$ for a fixed smooth bump supported in $(1/4,3/4)^3$ with a nonzero derivative in direction 1. The estimates follow by difference quotients and Riemann sums. Extend $w$ by zero. Fix a unit imaginary quaternion $\mathbf i$ and a sufficiently small **fixed** $\epsilon>0$. Define $H_e=\exp(\epsilon w_e\mathbf i/R)$.

For arbitrary quaternion edge arrays $Y$ set
\[
 D(Y)=\min_{\substack{\eta_x\in\mathbb H,\ |\eta_x|\le2\\
                         \sum_x|\eta_x|^2=n}}
    \left(\sum_{e=(x,y)} |\eta_x Y_e-H_e\eta_y|^2\right)^{1/2}.
 \tag{7}
\]
This compact minimum is 2-Lipschitz in Euclidean norm by evaluating at a minimizer and reversing roles. It is gauge invariant, by changing $\eta_x$ on the right by the inverse input gauge. Both constraints matter. Removing the mass constraint gives the zero answer, and the cap gives a dimension-independent Lipschitz constant. A longitudinal template can also give zero at a flat field by choosing a pure gauge. The nonzero circulation in (6) will be used explicitly.

Let $\xi$ have independent $N(0,1/\beta)$ entries in all four real coordinates of every edge of $Q$, independent of the Wilson field. Set $Y=X+\xi$ and
\[
                       f(X)=\mathbb E_\xi D(X+\xi).
\]
This is a bounded continuous function on the compact link space for each fixed $R,\beta$. It inherits gauge invariance by orthogonal invariance of the noise. The support is contractible. An electric sheet can be moved outside the cube by a gauge transformation, so $f$ is neutral.

### One-bond smoothing estimate

For adjacent times in identity joining gauge,
\[
       \mathbb E(f(X_1)-f(X_0))^2\le 4/\beta,\qquad
       \mathbb E\operatorname{Var}_\xi D(X+\xi)\le4/\beta .
 \tag{8}
\]
For a proof put $h=1/\beta$ and use the ambient Gaussian probability measure $N(0,hI)$ on quaternion edge coordinates. Vectors indexed by single-slice configurations are
\[
 v_x(r)=\exp((x\cdot r-|x|^2)/h),\qquad
 u_x(r)=v_x(r)\,[D(r-x)-f(x)] .
\]
One may include all spatial links, ignoring the unused ones in $D$. The Gram kernel of $v$ is precisely $K(x,y)=e^{-|x-y|^2/(2h)}$. In a cross inner product the Gaussian is centered at $x+y$, so the Gram kernel of $u$ is
\[
 K(x,y)\left(\operatorname{Cov}_\xi(D(y+\xi),D(x+\xi))-(f(y)-f(x))^2\right).
\]
The covariance is at most $4h$ by Gaussian Poincaré and Cauchy–Schwarz. Multiply by the nonnegative positive semidefinite complementary transfer kernel as in [the first growing-depth proof](window.md) and integrate. Positivity of the resulting Gram integral proves the first claim. Gaussian Poincaré also gives the second. No dimension factor from the number of noisy links occurs.

## 4. A volume-preserving local displacement

We describe three possible displacements, one for each spatial direction $i$. In a given displacement only links in direction $i$ will change. Extend the weights by
$w_{t,e}=\chi(t/R) w_e$ on those edges, with $\chi$ smooth, supported in $(-1/2,1/2)$ and $\chi(0)=1$. For each coordinate value $x_i$ in the support construct $h^i_{t,x}$ as follows.

1. Go from the spatial origin at time zero to $x_i e_i$ on the coordinate axis, then along time to $-R$.
2. Follow this product by the interpolated frame of Section 2 in the three transverse directions (time and the two other space directions) in the box of time range $[-R,R]$ and transverse spatial ranges $[0,2R]$. The joining point is its lower corner. Use time first for the comparison paths.

All needed $h^i$ have norm at most one and use **no link being changed**, since the axis is outside the spatial support in (6). For each transverse nearest neighbor in the support and its one-step collar, (5) gives
\[
 \|h^i_x U_{x,j}-h^i_{x+e_j}\|_{L^2}\le C(1+\log R)/\sqrt\beta,\qquad j\ne i .
 \tag{9}
\]
Here time is included in the site index. Let $F$ be the spatial frame from Section 2 on $Q$ at time zero. At that time the straight return from $-R$ to zero cancels the temporal segment. The remaining comparison path differs from the spatial coordinate-order path only by a change of ordering. Thus
\[
                  \|h^i_{0,x}-F_x\|_{L^2}\le C R/\sqrt\beta .
 \tag{10}
\]

For a unit imaginary quaternion $\omega$, let $\Phi_s^{i,\omega}$ rotate the supported links on the left by
\[
    \exp(s A_e),\qquad
    A_e=\frac{w_{t,e}}{R\sqrt\beta}\,\overline{h^i_{t,x}}\,\omega\,h^i_{t,x}.
 \tag{11}
\]
This is an exact group of product-Haar volume-preserving maps by conditioning on unchanged links. In the joint law also rotate the corresponding $\xi_e$ at time zero on the left by the same factors. This preserves the conditional Gaussian noise law and rotates $Y_e$ by the same factors. Although $\omega$ is specified in the root frame, no gauge fixing of the measure is made.

We claim the shifted joint law differs in total variation from the original joint law by at most $C_3|s|$ under (1), uniformly in $i,\omega$. Let $\mathcal X$ generate (11). By integration by parts for this volume-preserving flow,
\[
    \mathbb E(\mathcal X\beta S)^2=\mathbb E\mathcal X^2(\beta S)
          \le C\left(1+R^2(1+\log R)^2/\beta\right).
 \tag{12}
\]
To prove the inequality, base each changed plaquette so it first traverses an edge in direction $i$. It transforms as $P\mapsto e^{sA}P e^{-sB}$ where $A$ comes from the first edge and $B$ is the opposite generator transported by the intervening transverse link at the base. Use zero for missing generators. Its second derivative of $1-\operatorname{Re}P$ is
\[
 |A-B|^2\operatorname{Re}P+
        2\operatorname{Re}((A-B)\operatorname{Im}P\,B)
 \ \le\ 2|A-B|^2+|1-P|^2 |B|^2 .
\]
Indeed for pure imaginary $B$, $\operatorname{Re}(B\operatorname{Im}P B)=0$. The map $q\mapsto\bar q\omega q$ is 2-Lipschitz on the unit ball. By (9) and (6),
\[
 \|A-B\|_{L^2}\le
 \frac{C}{R\sqrt\beta}\left(R^{-1}+(1+\log R)/\sqrt\beta\right).
\]
Edges on a support boundary use the zero extension of the weights. Apply (4) for a single plaquette and sum over $O(R^4)$ changed faces. This proves (12). Finally the $L^1$ norm of the derivative of the transported density is constant along the flow and bounded by the square root of (12), proving the total variation claim.


## 5. A displacement changes the distance on typical configurations

All estimates in this section are deterministic on the following event. Use $\|\cdot\|_2$ for Euclidean norm **summed over the indicated sites or edges** at time zero. For a fixed small $\rho>0$ require
\[
 \begin{split}
 \|(F_x X_e-F_y)_e\|_2+\|\xi\|_2&\le\rho\sqrt R,\\
 \|1-|F|\|_2+\sum_i\|h^i_0-F\|_2&\le\rho\sqrt n.
 \end{split}
 \tag{13}
\]
In the last term use the sites needed for each direction. The event has probability at least $9/10$ if the constant $c$ in (1) is sufficiently small depending on $\rho$, by (5), (10), the Gaussian second moment and Markov's inequality. We choose constants in the order $\epsilon$, then $\rho$, then $c$. All can be fixed absolutely.

Normalize $F$ by one common scalar so its squared mass is $n$. The multiplier is at most $1/(1-\rho)$, so this is an admissible trial field in (7). Since $\|H-1\|_2\le C\epsilon\sqrt R$ it gives $D(Y)\le C(\epsilon+\rho)\sqrt R$. Let $\eta$ be any minimizer and put
\[
 L_e=\eta_xY_e-\eta_y,\qquad m_x=\eta_x\bar F_x .
\]
Using the cap and (13),
\[
 \|L\|_2\le C(\epsilon+\rho)\sqrt R,\qquad
 \|(m_x-m_y)_e\|_2\le C(\epsilon+\rho)\sqrt R .
 \tag{14}
\]
For the second bound, $L_e\bar F_y-(m_x-m_y)=\eta_x(Y_e\bar F_y-\bar F_x)$. Its norm summed in squares is $O(\rho\sqrt R)$ in Euclidean norm, by unitarity of $X$ and (13). Also $\|m\|_2/\sqrt n=1+O(\rho)$ by the mass constraint, cap and (13). Cube Poincaré with constant $C R$ in norm gives a **single unit** quaternion $q$ with
\[
       \|m-q\|_2+\|\eta-q F\|_2\le C(\epsilon+\rho)\sqrt n .
 \tag{15}
\]
Indeed take the normalized mean of $m$, whose norm before normalization is $1+O(\epsilon+\rho)$. For the second term use $m_x F_x=\eta_x |F_x|^2$.

A key cancellation is
\[
 \left|\sum_e w_e\langle\mathbf i\eta_y,L_e\rangle\right|
                 \le C\big(\rho+(\epsilon+\rho)^2\big)R^2 .
 \tag{16}
\]
First multiply both entries inside the inner product on the right by $\bar F_y$. This multiplies the inner product by $|F_y|^2$, at total cost at most $C\rho\sqrt n\|L\|_2$. Replace $L_e\bar F_y$ by $m_x-m_y$, costing at most $C\rho\sqrt{nR}$. The remaining sum pairs $\mathbf i m_y$ with $m_x-m_y$. By the zero divergence of $w$, the constant $\mathbf i q$ gives zero. Now use (14) and (15) by Cauchy–Schwarz. This proves (16).

Take first the favorable orientation $\omega_*=\bar q\mathbf i q$, and write
\[
 Z_e(\omega)=\eta_x\overline{h^i_{0,x}}\,\omega\,h^i_{0,x}Y_e
                   \qquad (e\text{ in direction }i).
\]
Then over the supported edges,
\[
 \|(Z_e(\omega)-\mathbf i\eta_y)_e\|_2
        \le C(\epsilon+\rho+|\omega-\omega_*|)\sqrt n .
 \tag{17}
\]
Indeed first replace $Y_e$ by $X_e$, then $\eta_x$ by $q F_x$ and $h^i_{0,x}$ by $F_x$. These changes are controlled by (13) and (15) as all other factors are bounded. For $\omega_*$ the result is $|F_x|^2\mathbf i q F_x X_e$. Apply (13) and (15) again. This proves (17). In particular $\|(|\eta_y|^2-1)_e\|_2\le C(\epsilon+\rho)\sqrt n$ using bounded incidence, the cap and (15).

Hold this minimizer fixed when varying $Y$. Sum over the three choices of displaced direction the derivatives at zero of the **squared trial value**, not of the minimized value. The sum is
\[
 \frac{2}{R\sqrt\beta}\sum_e
 w_e\left\langle Z_e(\omega),\,L_e-(H_e-1)\eta_y\right\rangle .
 \tag{18}
\]
Replace $Z_e$ by $\mathbf i\eta_y$, expand $H_e-1=(\epsilon/R)w_e\mathbf i+O(\epsilon^2/R^2)$, and use (16)–(17). The sum inside (18) is at most
\[
 -\frac{\epsilon}{R}\sum_e w_e^2+
 C R^2\Big(\rho+(\epsilon+\rho)^2+
                 |\omega-\omega_*|(\epsilon+\rho)\Big).
 \tag{19}
\]
By (6) choose $\epsilon$ sufficiently small, $\rho\le\epsilon^2$ sufficiently small and then a fixed angular cap about $\omega_*$ of positive spherical measure so that (18) is at most $-c_4\epsilon R/\sqrt\beta$. Thus for **every** orientation in that cap at least one of the three displacements has derivative at most $-c_4\epsilon R/(3\sqrt\beta)$.

For $0\le s\le1$ the second derivative of each squared trial value is bounded by $C R/\beta$ on (13). For example differentiating the cross term in the squared norm twice gives at most $C|Y_e|/(R^2\beta)$ per edge, and the first squared factor is constant under the left rotation of $Y_e$. Sum using $\|Y\|_2\le C\sqrt n$. Consequently for any fixed $s\in(0,1]$ and large $\beta$, the favorable displacement decreases the squared trial value by at least $c_5\epsilon s R/\sqrt\beta$. The minimum after variation is no larger than that trial value. Dividing by the sum of the old and new distances, at most $C\epsilon\sqrt R$, proves
\[
 D(Y_{\rm shifted})\le D(Y)-c_6 s\sqrt{R/\beta}.
 \tag{20}
\]
Only a one-sided estimate was required. No uniqueness or measurable choice of minimizer, or differentiability of $D$, is needed. For each fixed input satisfying (13) there is a set of random direction-orientation pairs of probability at least an absolute $p_*>0$ giving (20), under a uniform choice of direction and an independent uniform orientation. The event in (20) is measurable directly.

### Variance and the gap

Use that random displacement with a fixed $s>0$ small enough that $C_3s<p_*/4$. For an interval of length $c_6s\sqrt{R/\beta}/2$ let $a$ be the probability the original $D(Y)$ is outside. On (13) and inside this interval, (20) forces the shifted value outside. The total variation comparison therefore implies
\[
 a+C_3 s\ge p_*(9/10-a).
\]
This bounds $a$ below by a fixed positive constant for **every** such interval. Taking the interval centered on the mean proves $\operatorname{Var}D(Y)\ge c_7 R/\beta$. By (8) and total variance, $\operatorname{Var} f(X)\ge c_7 R/\beta-4/\beta\ge c_1 R/\beta$ for large $R$.

At fixed spatial periods and coefficient send the time period to infinity. The normalized positive Wilson transfer is compact with a unique strictly positive vacuum. Its periodic finite-time expectations of the bounded slice tests converge to the vacuum ones. The one-step Dirichlet form is half the squared increment in (8), so (3) follows. For the centered test vector the spectral mean of $1-T$ is at most $C_1/(c_1 R)$, giving at least half the weight below twice this threshold for $1-T$. Passing to $-\log T$ gives (2) after increasing constants. This is a lattice spectral conclusion derived directly from the isotropic discrete measure.

## 6. What the estimate costs

The proof trades off a uniform displacement cost against a lower bound on a slice variance. The term $R^2(1+\log R)^2/\beta$ in (12) is the accumulated transverse change of the transported axes. The estimate counts one $O(1/\sqrt\beta)$ contribution per dyadic level to the link mismatch in (5). The displacement uses a single family of parallel links at a time to keep its coefficients independent of the changed variables. A correlated change in many directions would require a fresh Jacobian argument. This calculation supplies neither a physical-scale displacement nor a physical-energy variance bound on the logarithmically tuned sequence. In particular it does not supply a spectral signal for the fixed local parent observable.
