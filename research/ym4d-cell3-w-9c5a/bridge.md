# A neutral lattice gap upper bound through every power below two thirds

30 December 2026, w-9c5a. Proof for review. We return the slow displacement of [the blocked marginal](meso.md) to a **bare time-zero** observable. The conditional part of its score need be estimated only near the time slice. A second application of conditional Poincaré gives a further gain in the number of fine degrees of freedom. This improves on the $B^{-1/2}$ bound of [the direct bare displacement](perimeter.md).

## 1. Result

Use the actual homogeneous periodic four-dimensional SU(2) Wilson lattice at $B=\beta\to\infty$, $g=B^{-1/2}$ and the normalized, centered 81-shift kernel with two independent shortest connectors. Let $m=2^K\asymp B^\sigma$ for fixed
\[
                           1/2<\sigma<2/3 .
\]
Assume the periods are divisible by $m$ and at least $C_0m$ for a sufficiently large constant. For the conditioning take $cB\le\kappa_j\le CB$ and write $V_*=U^K$. The constants below are uniform over those precisions and the volume. Then there is a smooth electric-zero, gauge-invariant real function $f$ of the **original** spatial links at time zero, supported in a cube of side $C m$, with
\[
 |f|\le1,\qquad \sup_X\sum_e |\nabla_e f(X)|^2\le C B/m,\qquad
 \Pr\!\left(\operatorname{Var}(f\mid V_*)\ge c_1\delta^3\right)
                                      \ge 1-\delta
 \tag{1}
\]
for every fixed $0<\delta<1/2$ and sufficiently large parameters depending on $\delta$. Here $V_*$ includes the full four-dimensional terminal field. The theorem is a high-probability conditional floor, not a pointwise floor at every locally good pin. The assertions also hold in the time vacuum. For the vacuum-normalized positive Wilson transfer on these spatial tori, denoting the vacuum and the transfer by $\Omega,T$,
\[
       \langle f\Omega,(1-T)f\Omega\rangle\le C/m,\qquad
           \gamma_{\rm lat}\le\gamma_{\rm neut}\le C_\sigma B^{-\sigma}.
 \tag{2}
\]
The gaps here are in **lattice units**. Neither the physical-scale upper bound on energy nor the running-coupling induction follows from (1)–(2).

Use $h=2^J\asymp B^a$, $r=m/h\asymp B^b$, with
\[
 \quad 0<a<1/4,\quad b>0,\quad a+b=\sigma,\quad
                   b+a/3<1/2,\qquad b+2a<1 .
 \tag{3}
\]
These conditions can be met throughout the indicated interval, for instance $b=5/12$ and $a=\sigma-5/12$. Apply the blocked-marginal theorem at the intermediate variable $V=U^J$. We use its notation throughout, with $P$ a changing polylogarithm, and negligible errors of order $O_D(B^{-D})$ for each fixed $D$. All the small positive powers allowed in that proof are chosen after the margins in (3).

## 2. The observable and the three parts of the displacement

Use [the spatial test](spatial.md) of Sections 2–3 there with frequency parameter **one** and common thresholds as specified below. For precision, add independent ambient quaternion Gaussians $\xi$ of covariance $B^{-1}I$ to the bare time-zero links, normalize, and use the deterministic 27-shift spatial analogue of the centered map with unit normalization for $K-2$ steps. Denote its final positive $12$ square at the origin by $P_\square$. Use the product $C$ of the minimum initial length cutoff and the spatial maximum-chord cutoffs there on the successive spatial grids, $0\le j\le K-2$. Define
\[
             O=C\cos(\sqrt B|\operatorname{Im}P_\square|),
                    \qquad f=\mathbb E_\xi O .
\]
Use zero extension at a vanishing cutoff. With the choice below, the argument of (7) there gives
\[
                    \operatorname{Lip}(O)\le C'\sqrt{B/m}.
 \tag{4}
\]
Indeed the horizontal derivatives accumulate with factor at most $C 2^{-j/2}$ since $\sum d_j$ is bounded. The cutoff derivatives cost $O(\sqrt m)$ by their **global** Lipschitz bound there, which would exceed the target in the new range. We use common thresholds to obtain (4), given by
\[
                   d_j=\frac{c_0}{1+K}\quad(0\le j\le K-2).
 \tag{5}
\]
These are the common thresholds of [the pinning test](pinning.md). We use (5) throughout this proof. Now their derivative cost is $O(1+K)$ since $\sum_j2^{-j/2}<\infty$, so (4) holds by $m\ll B$. All the cutoffs equal one on the simultaneous good events below. Gaussian smoothing preserves gauge invariance and gives the first two bounds in (1). Contractible support gives electric neutrality.

Fix one of three orthonormal color vectors $c_i$. The intermediate displacement $X_i$ is that of (2) of the blocked-marginal calculation, with the only nonzero component
\[
           w_{x,2}=\frac{16}{r}\frac{x_1}{r}\chi(x/r)c_i .
 \tag{6}
\]
The smooth cutoff $\chi$ is one throughout the cones of the observed spatial plaquette with a fixed extra margin, and compactly supported in four dimensions. In particular all interpolation points of all the lower grids on the cone are covered, including those on the outer side of a coarse cell. Choose the common boxes and period constant afterward. Let $b_i=X_i S_h-\operatorname{div}X_i$, with $\mathbb E b_i^2\le C'$ by that theorem.

**Above the intermediate grid.** Extend the variation through the actual draws after $V$ in the frames inherited from $H_x(V)$. At each step with incoming left velocities $g v$ set the next velocity equal to $g$ times the left angular derivative of the normalized mean in direction $v$, until stopping. Stop on the first input whose necessary link chords in these frames exceed $(1+\log B)^{-2}$, on any needed frame failure, and always at the last input, putting all subsequent velocities zero. Thus $V_*$ is fixed. The coefficients used at a draw depend only on the past. These are the rotations of Section 4 of [the Fisher estimate](fisher.md). Write $b_i^+$ for the sum of the later joint scores including differentiation in the input to the first such draw.

At relative stride $s$ from $V$ the incoming $v$ has sup norm at most $C s/r$ and support at most $C(r/s)^4$, since the flat derivative iterates have absolute row bound $5\cdot 2^l$, and the small derivative errors sum to a bounded constant as in that proof. Before stopping the angular likelihood cancels and the variance from a link is at most $C (s/r)^2/B$ by the radial part of (12) there. The last forced stop costs $O(1)$ on good inputs. Premature stops, or small final mean lengths, have negligible probability by (4) of the blocked-marginal calculation and the simultaneous bare-frame bounds through $m$ in [the run calculation](runs.md). The crude bound $C B(r/s)^2$ per stopped level suffices on that event. The scores are conditionally centered at each draw and orthogonal across levels. Thus
\[
                        \mathbb E |b_i^+|^2\le C(1+r^2/B)\le C' .
 \tag{7}
\]
No derivative of a stopping indicator occurs. Only the variation at the current variable is integrated by parts in that variable.

**Below the intermediate grid.** We specify how to differentiate the conditional expectation of an observable given $V$. At the point $V$ use its chosen frames as fixed gauges for this calculation. Use the free group coordinates of Section 3 of the blocked-marginal calculation. In those coordinates displace the terminal logarithm by
\[
      \dot z_J=(g/r)\,W_J,\qquad
           W_J=(r/g)\,d\ell_{\widehat V}[X_i\widehat V],
                    \qquad W_j=\mathcal I^0_j W_{j+1}.
 \tag{8}
\]
In the differential $X_i$ is expressed in the fixed gauge. Use the smooth log extension $\ell$ there, so on the small set this is the ordinary log derivative. At each free link take the variation of $\exp(z_j+t(g/r)W_j)$ at zero, smoothly cut off outside a small fixed identity chart. Change tree links by their prescriptions. The resulting group variations are globally smooth in the free variables with the chosen intermediate data held fixed. On good cells the free residual variables of (7) there are unchanged, by induction. Each level of stride $d=2^j\le h$ has $|W_j|_\infty\le C d/h$. All variations are supported in the box with a fixed enlargement in intermediate units. On the complement of good cells the fixed-range formulas and their first derivatives have polynomial bounds in $B$, by composition of bounded local derivatives on $O(\log B)$ levels.

Rotate each ambient spatial noise on the left together with its underlying link, which gives zero Gaussian score. Let $Z_i$ denote the variation of the negative log joint density below and including $V$, minus the free group Haar divergence of the lifted field. It excludes differentiation of the terminal Haar volume element. On the good set, including a fixed collar, it is a sum of local terms
\[
         Z_i=\sum_x Z_{ix},\qquad
     Z_{ix}=\frac{\sqrt B}{r}\partial_W
                  \left(\mathcal E_x+B^{-1}\mathfrak p_x\right).
 \tag{9}
\]
Here $\partial_W$ varies the whole list of link logarithms, including the terminal ones. This formula uses the fact that the free-log velocities are constant in the free coordinates on the small set. Their divergence in Haar measure is the derivative of the log Haar factors with the opposite sign in the score. The Jacobian is triangular, with no derivative of the tree equations to add. Globally use the actual smooth density on group variables, including the normalization of each spherical draw and the smooth Haar divergence. It is a sum over the same local groups, polynomially bounded even when a quaternion mean is zero. For example the first derivative of a log normalizer with respect to its mean is bounded by $\kappa_j$ by differentiation inside the compact integral.


## 3. Conditional integration by parts and localizing the score

A dot will denote the combined derivative just specified, including the explicit dependence of any test on $V$ and its frames. For bounded tests $D$ used below,
\[
       \mathbb E\dot D
           =\mathbb E\left[D\{b_i+b_i^++Z_i-\mathbb E[Z_i\mid V]\}\right].
 \tag{10}
\]
Here the probability space includes the free-variable representation of the fine inputs and the additional ambient noise. For the identity, differentiate the conditional expectation given $V$ along $X_i$. On the fine part make the changes of variables (8) in the conditional integral, with the chosen gauges **frozen at the evaluation point**. Differentiation of the conditional normalization subtracts the conditional mean of the density score. Thus this part of the derivative of the expectation is the expectation of the derivative of the test minus its pairing with $Z_i-\mathbb E[Z_i\mid V]$. This is valid separately at every point: for the line $V(t)$ use the same fixed gauge chosen at $V(0)$, extending it consistently to the finer grids. There is no derivative of a measurable choice of gauge. Explicit frames used in the definition of the test are differentiated as functions of $V(t)$. The fine test must be invariant under integrated site gauges fixing the retained vertices, after the corresponding rotation of the isotropic auxiliary noise. All the tests below have this property since the origin is a retained vertex. The later draws given $V$ are independent of the earlier variables, and integrating by parts in each of them gives the $b_i^+$ term. Finally apply the ordinary marginal identity with $b_i$ to the conditional expectation. This proves (10). For Lipschitz cutoffs one may use weak derivatives or smooth approximation. Include any smooth function of $V_*$ of modulus at most one in $D$. Its derivative in the full variation vanishes. Extension to bounded measurable multipliers of $V_*$ follows by density.

Let $M_0$ be the polylogarithmic width from Section 4 of the blocked-marginal calculation. Split $Z_i$ by the **time indices of its terms**. Retain the sum $Z_i^0$ of the terms within $C M_0$ intermediate units of the time slice. This is a restriction after differentiation. Truncating the direction in (8) before differentiation would create spurious boundary gradients. Define
\[
        \Theta_i=b_i+b_i^+ + Z_i^0-\mathbb E[Z_i^0\mid V].
\]
For tests bounded by an absolute constant whose fine dependence, given $V$, is through that time slice and its auxiliary noise, (10) gives
\[
                        \mathbb E\dot D=\mathbb E[D\Theta_i]
                                             +\text{negligible error}.
 \tag{11}
\]
Indeed the slice in the free variables lies in a slab of fixed width in intermediate units. Apply the first consequence of (12) in the blocked-marginal calculation to each distant summand, conditioning also on the later draws and the noise when represented in the free gauges. These additional variables can be taken independently of the earlier free variables given $V$. The summands have the required local and polynomial bounds. There are only polynomially many, and the error estimate is uniform over the terminal multipliers of modulus at most one. This last uniformity gives the conditional version of (11) given $V_*$ with error negligible in $L^1$.

## 4. A second Poincaré estimate for the near score

We prove
\[
       \mathbb E\operatorname{Var}(Z_i^0\mid V)
       \ \le\
       P\left(\frac1r+r d_V^2+\frac{r h^2}{B}
                           +\frac{r h^6}{B^2}\right)+o(1)=o(1).
 \tag{12}
\]
Here $d_V=B^{2\zeta}h^{1/3}g$ with $\zeta>0$ sufficiently small as in (5) of that calculation. The last implication uses (3). In particular $h^4/B$ tends to zero by a power. By (2) there and (7) here, (12) implies $\sum_i\mathbb E|\Theta_i|^2\le C$. Bounding the derivative of the near score on the whole small region just by its radius $P h^2/\sqrt B$ would instead give a cost $P r h^4/B$, which can grow.

Work on the typical restricted conditional law of Section 4 there, with a slab containing the active terms and extra margins of several $M_0$ and a good exterior collar. All statements below use (7)–(12) there and the same notation $u$ for free residual variables. The number of cells in this slab is at most $P r^3$. Its core and margins are inside the box of simultaneous estimates. We use the following bounds.

**Local mean.** For $\mu=\mathbb E_\Omega u$ in the restricted law,
\[
              |\mu[x]|\le P(d_V+h^3/B)
 \tag{13}
\]
for all cells away from the outer margin. To see this, Poincaré gives variance at most $P/B$ for each individual log coordinate in the whole list $z$. Its row in $u$ has bounded norm up to $P$ by the interpolation. For any given elementary term in $\mathcal E$, each derivative in its bounded list of log arguments differs in expectation from its value at the mean logs by at most $P/B$. Use Taylor to second order in these arguments, including any fixed boundary coordinates. The link list is affine in the free variables on this region. In a bounded cell patch there are $O(h^4)$ such terms, each link has bounded incidence and the operator norm from free variables to the whole log list in second norm is at most $P h$, by (5) of the action calculation. Thus cellwise
\[
     \big|\mathbb E_\Omega\nabla_{u[x]}\mathcal E
                   -\nabla_{u[x]}\mathcal E(\mu)\big|\le P h^3/B .
\]
The gradient of $\mathfrak p/B$ satisfies the same upper bound in magnitude by its individual derivative bounds. The cutoff integration by parts used for (15) of the blocked-marginal calculation gives negligible mean for $\nabla\mathcal S/B$, including all these components. Indeed typical exteriors ensure negligible conditional probability outside the half balls. Hence $\nabla_{u[x]}\mathcal E(\mu)$ is bounded by $P h^3/B$.

At zero interior variables and fixed boundary the energy gradient is bounded by $P d_V$ away from the boundary and by $P(d_V+d_F)$ at the boundary, by (10) there. The difference to the gradient at $\mu$ is the integrated Hessian on that segment applied to $\mu$. This is still a fixed-range matrix with spectrum between $1/P$ and $P$, by (11) there for the energy alone. Its block inverse has row sum at most $P$ and an exponentially small tail beyond the margin, by the geometric series and the polynomial number of cells in distance shells. This proves (13).

**Local gradient.** Write $A_x=\partial_W(\mathcal E_x+\mathfrak p_x/B)$. We claim
\[
       |\mathbb E_\Omega \nabla_u A_x|
                                \le P(r^{-1}+d_V+h^3/B).
 \tag{14}
\]
The direction $W$ in (8) does not depend on $u$. The same Taylor argument as for (13) applies to the derivative of the elementary energy terms in $W$, since the link velocities are bounded and each term has boundedly many arguments. This replaces the expected gradient by the gradient at $\mu$ with error $P h^3/B$, also bounding the elementary prefactor derivatives divided by $B$. Now use (10) of the blocked-marginal calculation with $W$ obtained from its local terminal values by interpolation. These terminal values have bounded norm in every fixed cell neighborhood. The gradient at $\mu$ differs from the flat value by at most $P(d_V+h^3/B)$ by (13). At flat data, if $W_J$ is constant on the relevant patch then $\nabla_u\partial_W\mathcal E_x=0$. Indeed its lifted links at stride $d$ are $d/h$ times the constant profile. Both the linear curl and all the linearized transition defects vanish, term by term, including across the boundary of the group assigned to $x$. In (8), $W_J$ differs by at most $C(d_V+r^{-1})$ from a constant on the patch by (6) and the log differential. This proves (14).


**Fluctuation of the gradient.** On the same region we have the pointwise estimate
\[
                         \|\nabla_u^2 A_x\|_{\rm HS}\le P h .
 \tag{15}
\]
Fix an input stride $d\le h$ in a local group, taking the levels $d,2d$ together for a transition. Its contribution to this Hessian has the form $T^{\mathsf T} L T$, with $T$ the map to the corresponding list of link logs in a bounded cell patch. The matrix $L$ of elementary third derivatives contracted with the log velocities has norm at most $C d/h$ by bounded incidence and (8). This includes the log factors $\mathfrak p/B$. To estimate the Schatten fourth norm of $T$, split its domain by strides $s\ge d$ of its free input variables. At stride $s$ the rank is at most $C(h/s)^4$ and the operator norm at most $C s/d$, by composing the interpolation bound in the second norm. Hence the Schatten fourth norm on that summand is at most $C h/d$. The triangle inequality costs at most a polylogarithm. Schatten Hölder now gives
\[
                   \|T^{\mathsf T} L T\|_{\rm HS}
                       \le \|T\|_{S_4}^2\|L\|\le P h/d .
\]
Summing the strides proves (15). Using only the Euclidean norm on each link row separately can lose a power of $h$.

Apply the conditional Poincaré inequality separately to every component of $\nabla_u A_x$ and sum. By (14)–(15) this gives
\[
         \mathbb E_\Omega|\nabla_u A_x|^2
                 \le P\left(r^{-2}+d_V^2+h^6/B^2+h^2/B\right).
\]
The first power of $1/B$ in the fluctuation of the gradient is important. Apply Poincaré again, now to $Z_i^0=(\sqrt B/r)\sum_{\rm near}A_x$. The gradients have bounded overlap as vectors indexed by the free cells. Their expected squared norms thus cost at most $C P r^3$ times the last bound, before the factor $B/r^2$. This proves (12) inside the conditional product. For the unrestricted law use the second consequence of (12) of the blocked-marginal calculation. Stability of means at the slab margins and the polynomial bounds on the exact score make the additional error negligible. This completes the conditional variance estimate.

## 5. Return to the time-zero response

Use
\[
       Y=\sqrt B\, H_0(V)\operatorname{Im}P_\square\,\bar H_0(V)
\]
on the active set. The origin is the retained base of the square and $H_0$ is the smooth intermediate frame there. This is the explicit frame dependence mentioned in (10). With negligible joint failure we have
\[
                C=1,\qquad \dot C=0,\qquad
          O=\cos|Y|,\qquad \dot Y=c_i+o(1).
 \tag{16}
\]
Here and below the little-oh in good-set bounds is deterministic.

To prove this, first work in the inherited bare frames of Section 2 of the blocked-marginal calculation. By Section 5 of the spatial test, using the run estimate up to $m$ and $m\log^3 B=o(B)$, all the actual and noisy spatial iterates are within $P\sqrt{m/B}$ of 1 except on a negligible event. The sharper bound there at stride $d$ is $P\sqrt{d/B}$. The short initial lengths also have negligible probability. The common cutoffs (5) are consequently one with a margin.

We need the same small-link property in the residual gauges used for (8). At the intermediate vertices these gauges differ from the bare frames by a common rotation and errors at most $P\sqrt{m/B}$ by (4) of the blocked-marginal calculation. At the next finer grid, each new vertex lies at distance at most four tree links from a retained one. In the inherited frames each of those links is within $P\sqrt{m/B}$ of 1, and in the prescribed gauge within $P(d_V+d_F)$ of 1 by the local log bound. Telescoping on the tree path changes the comparison of the gauges by at most the sum of those errors. Summing over all $J$ scales shows that the gauge rotations to the residual representation are uniformly within
$P(\sqrt{m/B}+d_V+d_F)$ of one common rotation. The spatial averaging maps are equivariant and the auxiliary noises may be rotated along with the original links by independence and isotropy. Thus all the noisy spatial iterates in the residual representation remain uniformly small, by a negative power of $B$, in the required cones.

In the retained frame $W_J$ on the cone is $r w$ up to $O(d_V)$ by (8). The profile $r w$ there is affine in a transverse coordinate for the links in direction 2. Interpolation reproduces this slope exactly with scale $1/h$. Hence on time zero the lifted **left angular velocity** is
\[
    g\,\frac{16}{m}\frac{x_1}{m}\mathbf1_{\mu=2}c_i+o(g/m)
 \tag{17}
\]
in bare coordinates. The log-to-left conversion contributes a relative error bounded by $P(d_V+d_F)$ in this scale. The initial noisy links receive the same velocities since the noise is rotated on the left as well.

Propagate (17) through the $K-2$ spatial steps. At a small field the derivative differs in sup operator norm from the flat derivative by at most $C$ times the local link chord maximum. The sum of these errors tends to zero by the preceding negative-power bounds. The absolute row bounds $5\cdot 2^j$ for flat derivative products in three dimensions and the perturbation argument of the spatial test therefore give a final error $o(g)$. The flat response of the square to the main term has curl $16g/m^2$ times the normalized face-map row sum $4^{K-2}$, which gives $g$ in direction $c_i$. The additional derivative of the explicit root frame is bounded by $C g$ before multiplication by $\sqrt B|\operatorname{Im}P_\square|$: each frame path has length $O(r)$ and the intermediate generator is $O(g/r)$. This contributes $o(1)$ in (16). At the evaluation point in fixed gauges, $H_0(V)$ composed with the inverse chosen frame at the retained origin is the identity on the unit event. This proves (16) with the stated orientation.

All first derivatives used in (11) have at most polynomial bounds on the exceptional event, in fixed moments if needed. This follows from the smooth extensions for the velocity and the frames, the bounded local derivatives over $O(\log B)$ steps on the active charts and the minimum length cutoff. Thus the exceptional set gives a negligible contribution, also in the $L^1$ conditional version of (11).


## 6. Conditional variance and transfer

For clarity we give the conditional argument with the approximate identity. Use conditional expectation $E_*$ given the full final $V_*$. Set $G(y)=\cos|y|$ and $A_*=1+\sum_i E_*|\Theta_i|^2$. The mean of $A_*$ is bounded. For the vector
\[
       L(y)=\tfrac12\sin(2|y|)\,y/|y|
\]
use the smooth extension at zero. It has bounded derivative and
$|L|\le|\sin|y||$, $\operatorname{div} L\ge 1-2\sin^2|y|-2|\sin|y||$.
Apply (11) to $C L_i(Y)$ for each direction and sum, identifying $c_i$ with the coordinate basis. By (16) and conditional Cauchy–Schwarz, with $p_*=E_*[C^2\sin^2|Y|]$,
\[
          1-2p_*-2\sqrt{p_*}
                      \le\sqrt{A_*p_*}+o(1)+e_* .
 \tag{18}
\]
Here $e_*$ denotes a changing error of negligible mean absolute value, using the conditional identity following (11). For fixed $\delta$, outside a set of probability at most $\delta$, one can impose $A_*\le C'/\delta$ and take every such error in the finitely many identities below arbitrarily small for sufficiently large $B$. In particular (18) implies $p_*\ge c\delta$ there.

Let $\psi_i=C\,\partial_i G(Y)$ and
$Z=\sum_i(\Theta_i\psi_i-\dot\psi_i)$, differentiating each summand in its corresponding direction. By (11) on $\psi_i$ and $O\psi_i$ and (16),
\[
   E_* Z=e_*,\qquad E_* Z^2\le C'A_*+e_*,
          \qquad E_*[O Z]=p_*+o(1)+e_* .
\]
Use the bounded derivatives of $G$ and the polynomial bounds on the negligible exceptional set for the second inequality. Conditional Cauchy–Schwarz now yields $\operatorname{Var}(O\mid V_*)\ge c'\delta^3$ on the indicated high-probability set. The Gaussian noise is independent of the full lattice history in the original variables. By (4) and Gaussian Poincaré,
$\mathbb E[\operatorname{Var}_\xi O\mid V_*]\le C/m$ pointwise. Subtracting gives (1).

The only conditioning variable needed for (1) is $V_*$. The estimates may be passed to the time vacuum at fixed $B$ and spatial periods. In detail, first condition on a finite time cylinder of $V_*$. The conditional identities and error bounds used in (18) hold for this coarser conditioning as well, with the same constants. At fixed cylinder the conditional first and second moments of $f$ pass to the limit: the last kernels at the specified links have continuous densities bounded above and below by positive constants at fixed parameters, and all numerators are integrals of bounded continuous local tests. Weak convergence of periodic local laws gives uniform convergence in the finite cylinder argument by compactness and equicontinuity, also for the denominators. Use the closed lower-threshold event in (1) and then exhaust time by increasing cylinders using martingale convergence. A fixed reduction of the threshold constant is harmless. For (2) only the unconditional variance floor in the vacuum is necessary.

Finally the one-bond Gaussian smoothing estimate of w-3e71, *Noisy planes I* and *IV*, in the form of Section 3 of [the slice calculation](slice.md), bounds the mean square change between neighboring slices by $\operatorname{Lip}(O)^2/B$. It applies to the gauge-invariant smoothed observable on ordinary periodic tori and then in the vacuum. By (4) this gives the Dirichlet bound in (2). Center $f$ against the vacuum, use its order-one variance and spectral positivity, and take the negative logarithm of the resulting Rayleigh lower bound on the neutral vacuum-orthogonal operator norm. This proves the gap statement. The mechanism avoids the $m^2/B$ error of paying the fluctuation score on an entire four-dimensional box.

`bridge_checks.py` checks the lifted nonlinear spatial response, including an example with response $7/8$ if the interpolation margin is one site short, a conditional score identity with a nonzero missing term when only the marginal is used, Schatten norm growth in the four-dimensional interpolation and the strict power inequalities in (3). These complement `meso_checks.py` and the checks of the spatial test. They are finite checks, separate from the uniform bounds proved here.
