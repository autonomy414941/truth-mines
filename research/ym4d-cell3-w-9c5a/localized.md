# A connected expansion and conditional concentration through near-quarter-power strides

30 December 2026, w-9c5a. Proof for review. We use the homogeneous periodic 4D SU(2) Wilson lattice with normalized centered 81-shift kernels. This strengthens the range, field neighborhood and conditional bounds of [the first growing polymer estimate](polymer.md). The coordinates and quantitative analytic estimates come from [the interpolated action sandwich](residual.md), hereafter the action estimate. The proof uses an adjusted stationary point, the derivative of a log determinant, and a change outside a small neighborhood of the stationary point which makes partial selections integrable.

## 1. Theorem

Use $B=\beta$, $m=2^K$, $k=1+K$, $K\ge1$, $\kappa_j/B\in[c_0,C_0]$ with fixed positive endpoints. Write $n$ for the terminal lattice volume, $D=147(m^4-1)/15$ for the number of real free coordinates per terminal cell, and $I(V)$ for the integrated density including the unnormalized Wilson factor. There are constants $p,C$ such that the following assertions hold under
\[
       B\ge C m^4 k^p,\qquad
       \min_i L_{i,\rm term}\ge C k^p,\qquad
                      \max_P |1-V_P|\le (C k^p)^{-1}.
 \tag{1}
\]
As in the action estimate, $P$ in bounds denotes a positive polynomial majorant in $k$, allowed to increase at a fixed number of steps. It is never a positive power of $m$. The exponents in (1) may be increased in the proof. Constants and polynomials depend only on $c_0,C_0$.

Use the residual gauges (6) of the action estimate, with $r$ the free coordinates and $z$ the full link logarithms. There is a unique small adjusted center $b$ defined in (7) below, and a unique absolute minimum of the classical constrained energy in the prescribed gauge, which can differ from $b$. Define
\[
 \begin{split}
     \mathfrak p(r)&=
         \sum_{j,e}\log\frac{g(\kappa_j)}{g(\kappa_j|M_e|)}
                  -\sum_{\rm free}\log
                            \left(\frac{\sin |z_e|}{|z_e|}\right)^2,\\
     S_{\rm eff}(r)&= B\mathcal E(r)+\mathfrak p(r)
                                +\tfrac12\log\det\nabla^2\mathcal E(r)
                         \qquad\text{near the center}.
 \end{split}
\]
Here $g(t)=e^t/z(t)$ with $z(t)=2I_1(t)/t$ in this scalar formula. Then
\[
         I(V)=
              \left[\prod_{j<K}g(\kappa_j)^{\#\text{links of level }j+1}\right]
              (2\pi/B)^{Dn/2}(2\pi^2)^{-Dn/3}
                         e^{-S_{\rm eff}(b)} e^{\mathcal R(V)} .
 \tag{2}
\]
The last logarithm has an absolutely convergent connected expansion. Partition the terminal lattice into blocks of side comparable to a polynomial in $k$. The supports of the activities $w_A$ are sets of these blocks, incompatible within a fixed distance. In the periodic block graph let $\tau(A)$ denote the length of a minimum spanning tree. Then
\[
      \sup_a\sum_{A\ni a}|w_A| e^{c\tau(A)+2|A|}
                                \le P\,m^4/B .
 \tag{3}
\]
The connected logarithm has the corresponding anchored bound and exponential decay of the effect of distant changes in the data, in the block metric. In particular the block length grows only polynomially in $1+K$. The bounds in (1) can make the right side of (3) arbitrarily small.

Here is the conditional result. At any $l\ge1$ distinct input levels take any set $\mathcal P$ of distinct plaquettes on those levels. Let $G_p(r)$ denote the **full quaternion** plaquette in the prescribed residual gauge and put $N=|\mathcal P|$. In the true law conditional on $V$,
\[
         \mathbb E\left[\exp\left(
              \frac{c B}{l}\sum_{p\in\mathcal P}|G_p(r)-G_p(b)|^2
                                          \right)\,\middle|\,V\right]
                                              \le e^{C' N}.
 \tag{4}
\]
This gives all thresholds for deviations of the gauge-invariant chords about their central values. In particular, for arbitrary $u_p\ge0$,
\[
     \Pr\{|1-U_p|\ge |1-G_p(b)|+u_p\ \text{for every }p\in\mathcal P
                                           \mid V\}
            \le\exp\left(C' N-\frac{cB}{l}\sum_p u_p^2\right).
 \tag{5}
\]
At $V=1$ the center is the identity. More generally the central chords are at most $P(\max q(V)+1/B)$, so the unshifted estimate with adjusted constants holds for fixed positive thresholds, and for all thresholds when $P\max q(V)\le C/\sqrt B$. The factor $1/l$ allows for repeated observations of a common ancestry. The result does not charge a rough region independently at each scale.

## 2. Local estimates and the adjusted centers

### Coordinates, reference and norms

Use the smooth reference of the action estimate. For the small terminal fields in (1) only the small-curvature construction of the reference in [the classical estimate](classical.md) is needed. It can be chosen locally and consistently. On each cell the spectral projection there is determined by the corner transports, with the same projection on common faces. At a sampling point use a corner with largest interpolation weight, ties in fixed coordinate order, projecting its coordinate unit vector to the line and normalizing. At flat data the projection norm is bounded below by $1/4$ for this choice, and the same holds with a smaller positive bound on this small-field neighborhood. Zero-weight coordinates are irrelevant on a face. This gives site frames consistently on all grids, depending only on a bounded neighborhood, with the single corner coordinate at the original vertices. Coincidence of terminal links in a region gives coincidence of references away from its fixed boundary. Terminal gauge changes give consistent orthogonal changes of variables on the free triples. To estimate derivatives in $r$, the local radial frames of (4) of the action estimate may always be used.

Every term in the energy or the elementary logarithms in $\mathfrak p$ depends on free cells within a fixed terminal distance. Denote the sum of energy terms assigned to a cell by $\mathcal E_x$ and similarly for other grouped functions. For a vector of free coordinates use $\|r\|_{\infty,2}=\max_x|r_x|$, the maximum of cell Euclidean norms. Matrix block norms below are Euclidean operator norms between cells. The sum of their row bounds does not contain a factor $D$ when the matrix has fixed cell range.

We collect consequences of Sections 2–4 of the action estimate. In a sufficiently small inverse polynomial ball of $\|r\|_{\infty,2}$ and terminal chords, the following hold with polynomial bounds.
* The Hessian of $\mathcal E$ has spectrum in $[P^{-1},P]$ and fixed cell range. Each local group of squared defects $\frac12\|F_x\|^2$ has $\|F_x\|\le P(\max_{\rm loc}|r|+\max_{\rm loc}q(V))$. Derivatives through order five of $F_x$ as multilinear maps to the second norm have polynomial bounds. The third tensor of $\mathcal E_x$ has Hilbert–Schmidt norm at most $P\sqrt D$. Each scalar log-link row is linear with norm at most $P$.
* The same estimates on defect arrays and derivatives hold for a group of plaquette differences at any single intermediate level. The linear term there uses $\|d z_j\|_2\le P\|r\|_2$ at that level from the flat interpolation proof. The passage to a small background uses the two fourth norms as in (11) of the action estimate. If all levels are included this costs at most an extra polynomial. At a single plaquette, all fixed-order derivatives are sums of a bounded number of products of link rows with bounded coefficients. In particular their Hilbert–Schmidt norms through order four are at most $P$.
* On this ball, the local derivatives of $\mathfrak p_x$ through order three have bounds $P D$ in operator norm. In fact there are at most $C D$ elementary terms in the cell, each with fixed link incidence. Near a unit mean, the derivatives in the length of $\log g(\kappa\rho)$ through fixed order are uniformly bounded. This follows by writing derivatives of $\log g$ as cumulants of $1-\cos\theta$ under the polar density, using its moments $O_j((1+\kappa\rho)^{-j})$. The Haar logarithm is smooth near zero.

For the mark estimates we need one stronger bound, with a **constant** rather than a polynomial. For any fixed $r$ in a sufficiently small inverse polynomial ball and arbitrary tangent $v$,
\[
          \frac1l\sum_{p\in\mathcal P}|G_p'(r)v|^2
                           \le C_1\,v^T\nabla^2\mathcal E(r)v .
 \tag{6}
\]
At flat data use the classical lower inequality for each intermediate level with all its faces, linearized at zero. That lower inequality holds for partial histories without a constraint on their end field. Their linearized energies are bounded by the linearized energy of the full history, by nonnegativity of the omitted terms. This gives (6) at flat data. At small data compare both forms in the same local frame on lifted boxes, using the polynomial operator estimates just stated. For the marked form, the difference in operator norm is at most a polynomial times the local smallness bound by the estimates on the first and second derivatives of the face lists. The two forms have fixed range and polynomial cell block bounds. Restrict $v$ to all translated boxes of a sufficiently large polynomial side and average as in Section 4 of the action estimate. The two resulting errors are bounded by $P$ divided by the side, times $\|v\|^2$. Choose the side before the smallness bound so these and the local comparison errors are absorbed by the spectral lower bound. This proves (6), with for example twice the flat constant plus one. This use of flat coercivity prevents paying a polynomial in the threshold exponent of (4).

### Adjusted equations

First take $E=\mathcal E$. Subsequently take the local smooth expression
\[
           E_\theta=\mathcal E-\theta M,\qquad
     M=l^{-1}\sum_{p\in\mathcal P}|G_p(r)-G_p(b)|^2
\]
near zero, with $b$ the unmarked adjusted center and $0\le\theta\le\theta_0$ for a sufficiently small absolute $\theta_0$. Outside the small chart we will replace the marked energy by a lower comparison. Write $H_E(r)=E''(r)$, $C_E=H_E^{-1}$, $T_x=E_x^{(3)}$ and $T=\sum_x T_x$. Define $b_E$ as the small solution of
\[
      E'(b_E)+ B^{-1}\left[\mathfrak p'(b_E)
                    +\tfrac12 T(b_E):C_E(b_E)\right]=0.
 \tag{7}
\]
The colon contracts two slots. This is the stationary equation for $B E+\mathfrak p+\frac12\log\det H_E$. For $E=\mathcal E$ write $b=b_E$. One may also omit the two $B^{-1}$ corrections to define the small classical stationary point for the unmarked problem.

Here are the needed existence and locality details. The marked Hessian retains the spectral bounds for all small $r,b$ by (6) and the second derivative term involving $G_p(r)-G_p(b)$, which has operator norm at most $P\|r-b\|_{\infty,2}$ by the grouped derivative bounds. Its third tensors satisfy (12) of the action estimate since the additional squared-defect list has the same bounds. Each local gradient term in the square brackets in (7) has second norm at most $P D$. For the tensor contraction use the Hilbert–Schmidt norm $P\sqrt D$ and the local covariance block Hilbert–Schmidt norm $P\sqrt D$.

For a fixed-range Hessian with this spectrum, block inverse norms obey
\[
                   \|(H_E^{-1})_{xy}\|\le P e^{-\mathrm{dist}(x,y)/P}.
 \tag{8}
\]
Use the geometric series after scaling by an upper spectral bound. The absolute row sums of these **block norms** are polynomial by the four-dimensional shell count. Differentiating the bracket in (7) in an input cell at distance $s$ gives a bound $P D e^{-s/P}$. For a local derivative of $T$ use the fourth derivative operator bound and the trace over $O(D)$ local indices. For a derivative acting on $C_E$ use $-C_E(\partial H_E)C_E$ and (8). The same estimates apply to dependence on the local vectors used in the mark center $b$.

It follows that the bracket derivative has norm at most $P D$ in both the second norm and $\|\cdot\|_{\infty,2}$. The uncorrected Hessian varies by at most $P\|\Delta r\|_{\infty,2}$ in these operator norms on a fixed small ball, by (11) of the action estimate and bounded overlap. In that ball solve (7) by subtracting its left side multiplied by $H_E(0)^{-1}$. This is a contraction in $\|\cdot\|_{\infty,2}$ on a sufficiently small inverse polynomial ball, using $B\ge P D$ with a sufficiently large polynomial. At zero the unmarked energy derivative is bounded by $P\max q(V)$ by the reference cost. The bracket is zero at entirely trivial data by color invariance. For this last assertion on the periodic lattice one must control remote holonomies. We use a bound that allows the covariance to depend on distant data.
\[
            \|b\|_{\infty,2}+\|b_{E_\theta}\|_{\infty,2}
                            \le P\,[\max q(V)+D/B].
 \tag{9}
\]
Use the full $P D$ bound for the bracket at zero, and the marked gradient perturbation there bounded by $P\|b\|_{\infty,2}$. The uncorrected classical solution has bound $P\max q(V)$. The contraction gives uniqueness in the small ball, and the derivative of the left side has a spectral lower bound $P^{-1}$ there. The two smallness parameters in (1) can make (9) smaller than any prescribed inverse polynomial. At $V=1$ the unmarked adjusted center is exactly zero by the simultaneous color symmetry.

If the terminal field has flat plaquettes but nontrivial holonomies, a stronger chord estimate than (9) requires a separate argument. We will give the uniform bound needed for (5) in Section 8. No exact locality of the inverse is used. For separated data changes, the stationary solutions have exponential dependence with a polynomial length, as shown in Section 7.

## 3. Treating rough configurations without an unstable expansion

Fix $s$ inverse polynomial, chosen small as detailed at the end. All centers used below are much smaller than $s$, by further inverse polynomial factors. Choose a fixed stencil around each cell containing all variables on which its elementary terms depend and the neighborhoods for the local face comparison. All stencils can be enlarged a fixed number of times.

### Paying for the marks

For the marked problem use the following extension of the small smooth energy. Group the summands of $M$ by the cell $x$ of the plaquette base, calling the result $M_x$. At each such cell choose a cutoff $\omega_x$ equal to 1 if all needed $|r_y|\le4s$, zero if any $|r_y|\ge8s$, between 0 and 1 and Lipschitz with constant $C/s$. Choose $\upsilon_z\in[0,1]$ for each energy cell, equal to 1 if some marked cell $x$ in a fixed large neighborhood has $\omega_x<1$, and zero when the same tested norms are all $\le3s$. One can take a ramp from $3s$ to $4s$ of the relevant maximum. It is zero if no such marked cell occurs. Define
\[
              \widehat E_x=(1-C_2\theta\upsilon_x)\mathcal E_x
                                         -\theta\omega_x M_x .
 \tag{10}
\]
It agrees with $(E_\theta)_x$ on the small ball of interest. On the entire physical domain, with the fixed constant $C_2$ sufficiently large,
\[
                         \sum_x\widehat E_x\le \mathcal E-\theta M .
 \tag{11}
\]
Indeed the unweighted sum of squared chords at all required faces in one cell at one level is bounded by the classical lower inequality applied to that set of faces. Their backward neighborhoods fit inside a fixed terminal neighborhood. Sum over the levels with the weight $1/l$. For the subtracted center plaquettes in $M_x$, the sum of their squared chords in a cell is at most $P(\max q(V)+\|b\|_{\infty,2})^2$ by the local defect estimates. If $\omega_x<1$, some needed $|r_y|>4s$. Its local energy is at least $s^2/P$ by (7)–(8) of the action estimate. By making the center bound sufficiently small this pays for the center chords as well. The neighborhoods in this argument have a constant overlap bound, giving (11). Take $\theta_0$ small enough that $1-C_2\theta\ge3/4$.

### Radial compression and the chart boundary

Write $\bar b=b_E$ for the center currently used, and $E$ for the corresponding smooth local energy near that point, equal to $\mathcal E$ or $E_\theta$. Change variables in each cell to
\[
                   r_x=\bar b_x+\Phi(y_x).
\]
The radial map $\Phi$ is identity up to radius $s$. From $s$ to $2s$ map the radius linearly onto $[s,8\sqrt D]$ preserving directions. This covers the full physical chart by the bound on free $r$ in the action estimate. The logarithm of its Jacobian is bounded above by $C D\log(C D/s)$, by multiplying the radial slope and the $D-1$ tangential factors. At radii greater than $2s$ set $\Phi=0$ for evaluating functions and put the Jacobian factor zero. Let $\psi_x(y)$ equal $y_x$ radially truncated at radius $s$.

The free chart indicators $|z_e|\le\pi$ will be inserted together with the sine factors. For the energy comparison outside these indicators add to $\widehat E_x$ a penalty
\[
      \Pi_x= |y_x|^2\mathbf1_{\{|y_x|>2s\}}+
                      s^2 \zeta(\max_{e\ {\rm free\ in}\ x}|z_e|),
\]
where $\zeta$ is a Lipschitz ramp from zero at $\pi$ to one at $3\pi/2$, constant beyond the endpoints. The penalty vanishes on the physical integration domain. Without any chart penalty a free logarithm $2\pi\mathbf i$ on one finest edge at otherwise trivial data can have zero action despite its nonzero coordinate. The prescription on the trees still holds outside the chart by the real linear equation (6) of the action estimate. If all free logarithms in the needed neighborhoods have length at most $3\pi/2$, the local converse (7) there still applies. In its inductive proof predicted logarithms are small and the actual exponential is close to the prediction. In this enlarged ball a sufficiently small chord to 1 still forces the logarithm to be small. The tree logarithms are given by the recurrence itself, starting at the terminal level.

Define on the whole Euclidean space
\[
 \begin{split}
        P_x(y)&=\widehat E_x(r)+\Pi_x-E_x(\bar b)
                                         -E_x'(\bar b)[\psi(y)],\\
        Q_x(y)&=\tfrac12 E_x''(\bar b)[y,y],\qquad
                  Q(y)=\sum_x Q_x(y)=\tfrac12 y^T H_E(\bar b)y .
 \end{split}
 \tag{12}
\]
We construct a lower comparison $\underline P_x\le P_x$ with
\[
 \begin{split}
     |\underline P_x|+|Q_x| &\le P\sum_{z\ {\rm near}\ x}|y_z|^2,\\
            \sum_x\underline P_x&\ge P^{-1}\|y\|^2,
                      \qquad Q(y)\ge P^{-1}\|y\|^2 .
 \end{split}
 \tag{13}
\]
The polynomials in (13) are independent of $1/s$ as long as $s$ is below a fixed inverse polynomial and the centers satisfy the smallness requirements relative to $s$.

### A bounded comparison and an annulus

In (12) replace $\mathcal E_x$ in (10) by $\min(\mathcal E_x,L_0s^2)$, where $L_0$ is a sufficiently large polynomial, to define $\underline P_x$. On a neighborhood where every $|y_z|\le s$, there is no cap, the chart penalty vanishes, $\Phi(y)=\psi(y)=y$ and $\widehat E_x=E_x$ at the point of evaluation. Use the uniform second derivative bound and Taylor expansion for the first line of (13). If some nearby $|y_z|>s$, the cap and the truncated linear and constant terms are bounded by $P s^2$, as is $\omega_x M_x$ since it only occurs with the actual coordinates in its support bounded by $8s$. The other penalty is at most $|y_x|^2+s^2$. This proves the first line in all cases. On an entirely small input $y$, summing the second-order Taylor formula gives the lower bound by the spectral estimate along the segment.

Here are details when some cell is large. Let $\mathcal D=\{x:|y_x|>s\}$, $S_t$ its $t$-neighborhood in terminal cells and $r_0$ a fixed radius large enough for the following local comparisons. Denote the capped positive cost by
$A_x=\min(\mathcal E_x,L_0 s^2)+\Pi_x$. We use two local inequalities.
\[
 \begin{split}
    |y_x|^2 &\le P\sum_{z\ {\rm near}\ x}A_z+P\|\bar b\|_{\infty,2}^2,\\
    \omega_x M_x&\le C_3\sum_{z\ {\rm near}\ x} A_z
                         +P(\max q(V)+\|b\|_{\infty,2})^2 .
 \end{split}
 \tag{14}
\]
For the first, the case $|y_x|>2s$ is covered by the first penalty. Otherwise $|y_x|\le|\Phi(y_x)|$. A saturated cap, a free logarithm beyond $3\pi/2$, or a local energy above the converse threshold pays for $4s^2$. If none occurs, apply the local converse to $r$ and subtract the center. For the second, if there is a saturated cap in the needed neighborhood, take $L_0$ above the polynomial bounding $\omega_x M_x/s^2$. If none occurs the local classical inequality on actual group fields applies exactly as for (11), independently of chart representatives. Thus $C_3$ is a **constant**. All the needed neighborhoods have fixed radius and bounded overlap.

Sum over $S_t$, using (14) on the interior and taking $\theta_0$ smaller to absorb the negative marks by the retained positive terms. In a fixed-width boundary layer use just the absolute bound of (13), or bound the neighboring capped costs there by $P\sum_{\rm near}|y|^2+P e_0^2$, where $e_0=\max q(V)+\|\bar b\|_{\infty,2}+\|b\|_{\infty,2}$. For this last bound use the smooth defect estimate where all coordinates are small and the cap otherwise. The subtracted constant and linear terms per cell cost at most $P(e_0^2+e_0 s)$. Hence
\[
    \sum_{x\in S_t}\underline P_x
      \ge P^{-1}\sum_{x\in S_{t-r_0}}|y_x|^2
        -P\sum_{\rm collar}|y_x|^2
        -P(e_0^2+e_0s)|S_{t+r_0}| .
 \tag{15}
\]
All collars have fixed width after increasing $r_0$. On the complement compare to the entirely small field obtained by zeroing $y$ on $S_t$. Its total comparison energy has the small-field lower bound. Differences or omitted terms cost at most $P$ times the squared norm in the collar by the first line of (13). Average these estimates over integer $t$ between $W$ and $2W$, with $W$ a sufficiently large polynomial. Collar errors are at most $P\|y\|^2/W$ by counting, and $|S_{t+r_0}|\le C W^4|\mathcal D|\le C W^4 s^{-2}\|y\|^2$. Choose $W$ first, then require $e_0/s$ sufficiently small by an inverse polynomial. This proves (13), including neighborhoods covering the entire torus.

For the uncorrected classical stationary point in the unmarked problem use this argument with that point as center. On the physical domain all penalties vanish and the linear subtraction sums to zero by stationarity. The total energy differs from its central value by at least $P^{-1}\|y\|^2$. This proves the claimed global uniqueness in the prescribed gauges. For the adjusted centers the linear terms instead cancel with those in the integration weights, as used next.

## 4. Exact factors and partial selections

Partition terminal axes into intervals of lengths in $[L,2L)$ with the final excess absorbed. The products are the large blocks $B_a$. The side $L$ is a sufficiently large polynomial chosen below. For $\mathcal B_z$ the forward terminal cube of $L^4$ cells starting at $z$, set
\[
            w_{ax}=L^{-4}\sum_{z\in B_a}\mathbf1_{x\in\mathcal B_z},
      \qquad
      U_a=\sum_x w_{ax}(P_x-Q_x).
\]
The weights sum to one at each $x$. All terms of a factor at $a$ are supported on a set $L_a$ of at most $P D$ real coordinates in a fixed neighborhood in large blocks. The supports have fixed overlap. By (13),
\[
               Q+\sum_a t_a U_a\ge P^{-1}\|y\|^2
                             \qquad(0\le t_a\le1).
 \tag{16}
\]
To see this, replace each $P_x$ by the lower comparison and write the result as the average over $z$ of the local sums on its cube with the common mixing coefficient at its owning block. For each of the two forms compare the cube sum to the whole sum at $y$ zeroed off the cube. By (13) only a fixed-width collar costs anything and the average cost is at most $P\|y\|^2/L$. The average restricted squared norm is exactly $\|y\|^2$. Increasing $L$ proves (16). This use of cube mixing avoids assuming that individual differences $P_x-Q_x$ have a sign.

Abbreviate $H=H_E(\bar b)$, $\mathcal C=H^{-1}$, $T_x=E_x^{(3)}(\bar b)$, and define
\[
   V_a=B U_a-\tfrac12\sum_x w_{ax}(T_x:\mathcal C)[\psi(y)] .
\]
Here the bracket is evaluation of the resulting covector on $\psi(y)$. Put
\[
 J_a=
  \prod_{x\in B_a}
  \left[
     \mathbf1_{\rm chart,x} \,{\rm Jac}\Phi(y_x)
     \exp\big(-\mathfrak p_x(r)+\mathfrak p_x(\bar b)
                                +\mathfrak p_x'(\bar b)[\psi(y)]\big)
  \right],
         \qquad F_a=J_a e^{-V_a}-1 .
 \tag{17}
\]
Use the continuous sine-squared factors with zero extension at and beyond their principal chart boundaries. Here $\mathbf1_{\rm chart,x}$ restricts the free logarithms assigned to $x$ and $|y_x|\le2s$. Use the Jacobian only on this support. The grouped $\mathfrak p_x$ uses the elementary normalizers and free Haar factors assigned to $x$. There are no fractional powers of a chart indicator or a vanishing Haar density.

For $\mu$ the Gaussian of covariance $\mathcal C/B$ define
\[
                         Z_E=\mathbb E_\mu\prod_a(1+F_a).
 \tag{18}
\]
On the chart the linear terms sum to $(B E'+\mathfrak p'+(T:\mathcal C)/2)[\psi]=0$ at $\bar b$ by (7). The remaining quadratic from the Gaussian cancels the subtractions in $U_a$. Thus the physical integral with $\widehat E$ in the exponent equals the right side of (2) with $S_{\rm eff}$ evaluated for the smooth $E$ at $\bar b$ and $Z_E$ in place of $e^{\mathcal R}$. This is an equality for both comparisons, including the modified marked integral. For the unmarked problem it is exactly the desired integral.

## 5. Product bounds

There is a polynomial $P$ such that with $u=P\sqrt{D/B}$, for arbitrary distinct sets $S$ of large blocks,
\[
       \mathbb E_{(1+\epsilon)\mathcal C/B}\prod_{a\in S}|F_a|
                   \le(C u)^{|S|},\qquad
                |\mathbb E_{\mathcal C/B} F_a|\le C u^2 .
 \tag{19}
\]
One may take $0\le\epsilon\le D^{-2}/P$ in the product bound, with the polynomial sufficiently large. The singleton estimate also holds with that inflation. We choose $p,C$ of (1) sufficiently large that $u$ is small. We detail the proof because exponentiating the absolute values of all individual cubics would give a different stride power.

### A regular block

Call a factor regular if $|y_x|\le s$ on all its support cells. In particular the cutoffs there are inactive. Set $X=\sqrt B\,y$, with covariance $(1+\epsilon)\mathcal C$. In this section both cell and block sums extend only over the fixed support of the current factor. On this regular region the leading term of $V_a$ is
\[
    \frac1{6\sqrt B}\sum_x w_{ax}
        \big(T_x[X,X,X]-3 (T_x:\mathcal C)[X]\big).
 \tag{20}
\]
The subtraction is exact and comes from the stationary equation, including for the marked energy. For a centered Gaussian with covariance $\mathcal C$ this is the Gaussian cubic with its linear contraction removed. Its second moment is bounded by $P D/B$ using (12) of the action estimate and the covariance norm. Indeed only the six pairings between the two copies remain for the corrected cubic. The slight inflation adds a linear discrepancy of size at most $P\epsilon D/\sqrt B$ in second mean by the uncorrected trace bound. For any fixed finite $h\ge2$ the same $O_h(P\sqrt{D/B})$ bound holds in $L^h$ by Gaussian polynomial hypercontractivity, or by pairing the fixed number of copies of the corrected tensors and using Cauchy–Schwarz on contracted indices. In the latter argument take the next even moment and note that only pairings between distinct corrected copies occur, each bounded by the product of the Hilbert–Schmidt norms.

The Taylor error of degree four and higher on the regular set has $L^h$ norm at most $P_h D/B$. There are at most $P D$ scalar terms, each using boundedly many linear log rows with Gaussian norms at most $P_h/\sqrt B$. The same $P_h D/B$ estimate holds for $\log J_a$ there by its quadratic Taylor bound. Subtracting the odd polynomial (20) thus costs $P_h D/B$ in the exponent, in these norms. The event used here is even in all the variables.

We need a bound after exponentiation. For any fixed $h$,
\[
 \mathbb E\big[\mathbf1_{\rm regular}
                         e^{h|V_a|+h|\log J_a|}\big]\le C_h .
 \tag{21}
\]
For $\log J_a$ its absolute value is bounded by $C$ times the sum of the squares of the finitely repeated link displacements in the support. This positive Gaussian quadratic has expectation at most $P D/B$, and its covariance-weighted operator norm is bounded by that trace. The elementary Gaussian determinant formula bounds its exponential moment at any fixed multiple by increasing (1).

For $V_a$ apply the Gaussian transport argument of Section 5 of the action estimate to either sign, with a fixed multiplier. We include the details with the changed linear term. Use the marginal on $L_a$, of covariance $(1+\epsilon)\mathcal C_{L_a}/B$, where the subscript means compression, and work in $y$ coordinates. On the regular set the Hessian of $V_a$ has operator norm at most $B P s$. The signed expectation satisfies $|\mathbb E[\mathbf1_{\rm regular}V_a]|\le P D/B$ by (20) and oddness. Also
\[
        \mathbb E[\mathbf1_{\rm regular}\|\nabla_y V_a\|^2]
                              \le P(D+D^2/B).
 \tag{22}
\]
For (20) the gradient uses $T_x[X,X]-T_x:\mathcal C$ with a constant multiplier. Its expected squared norm is bounded by $P(D+\epsilon^2 D^2)$ by the two cross pairings and (12) of the action estimate. For the rest use the third-order Taylor bound on the gradient, with $P D$ summands of $L^2$ norm at most $P/\sqrt B$ after the prefactor $B$. This proves (22).

Couple this Gaussian to the density restricted to the regular set and tilted by $\pm h V_a$ as in (17) of the action estimate. The expected squared transport distance is at most $(P/B){\rm KL}$. If the original Gaussian point is regular, Taylor expansion to first order toward the tilted point costs at most $\tfrac14{\rm KL}+P_h(D/B+D^2/B^2)$ in the linear term and $P_h s\,{\rm KL}$ beyond it. If it is irregular, its probability is at most $\exp(-B s^2/P)$ by the dimension and spectral bounds and (1). The exponent at the tilted point is bounded in absolute value by $P_h(B s^3+D s)$ on the regular set, so this exceptional term is negligible. Choose $s$ small for the indicated entropy loss. The variational formula for the logarithm of the tilted integral proves (21) for $V_a$, and Cauchy–Schwarz combines the two bounds. This argument does not bound $|V_a|$ by summing all cubic expectations in absolute value.

It follows for every required fixed $h$ that
\[
    \|\mathbf1_{\rm regular} F_a\|_h\le P_h\sqrt{D/B},\qquad
    |\mathbb E[\mathbf1_{\rm regular} F_a]|\le P D/B .
 \tag{23}
\]
For example use $|e^v-1|\le |v|e^{|v|}$ and $|e^v-1-v|\le v^2 e^{|v|}$, Hölder, and the odd leading term for the second assertion. Only a fixed number of these estimates at fixed exponents will be required.

### A collection of irregular blocks

For any set $I$ all of whose factors are irregular, (16) gives
\[
 \mathbb E\prod_{a\in I}\big(|F_a|\mathbf1_{\rm irregular}\big)
                \le \exp\big(P D |I|-B s^2 |I|/P\big).
 \tag{24}
\]
Here and below an estimate with $I$ empty means the bound 1 for the empty product. On arbitrary supports the Jacobian, the denominator values at the small center, and the two truncated linear corrections cost at most $\exp(P D)$ per factor, because $\log D=O(k)$. The original sine factors are at most one and the log cap loss $\log(g(\kappa)/g(\kappa\rho))$ is nonnegative. Therefore the product is bounded by $\exp(P D |I|-B\sum_{a\in I}\min(U_a,0))$. Minimize $Q$ over extensions of the coordinates on $L_I=\bigcup_{a\in I} L_a$. The resulting form is $Q_I(y)=\tfrac12\langle y,(\mathcal C_{L_I})^{-1}y\rangle$, by the Schur complement. Since the $U_a$ in question are unchanged by extension, (16) yields
\[
                    Q_I+\sum_{a\in I}\min(U_a,0)
                                      \ge P^{-1}\|y_{L_I}\|^2 .
\]
The small inflation allowed in (19) costs only a fraction of this bound. The expanded chart variables may be large, but an irregular factor witnesses a cell with norm above $s$, and cell overlap is bounded. Keep half the penalty and integrate the remaining Gaussian in dimension at most $P D |I|$, with polynomial spectral bounds. This proves (24). One may lose a fixed polynomial in $B,D$ per irregular block and retain the bound with adjusted constants, by (1).

### Simultaneous regular and irregular factors

We use one further fact about separated supports. For families at a sufficiently large **fixed** distance $D_0$ in large blocks, the Gaussian density on their union is bounded by a product of the corresponding marginal densities with covariance inflation at most $\epsilon_0$ and a factor $e^{C |S|}$, where $|S|$ counts the individual selected blocks. Here $\epsilon_0$ can be taken $D^{-4}/P$ or smaller. To see this, use (8) in the cross blocks of the covariance and sum block operator norms over terminal cells with the shell count in four dimensions. The operator norm of the off-family part is at most $P e^{-L/P}$, including when one family is a large union. After dividing by the square root of the block diagonal covariance on each side the same bound holds with a new polynomial. Choose $L$ polynomially large using $\log D=O(k)$. The Gaussian inverse quadratic form is then bounded below by the diagonal one divided by $1+\epsilon_0$. The log determinant and inflation costs are $O(\epsilon_0 P D |S|)\le C|S|$. This proves the fact and allows finitely many successive uses with room in the inflation in (19).

Partition the product integral by the set $I$ of irregular factors. Bound all regular factors within distance $D_0$ of $I$ by the supremum $\exp(P[B s^3+D])$ per factor using the regular estimates before averaging. There are at most $C|I|$ of these. Take $s$ small enough that the sum of the $B s^3$ costs is absorbed by a quarter of the penalty in (24). Discard their support restrictions. The remaining regular indices and $I$ are separated, so decouple these two families by the preceding density bound. Use (24) on $I$. Partition the remaining regular indices into a bounded number of colors with same-color indices at distance more than $D_0$ apart. Apply Hölder across **only these regular** colors. Within each color use the separated density bound once more and (23) at the fixed number of colors as exponent. This gives $C u$ per remaining regular factor. The exponential penalty in (24) pays for the same bound on every irregular and discarded neighboring factor, since their total number is $O(|I|)$ and $B s^2/P$ dominates $P D+\log(2B)$ after (1). Summing over $I$ costs at most $2^{|S|}$. For a singleton combine (23) and (24). This proves (19). Applying Hölder at a fixed exponent directly to the irregular factors could destroy their quadratic stability.

## 6. Connected expansion

In the finite product (18) expand in subsets $S$ of chosen $F_a$. Join the elements of $S$ at distance at most $D_0$, taken even, to get components $S_i$. Increase this fixed distance if needed so their supports of coordinates $L_{S_i}$ are disjoint. Work with $X=\sqrt B\,y$. In the compression of $\mathcal C$ to the union multiply both off-diagonal blocks between $L_{S_i},L_{S_j}$ by $z_{ij}$, leaving the diagonal blocks unchanged. Write $d_{ij}$ for the minimum distance between the two sets of **selected** blocks. Take
\[
                        |z_{ij}|\le e^{\alpha d_{ij}}
 \tag{25}
\]
with fixed small $\alpha>0$. The difference from the original compression, after conjugation by its inverse square root, has norm at most $P e^{-L/P}$. In the separated density argument of Section 5 the bound on each cross block contains the stronger factor $\exp(-L(d_{ij}-C)/P)$ by (8). Use part of it to pay for the weights in (25) and the rest to sum over the disjoint cells. All estimates are independent of the component sizes. We choose $L$ so the normalized error is at most $D^{-A}/P$ with any fixed needed $A$.

Use the matrix logarithm series about the real compression to choose the determinant branch in the Gaussian density. On real $X$ the real part of the inverse form dominates the corresponding real form divided by $1+O(P e^{-L/P})$. The density in absolute value is thus bounded by the real density with this small inflation times $e^{C|S|}$ by the dimension bound. There is a margin in the radii, so the integral of $\prod_{a\in S} F_a$ is analytic on a neighborhood of (25) by domination. Its absolute value is bounded by $(C u)^{|S|}$ by (19).

Expand about zero in these variables and evaluate at all ones. The coefficient of degrees $h_{ij}$ is bounded by
\[
                 (C u)^{|S|}\prod_{i<j} e^{-\alpha d_{ij} h_{ij}} .
\]
It factors over components of the graph of strictly positive degrees. Indeed one may set the other variables to zero before taking these coefficients, so the corresponding Gaussian groups become independent with precisely their own compressed covariances. Define $w_S$ to be the sum of terms connecting all the $S_i$, taking the constant term if there is just one component. Thus (18) is the gas of products of these activities with incompatibility at distance at most $D_0$.

Sum positive degrees on a used edge at cost at most $C e^{-\alpha d_{ij}}$. Mark a spanning tree and sum over arbitrary extra edges at cost
\[
         \prod_{i<j}(1+C e^{-\alpha d_{ij}})\le e^{C'|S|},
\]
using $e^{-\alpha d_{ij}}\le\sum_{a\in S_i,a'\in S_j} e^{-\alpha d(a,a')}$. Realize each tree edge by a minimizing pair and fill each short component with a definite tree of short edges. The original component tree is recovered by contraction. This gives
\[
 \begin{split}
  |w_S| &\le (C u)^{|S|}
          \sum_{\mathcal T\ {\rm tree\ on}\ S}
                \prod_{aa'\in\mathcal T} e^{-\alpha' d(a,a')}
                                   \quad (|S|\ge2),\\
  |w_{\{a\}}| &\le C u^2 .
 \end{split}
 \tag{26}
\]
The second line uses (19), including its signed singleton gain. Through a fixed vertex count sets of size $j\ge2$ with $1/(j-1)!$ and $j^{j-2}$ labeled trees. Leave half the exponent for the tree length and sum each nonroot displacement with cost at most $\sum_x e^{-\alpha' d(0,x)/2}\le C$. This proves (3) including any required fixed extra exponential weight in cardinality, by increasing the constants of (1).

For the logarithm use the usual expansion on ordered lists $A_1,\ldots,A_h$, repetitions incompatible, with coefficient $1/h!$ times the alternating sum over connected spanning subgraphs of the incompatibility graph. The identity follows formally by grouping the hard-core product by components. The absolute numerator is at most the number of spanning trees. Indeed, for a distinct ordering of the edges, group connected subgraphs by the increasing greedy spanning tree. The optional additions are exactly the edges later than their entire tree path, independently, so the signed sum within a class has absolute value at most one.

To justify summation, weight the activities by a sufficiently small exponential in $\tau(A)$ and a further fixed exponential in $|A|$. The sum of the weighted absolute activities times $e^{|A|}$ over $A$ incompatible with any fixed $S$ is at most $C u^2 |S|\le |S|$ by (3). In the tree bound root at $S$ and induct on height. The subtrees at the children use the reciprocal factorial of the number of children, so their sum costs at most $e^{|S|}$. This gives an absolute anchored bound $C u^2$ for the logarithm with the spare weights. The spanning length of the union is at most the sum of the individual lengths plus $D_0(h-1)$, paid by the spare cardinality. The argument permits multiplying all activities by a common scalar of modulus slightly above one and therefore identifies the series with the logarithm at one by its power series at zero. This is the real logarithm of the positive integral. In particular (2) holds with $\mathcal R=\log Z_{\mathcal E}$.

## 7. Locality in the data

The coefficients just constructed depend on the data through the small solutions and inverse matrices. We record the quantitative meaning of locality used here. The data are the terminal links and the list of mark weights $\theta/l$ on the marked faces, including the supports in (10). Suppose two admissible data sets agree within $d$ large-block steps of $S$ including the sites of the stencils there. For $d$ above a fixed constant, the right sides of (26) also bound the respective **differences** of activities, with an additional factor $C e^{-c d}$. For smaller $d$ use the sum of the two bounds. This assertion concerns estimates on function values. No analytic extension in the terminal fields is required.

### Centers and inverses

We give details to track dependence on rank and on $B$. Write $A$ for the left side of (7), as a function of the point of evaluation. Within the small ball the derivative $A'$ is the finite-range Hessian plus a matrix with block bounds $(P D/B)e^{-\mathrm{dist}/P}$. An average along any segment in the ball has an inverse satisfying (8), with a new polynomial. Indeed its finite-range part has the same spectral bounds by convexity of the matrix inequalities. Its inverse by (8) has polynomial row sums even with a weight $\exp(\mathrm{dist}/P')$ for sufficiently large $P'$. The added part has row sums with the same weight at most $P D/B$, so the inverse follows by a Neumann series in this submultiplicative weighted row norm.

Evaluate the two equations at the same small vector. In the unmarked case the local pieces agree where the local data agree. For the trace contraction use
$\mathcal C_1-\mathcal C_2=\mathcal C_1(H_2-H_1)\mathcal C_2$
at the common vector. The middle matrix vanishes off a fixed neighborhood of the changes and has polynomial block norms. Thus the difference of the equation values decays exponentially in terminal-cell distance from the changes with polynomial prefactor. The trace loss $P D$ occurs only with $1/B$. Solving by the segment inverse proves the same bound for the difference of the unmarked centers. In the marked case one uses first this result on the unmarked $b$ entering $M$. The variation of local derivatives due to $b$ has the same decay by the defect and derivative estimates. The same resolvent argument and segment inverse give the assertion for $\bar b$. All convolutions here preserve the estimates with a larger polynomial, by splitting the exponential and using the four-dimensional shell count.

In particular the centers on the supports, the local derivatives of $E_x$ there through order four in operator norm, and the covariance blocks there, differ by at most
\[
                          \xi=P e^{-L d/P} .
 \tag{27}
\]
Losses of a fixed polynomial in $D$ in estimates below are harmless, since $L$ can absorb any fixed multiple of $\log D$. For covariance differences retain additionally $\exp(-\mathrm{dist}(x,y)/P)$ with a larger polynomial, by using half the resolvent decay for the distance between its endpoints. This gives the same small operator bound $P\xi$ after the multipliers (25). Covariance traces and the local derivatives of $\mathfrak p$ may cost an extra factor $P D$. All these statements use coinciding reference frames on the region of agreement. In comparing remote coordinates we may use any fixed identification of each free triple.

### Integrals with close data

We justify the gain in (26) uniformly on (25). Choose $L$ so that $P D^a \xi\le e^{-c d}$ for each of the finite exponents $a$ used below, with room also for the small covariance inflations of Section 5.

First change just the Gaussian with the factors held fixed. Interpolate the two compressed covariances linearly including the multipliers. The absolute density along the segment is bounded as in Section 6 relative to one real endpoint, with an arbitrarily small additional allowed inflation. Differentiating the determinant and inverse form in $X$ costs
\[
                 P \xi\big(D|S|+\|X_{L_S}\|^2\big).
\]
The quadratic is absorbed by another spare inflation of order $D^{-4}/P$ with a fixed polynomial loss in $D,k$ and factor $e^{C|S|}$, by the elementary exponential bound for a positive scalar. Thus (19) gives the desired gain for $|S|\ge2$. For a singleton subtract the odd cubic on the regular region before estimating the derivative. Both the Gaussian density and its derivative are even. The remaining regular term has weighted first absolute moment at most $P D/B$ by the Taylor argument for (23), and the irregular term has (24). This keeps the $u^2$ gain.

Now fix the Gaussian and telescope the factors, allowing a mixture of the two endpoint versions of the other factors. Here is the detailed estimate for this operation.

* On a regular support the event is identical at the two endpoints. The cubic coefficients in (20), including the linear correction, change by at most $P D^a\xi$ for some fixed $a$, before the factor $B^{-1/2}$. The fourth-order Taylor remainders of $B U_a$ change in $L^h$ on this region by at most $P_h D^a\xi/B$, using the fifth derivative for the change in center. The quadratic remainder in $\log J_a$ obeys the same estimate using the third derivative there. For example these bounds follow by applying the operator estimates on the Taylor segments and using $\|\|X_{L_a}\|\|_j\le P_j\sqrt D$ at every fixed moment. The large powers of $D$ here occur only in estimates already multiplied by $\xi$. For the unchanged factors use (23) with no such loss. The marginal used for either endpoint is dominated by its own slightly inflated marginal with an $e^C$ cost by (27) and the spectral bounds. The exponential difference inequality $|e^v-e^{v'}|\le |v-v'|(e^v+e^{v'})$ and (21) give the regular $L^h$ bound $P_h D^a\xi\sqrt{D/B}$ for a difference factor. In a singleton integral subtract its odd difference as well. The inequality for the remaining exponential difference follows by integrating $e^t-1$ between $v,v'$ and using $|e^t-1|\le |t|e^{|t|}$. This gives $P D^a\xi D/B$ after the subtraction.
* For irregular supports bound products using (16) at the first endpoint. An individual switch in $U_a$ changes it on the whole space by at most
\[
                    P D^a \xi(1+\|y_{L_a}\|^2) .
 \tag{28}
\]
Indeed the actual exponentials of the link logarithms are globally Lipschitz, $|M|$ is Lipschitz even at zero, and all energy sums and the cutoffs of (10) cost at most a fixed polynomial in $D,k$. The chart ramp is Lipschitz and the unbounded penalty beyond $2s$ is unchanged. The only polynomial growth in $y$ needed is that of the subtracted quadratic. The absolute value of each chart weight including the linear adjustments is at most $\exp(P D)$ and its change is bounded by $\xi\,\operatorname{poly}(B,D,k)\exp(P D)$. For this use the continuous, Lipschitz, zero-extended sine-squared density at the free boundary, and $0<g(\kappa\rho)/g(\kappa)\le1$ with Lipschitz constant at most $C\kappa$ in $\rho$. The radial indicator and Jacobian depend just on $y$. These estimates do not differentiate a sharp moving indicator.
* Consequently for a mixed irregular family the only extra exponential loss in (24) has logarithm bounded by
\[
              P D^a \xi B \big(|I|+\|y_{L_I}\|^2\big)
\]
by bounded overlap. The two pieces are absorbed respectively by the $B s^2 |I|/P$ penalty and by the retained quadratic in the integral. When the telescoped difference is irregular, (28) and the exponential difference inequality cost an additional factor $\xi\,\operatorname{poly}(B,D,k)(1+\|y_{L_I}\|^2)$. The polynomial is absorbed by a further part of the penalty and the quadratic, retaining $\xi$. If the difference is regular but neighboring an irregular factor, its supremum satisfies the same extra bound times the earlier regular supremum (with polynomial changes in the exponent). Take $s$ small for these supremum bounds. Otherwise use the regular $L^h$ difference estimate after separation as in Section 5. In particular powers of $B$ are absorbed only when an irregular penalty is present.

This proves the desired factor $P D^a\xi$ for the product integral difference, absorbing the number of telescoping terms by $e^{C|S|}$. It gives the claimed exponential gain in (26) by Cauchy's estimate and the same connected-graph summation. In the logarithm telescope the product of activities. The extra number of choices is covered by the spare cardinality. For example a cluster anchored at distance $R$ from the nearest changed large block either reaches within $R/2$ of a change, costing $C e^{-c R}$ by the tree length, or has the gain of (27) throughout. Thus the anchored change of the connected logarithm is at most $C u^2 e^{-c R}$. In particular changing just the marking of $N$ plaquettes gives
\[
                   |\log Z_{E_\theta}-\log Z_{\mathcal E}|
                                              \le C u^2 N
 \tag{29}
\]
by summing distances to the union of the marked neighborhoods. This estimate also allows mark weights to be changed on a specified set, charging every site whose weight or auxiliary cutoff data change.

## 8. Conditional exponential moments

For the smooth marked energy put $S_\theta=B E_\theta+\mathfrak p+\tfrac12\log\det H_{E_\theta}$. For $S_0$ the center is $b$. The marks and their first derivatives vanish there. With $L_b$ the matrix of the rows $G'_p(b)/\sqrt l$,
\[
              H_{E_\theta}(b)=H_{\mathcal E}(b)-2\theta L_b^T L_b .
\]
By (6) this change conjugated by $H_{\mathcal E}(b)^{-1/2}$ has norm at most $1/2$ and rank at most $4N$. Therefore
\[
                    |S_\theta(b)-S_0(b)|\le C N .
 \tag{30}
\]
The effect of reoptimizing the center is also bounded by $C N$. In detail,
\[
                         \|\nabla S_\theta(b)\|^2\le P D N .
 \tag{31}
\]
The only change in the gradient is from the trace term. The covariance change at $b$ has rank at most $4N$ by the inverse identity, and norm at most $P$, so its squared Hilbert–Schmidt norm is at most $P N$. For the contractions of the unmarked $T_x$ with this change, use $\|T_x\|_{\rm HS}^2\le P D$, summing the squared Hilbert–Schmidt norms of the local compressions of the covariance change with bounded overlap. Each resulting vector is supported near $x$. For the change of the third tensor itself use the individual link rows at each mark. At $b$ each term is a sum of products of a first and a second derivative of $G_p$, each a bounded sum of products of linear rows of norm at most $P$. Its contraction with the marked covariance has norm at most $P$ per mark. For $N_x$ marks assigned to $x$ sum $P N_x^2$ over $x$. Since there are at most $C D$ possible distinct plaquettes per terminal cell across all levels, this is at most $P D N$. The original gradient vanishes by (7), proving (31).

The Hessian of $S_\theta$ in the small ball dominates $B/P$ by the estimates following (8). The segment to the new solution stays in that ball, so completing the square using (31) gives
\[
         0\le S_\theta(b)-S_\theta(b_{E_\theta})
                         \le P D N/B\le C N .
 \tag{32}
\]
By (11), the moment with exponent $\theta B M$ in the true unmarked conditional measure is at most the modified integral divided by the unmarked integral. Use (18), (29), (30) and (32). This proves (4), and (5) follows by the triangle inequality and exponential Markov. Each estimate is uniform in the number and placement of the marks. Small means at one level can be handled as well. A bounded filling between any two of the finitely many paths for a given output gives a fixed positive lower threshold on some input chord when $|M_e|<1/2$. Sum over these witnesses using bounded overlap. For any prescribed distinct set of such bad means at one level the result is at most $\exp(-c B\,\#\text{means})$ after increasing the constants of (1).

We finish the center estimate. At zero the unmarked $\mathfrak p'$ in each cell is bounded by $P D\max q(V)$ since the length of the mean has zero derivative at perfectly aligned paths, and the Haar logarithm has zero derivative at zero. For the trace contraction use (14) of the action estimate at the zero vector. On an unwrapped polynomial neighborhood compare the inverse to its finite-propagation geometric polynomial to error $O(D^{-4})$ in operator norm. The contraction in the flat local frame vanishes by simultaneous color symmetry. The comparison of the tensor and of the polynomial on this neighborhood costs at most $P D\max q(V)$, while the inverse error costs at most a constant. This argument allows nontrivial torus holonomies. The contraction solution of (7) now gives
\[
                  \|b\|_{\infty,2}\le P(\max q(V)+1/B).
\]
Apply the local plaquette bound in Section 2. At the completely trivial terminal configuration the exact color symmetry already gave $b=0$. For the uncentered assertion after (5) use $(u-v)_+^2\ge u^2/2-v^2$ for nonnegative $u,v$.

## 9. Choices, checks and scope

First fix the polynomial estimates on the small chart and the size of the lifted boxes in the action estimate and (6). Choose the cap and collar polynomials in (13)–(15) and the fixed separation $D_0$. The spectral estimates and the lower bound for (16) can be fixed independently of $1/s$ and of subsequent increases of $L$. Choose $L$ polynomially large for the cube boundary estimate, the covariance estimates and (27). All later polynomial losses including powers of $1/s$ can be taken polynomial in $k,L$. Indeed the number of colors is fixed, the supports contain $O(L^4)$ cells, the smallness conditions on $s$ are inverse polynomial and only finitely many moments are used. Thus one can take the degree of $L$ large enough relative to the already fixed decay lengths in (8) and (27), then increase its prefactor to cover each remaining comparison of $\exp(-L/P)$ to fixed powers of $D^{-1},k^{-1},L^{-1}$ using $\log D=O(k)$. Here the decay length in (27) comes from the original finite-range Hessian and the weighted row norm estimate in terminal cells, independent of $L$. Take $s$ inverse polynomial sufficiently small for (13), (21) and the regular suprema next to irregular blocks. Finally enlarge $p,C$ in (1) for the period conditions, the center smallness relative to $s$, and the finitely many comparisons with $B$. They require at most $B\ge P D$ and $B s^2/P\ge P D+\operatorname{const}\log(2B)$ with various polynomials, using monotonicity for large $B$.

`localized_checks.py` tests the adjusted equation on a coupled scalar with up to 65,536 Gaussian channels, the determinant and inverse rank costs, the compressed radial Jacobian, the full-turn ambiguity on the actual kernel, and a partial-selection counterexample before cube averaging. It checks separated covariance domination, an integrable rough factor whose square is nonintegrable, the distinct variance orders with and without the large trace, and overlap of the marked comparisons. These are tests of ingredients and failure modes. They cannot certify the uniform estimates.

This result still needs $B$ above a multiple of the number of fine sites per terminal cell times a depth polynomial. Both the admissible terminal radius and the inverse decay length can shrink with depth. The proof controls a connected correction to an adjusted determinant, leaving its leading field dependence explicit. It gives neither a two-loop matching estimate for that determinant and correction nor a continuation to a stride exponential in $B$. No conclusion about the physical upper gap or the parent statement follows from this expansion alone.
