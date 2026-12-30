# A uniform classical bound for the centered SU(2) block kernel

Research note, 30 December 2026, w-9c5a. Argument for review. The finite checks in `stencil.py` and `classical_checks.py` test the stencil, the estimates' mechanisms and counterexamples. They do not certify the proof.

## Result and scope

Write $U^j$ for the links at scale $j$ on rectangular periodic four-tori. Each new side is half the old one. Take all terminal sides at least 8. Use unit quaternions, $q_p=|s_p U_p-1|$ and $S_s(U)=\frac12\sum_p q_p^2$. The signs may all be positive, as in Cell 3. We also allow a closed plaquette sign field, blocked by multiplying the four signs under each coarse square. At a new link from $2X$ to $2X+2e_\mu$, let $M$ average transports which first go to $2X+z$, then straight by $2e_\mu$, then back by the reverse of a translated connector. Use
\[
 w_z=\prod_{\nu=0}^3 2^{-1-|z_\nu|},\qquad z\in\{-1,0,1\}^4,
\]
and uniform independent shortest connectors at both ends. Multiply each path by the product of the signs between it and the straight path within the local box. All choices of local spanning surface give the same sign. Define
\[
 D(U,V)=\sum_\ell\left(|M_\ell|-\langle V_\ell,M_\ell\rangle\right)
       =\tfrac12\sum_\ell |M_\ell||V_\ell-\widehat M_\ell|^2
\]
with zero summand at $M=0$. This is exactly the nonnegative exponent in the normalized kernel after extracting $g(\kappa |M|)=e^{\kappa |M|}/z(\kappa |M|)$.

**Theorem 1.** There are absolute $c,C>0$, independent of the volumes, the signs and the depth $K$, such that
\[
 c S_{s_K}(V)\ \le\
 \min_{U^0,\ldots,U^{K-1},\,U^K=V}
 \left(S_{s_0}(U^0)+\sum_{j=0}^{K-1} D(U^j,U^{j+1})\right)
 \ \le\ C S_{s_K}(V).
 \tag{1}
\]
The lower bound holds pathwise and locally. For any selected terminal faces one need pay only the bare faces and link costs in their backward neighborhoods, of radius bounded by an absolute constant in terminal units. The upper construction has $S_{s_0}(U^0)\le C S_{s_K}(V)$ and $D(U^{K-r},U^{K-r+1})\le C4^{-r}S_{s_K}(V)$ for $1\le r\le K$.

For positive multipliers, (1) gives the lower bound with the smallest multiplier and the upper bound with the largest. In particular it gives a uniform **classical** large-field cost even when the running inverse couplings stay above a large $B$. Passing to the marginal density requires comparing the integrals, including their normalizations. There is a further obstruction for running weights in Theorem 2 below.

### A one-step check that matters for iteration

On the positive-sign torus take a single exceptional coarse link $V_{0,\mu}=V$. The lift that assigns $V$ to all fine crossings of this block interface and $1$ elsewhere gives
\[
 M_{0,\mu}=(525+499V)/1024.
\]
Indeed, when $z_\mu\ge0$, all transverse shifts must be nonnegative to hit the interface. This contributes $(3/4)^4$. When $z_\mu=-1$, the final connector crosses the interface. It hits the exceptional link when its axial step comes after all the negative transverse returns. With independent uniform ordering labels, this contributes $\frac14\int_0^1(1-u/4)^3\,du$. The sum is $499/1024$. Thus even the *direction* of $M$ need not match $V$ for small nonzero angles. The one-sided lift gives the right mean for the one-sided stencil. It cannot be used with that identity after centering.

## Lower bound

All constants below depend only on the finite stencil. We give the details to distinguish scale-independent estimates from iteration with a fixed factor greater than one.

### The face average and its error

In one step denote by $B$ the straight two-link field. Put $x_i=s_iU_i-1$ for a fine face $i$ and $x'_P=s'_PV_P-1$ for a coarse face $P$, based at the bottom corner with the increasing pair of directions $\mu,\nu$. Choose a fixed box $N(P)$ of fine faces around $P$, large enough for the paths, local fillings and adjacent-face comparisons below. A coordinate margin of four fine sites around the doubled face suffices. Put $r_P=\max_{i\in N(P)}|x_i|$.

For each $P=(X,\mu,\nu)$ use the mask
\[
 a_{Pi}=\sum_{z}\sum_{b,d=0}^1 w_z
 {\bf1}_{\,i=(2X+z+b e_\mu+d e_\nu,\mu,\nu)} .
\]
The row sum is $4$, and each column sum is $1/4$ since the parity of $z$ is uniform. Adjacent parallel rows displaced by one coarse site share positive entries, including for displacement in a direction of the face. Every nonzero entry is at least $1/256$.

For small $r_P$, all four means have norm at least $1/2$. Put $n_\ell=\operatorname{Im}(V_\ell\widehat M_\ell^{-1})$ and $u_\ell=|V_\ell-\widehat M_\ell|$. There are orthogonal transports $R_{Pi}$ (conjugations by local paths to the base of $P$) such that
\[
 x'_P=4b_P+(d_B n)_P+e_P,\qquad
 b_P=\tfrac14\sum_i a_{Pi}R_{Pi} x_i,\qquad
 |e_P|\le C\left(r_P^2+\sum_{\ell\in\partial P}u_\ell^2\right).
 \tag{2}
\]
Here $d_B n$ is the covariant forward curl, with terms $n_\mu(X)$, $\operatorname{Ad}_{B_\mu(X)} n_\nu(X+e_\mu)$, $-\operatorname{Ad}_{B_\nu(X)} n_\mu(X+e_\nu)$ and $-n_\nu(X)$.

To verify (2), trivialize the signs locally by edge signs. A bounded local loop differs from identity by at most the number of faces in a fixed filling times $r_P$, by telescoping conjugated plaquettes. Therefore every staple differs from its straight link by $O(r_P)$, and normalization changes its mean by $O(r_P^2)$ by the unit-vector variance identity. In the product around $P$, couple the paths with a common $z$ and common connector at each corner. This preserves each marginal. The product of means and the mean of the coupled product differ by $O(r_P^2)$, by multilinearity about the straight links. Common connectors cancel. Expand the translated two-by-two holonomy into four conjugated plaquettes and retain the linear terms. Replacing any of their conjugating paths by another local path costs $O(r_P^2)$. This gives the stated mask. Finally expand the four noise factors at the identity. Their real defects are $u_\ell^2/2$. Replacing transports by the straight paths and moving reversed increments through the near-flat holonomy costs $O(r_P\sum u_\ell+\sum u_\ell^2)$. This also explains why all estimates survive removing the local sign trivialization.

### One step with missing rows

Flag fine faces as unavailable by the rule below, leaving an input set $I$ with $|x_i|\le\delta$ on $I$. Let $J$ be **any** set of output rows whose boxes are in $I$ and whose four $u_\ell$ are at most $\delta$. In formulas involving other rows, set $x_i=0$ outside $I$. Define
\[
 D_P^0=\sum_i(a_{Pi}/4)|R_{Pi}x_i-b_P|^2,\quad
 D_0=\sum_{P\in J}D_P^0,\quad
 U_0=\sum_{P\notin J}4\sum_i a_{Pi}|x_i|^2,\quad
 N_0=\sum_{\ell\in\partial J}u_\ell^2 .
\]
Here $\partial J$ means the union of the four-link boundaries. Let $H=\sum_{P\in J}|b_P|^3$. The following two estimates are essential:
\[
 \sum_{P\in J} r_P^3 \le C\sum_{i\in I}|x_i|^3
 \le C'\big(H+\delta(D_0+U_0)\big),
 \tag{3}
\]
\[
 \|d_B^*({\bf1}_J b)\|_2^2
 \le C\left(D_0+U_0+\sum_{P\in J}r_P^4\right).
 \tag{4}
\]
For (3), use bounded overlap, then write the input cubic sum using the column identity. In retained rows expand about $b_P$ and bound deviations cubed by $2\delta$ times their squares. Missing rows cost at most $\delta U_0$. For (4), the adjoint at a link sums three differences of adjacent parallel faces with the appropriate transport. When both rows are kept, compare each mean to the same shared entry. Each difference from that entry costs at most $C\sqrt{D_P^0}$. The two transports differ by a local loop, costing at most $C(r_P^2+r_{P'}^2)$ on the entry. When only one row is kept, the same shared entry has squared norm charged to the missing row in $U_0$. When neither is kept there is no contribution. Sum the squares using bounded incidence. This argument also covers the boundary of a selected backward neighborhood.

Use $\psi(v)=|v|^2-A|v|^3$, with $A$ a large fixed constant. Choose $\delta$ small enough that $\nabla^2\psi\ge I$ and $\psi\ge |v|^2/2$ on $|v|\le 12\delta$. Equations (2) and the bounds defining $J$ keep all output arguments there for sufficiently small $\delta$. Strong convexity, the column identity and $16\psi(b)-\psi(4b)=48A|b|^3$ give
\[
 \sum_{i\in I}\psi(x_i)-\sum_{P\in J}\psi(4b_P)
 \ge 8D_0+U_0/2+48A H .
 \tag{5}
\]
The quadratic cross term from (2) is
$8\langle d_B^*({\bf1}_J b),n\rangle$. By (4) and Young's inequality it costs at most
$(D_0+U_0)/8+C\sum r_P^4+C N_0$.
All other terms in $\sum_{P\in J}[\psi(x'_P)-\psi(4b_P)]$ are bounded above by
\[
 C\sum_{P\in J}r_P^3+C_A\sum_{P\in J}r_P^4+C_A N_0 .
\]
Indeed, $|b_P|\le r_P$, the quadratic error paired with $b_P$ costs $O(r_P^3+\sum u_\ell^2)$ per row, and the cubic-gradient term is at most $C A r_P^2(|d_B n|+|e_P|)$. The Hessian on the stated ball is bounded. In particular the first $C$ is independent of $A$. Choose $A$ large enough for the cubic term in (3), then $\delta$ sufficiently small for the remaining losses in (3)–(5), using $r_P^4\le\delta r_P^3$. We obtain
\[
 \sum_{P\in J}\psi(x'_P)+c_0(D_0+U_0+H)
 \le\sum_{i\in I}\psi(x_i)+C_0 N_0 .
 \tag{6}
\]
Replacing link noise by an unsigned source before taking the curl loses (4). Even for a scalar averaging map, constant inputs of equal $\ell^2$ norm added at successive scales give squared norm $K^2$ for input cost $K$.

### Charging new bad faces only once

Initially flag all $q_i>\delta$. At a step, flag each output face whose box meets a flag. Among the remaining rows flag those with a link $u_\ell>\delta$. These latter flags are new and cost at most $C\delta^{-2}D(U,V)$ in number because $|M_\ell|\ge1/2$. The remaining rows form $J$. Apply (6), retaining the positive output cost even on rows with $|x'_P|>\delta$. Flag those rows as new and spend at least $\delta^2/2$ per such flag. Sum in the scale index. Both the number of new flags, including initial flags, and the final sum of unflagged squared chords are bounded by a constant times the cost in (1).

A flag at position $x$ has descendants within distance $O(1)$ of $x/2^r$ after $r$ steps. The radii obey $R_{j+1}\le R_j/2+C$, also on the torus by working with lifts. Thus a new flag accounts for only a bounded number of terminal faces, each costing at most 4 in squared chord. This proves the lower bound. For a local version retain just the boxes needed recursively by the selected targets and the incident link costs at each step. Declare other rows missing in (4)–(6) and count no flags outside the needed sets. The same radius sum bounds the size of each backward neighborhood in terminal units.

## Upper bound

Here is a construction also allowing arbitrary rough links. First take positive signs and use unit spacing for the terminal grid. We need a smooth quaternionic line bundle with connection for which

* unit frames at the vertices give exactly $V$ on the oriented unit edges (transport from endpoint to start),
* on each unit four-cube $C$, the curvature and its first covariant derivative are bounded by $C_1 q(C)$, with $q(C)$ the maximum of its plaquette chords.

All constants are uniform. We include details since independent choices of logarithms of rough links need not have this property.

Give the ambient quaternionic vector space a coordinate for each vertex and one spare coordinate for each cell of dimension 2 through 4. Only a bounded number occur on any cube. On each interval use weights $\cos\alpha(t),\sin\alpha(t)$, with $\alpha$ smooth from $0$ to $\pi/2$, constant on collars at both ends. Use product weights $\phi_v$ on a cube. For all cells with $q(C)\le\epsilon$ (vertices and edges included), form the quaternionic Hermitian matrix
\[
 T_{vw}=\phi_v\phi_w V_{v\leftarrow w}
\]
on the vertex coordinates, using shortest edge paths fixed for each unordered pair and reversed in the other direction. These paths lie in the minimal common face. If the cell is flat, a vertex gauge makes $T=\phi\phi^*$, a rank-one projection. In general a tree gauge on the cell gives this formula up to $O(q(C))$ in every fixed derivative norm by bounded plaquette fillings. For sufficiently small absolute $\epsilon$ take the spectral projection $P$ above $1/2$. It is smooth of quaternionic rank one and has the same approximation by the resolvent formula. The construction agrees on faces, and is constant in the face-normal direction on collars. On an edge the image is spanned by the real sine and cosine interpolation of the two vertex vectors with relative quaternion $V$. This lift is parallel for $\nabla=P\,d$ and gives exactly the prescribed transport. For the flat comparison projection the curvature vanishes. The identity $F=P\,dP\wedge dP\,P$ gives the two desired bounds.

Fill the remaining cells in increasing dimension, keeping the given projection constant normally in a collar of each face. This is compatible at corners since all previous collars can be narrowed to a common smaller width. On the boundary of a $d$-cell the line admits a smooth unit section. Indeed the unit-sphere bundle has fiber $S^3$ and the base has dimension $d-1\le3$, so the successive extension obstructions use only $\pi_0,\pi_1,\pi_2$ of $S^3$, all zero. One can first extend continuously and then approximate and project to the line on a smaller collar. Rotate this section to the cell's unused unit coordinate by a smooth cutoff angle in the collar. The projection onto the resulting line is constant near the interior and matches the given projection near the boundary.

The derivative bounds in this extension can be made uniform. At each stage the boundary data on a fixed collar have bounded derivatives through order four by induction, in bounded dimension after relabeling. Their closure in $C^3$ is compact. Each limiting projection admits a section on a smaller collar as above, obtained by projecting a smooth ambient approximation. For every sufficiently close input use the same ambient approximation, project and normalize with denominator bounded below. Finitely many such neighborhoods suffice, with the input's fourth derivatives still bounded in this construction. Narrow collars a fixed amount at each dimension. Thus on every remaining cube the curvature and first covariant derivative have a uniform bound, which is at most a constant times $q(C)$ since $q(C)>\epsilon$. No continuity of the construction as a function of the entire input is needed.

Sample parallel transport in arbitrary consistent frames on all dyadic refinements. For a box of bounded diameter in spacing-$h$ units put $q_{\rm loc}$ equal to the maximum $q(C)$ among incident unit cubes. A mesh plaquette chord is $O(h^2 q_{\rm loc})$, by integrating the curvature over a square. At each link of length $2h$ compare its exact transport $V_h$ with the staple mean. In a radial gauge around its start, on the bounded lifted neighborhood the connection equals
$\frac12 x^\nu F_{\nu\mu}(0)+O(h^2 q_{\rm loc})$ by the radial integral formula. The leading difference of a staple and the straight line is the curvature paired with its oriented area. The two connectors have opposite mean intrinsic oriented areas, since their distributions are translates with reversed orientation. What remains is the parallelogram area linear in $z$ and hence has mean zero. Path-ordering errors are $O(h^4 q_{\rm loc}^2)$, giving
\[
 |M-V_h|\le C h^3 q_{\rm loc}.
\]
The same estimate with enlarged constant covers the first few coarse scales using bounded local fillings. The loss per link is at most $2|M-V_h|^2$ since $|\widehat M-V_h|\le2|M-V_h|$ for $M\ne0$. There are $O(h^{-4})$ samples per unit cube, and $\sum_C q(C)^2\le C\sum_p q_p^2$. This proves both estimates in the theorem.

**Closed signs.** One can carry out the construction in local sign frames. Here are the gluing details. Trivialize the finest closed signs over each subdivided terminal cell by edge signs $\lambda^C$ with $d\lambda^C=s_0$. Define the $\lambda^C$ on coarser edges by straight products. Use the terminal signed links $\lambda^C V$ in that cell. On a face $D\subset C$ the trivializations differ by a vertex coboundary, say $\lambda^C/\lambda^D=d\alpha^{CD}$ on the finest subdivision. On its ambient coordinates change frames by the diagonal signs $\alpha^{CD}(v)$ at vertices, and at each spare coordinate by the sign at a fixed vertex of that subcell. On a chain of faces these diagonal maps compose up to a common sign on the smaller ambient space, since any two choices of $\alpha$ differ there by a constant sign. They therefore glue projections and preserve the constant collars. Construct each rough filling just once in the cell's own frame. At each sampled vertex $x$ use the frame from its minimal cell and transport it to every incident cell by the diagonal map times $\alpha^{CD}(x)$. The two common signs cancel on chains. In particular the prescribed coarse vertex frames are unchanged. Multiply sampled links by $\lambda^C$ to obtain one consistent original link on each edge. All chord estimates are then in the signed convention. Any fine-to-coarse comparison on the vertex stars met by a staple can be put in one sign frame, since the box is contractible. In that frame the paths across cells are described by the same construction with ordinary gluing, by changing the cell trivializations to the chosen one. This proves (1) also for closed signs.

## Theorem 2. A long-range obstruction for the classical action with running weights

Use the homogeneous untwisted lattice. Write $b_0=B>0$ for the terminal Wilson coefficient in this section and $b_r$ for the inverse coupling $r$ octaves *finer* than the terminal scale. These symbols are unrelated to the usual continuum beta-function coefficients. Assume $b_r\ge B$, $b_r\to\infty$. In (1) multiply the bare action by $b_K$ and the loss from level $r+1$ to level $r$ in this finer-scale numbering by $\gamma b_r$ for fixed $0<\gamma<\infty$. Denote the resulting minimum by $I_K(V)$. For $b_r$ given by the two-loop recursion with coefficients $11/(3\pi^2)$ and $51/121$, $b_K$ grows linearly in $K$.

For a transverse link component on an axis of momentum $q$, set $x=4\sin^2(q/2)$. The exact Hessian at the identity has symbol
\[
 \lambda_K(q)=\frac{x}{b_K^{-1}+A_Kx+T_Kx^2},\qquad
 A_K=\sum_{r=0}^{K-1}4^{-r}\left(\frac1{\gamma b_r}-\frac{3}{16 b_K}\right).
 \tag{7}
\]
In particular $A_K\to A_\infty=\sum_{r\ge0}4^{-r}/(\gamma b_r)>0$, and $T_K=O(1/B)$ for fixed $\gamma$. Two consequences hold.

* There is no volume- and depth-independent upper comparison $I_K(V)\le C B S(V)$, even for arbitrarily small plaquette chords. In fact $\lim_{q\to0}\lambda_K(q)/x=b_K$. One may take arbitrarily long periodic boxes at each depth.
* The holomorphic strip of the axial Hessian about real momentum has half-width **at most**
  \[
     (A_\infty b_K)^{-1/2}(1+o(1)).
     \tag{8}
  \]
  Thus even a depth-dependent finite prefactor cannot give exponential decay at a fixed rate uniformly in volume for these kernels. A uniform exponentially summable polymer representation controlling the second derivatives of this classical part separately would imply just such decay. Multiplying the symbol by a nonzero scalar does not remove the pole.

**Proof.** At $V=1$ the zeros have every level flat and linked by the straight map. Full-period holonomies agree across the levels, so every flat field in such a zero has trivial periods. Gauges on the fine sites equal to identity on the terminal sublattice remove these zeros. The infinitesimal null directions at fixed terminal field are exactly the corresponding gradients. Indeed the bare curl vanishes, and straight restriction on curl-free perturbations preserves periods and takes gradients to restricted gradients. Recursion and the vanishing terminal field force all periods zero. In a slice for this gauge action the quadratic form is positive definite in the interior variables in any fixed finite volume. Compactness and the implicit function theorem therefore identify the Hessian of the minimum with the minimum of the quadratic form. No volume-uniform inverse function theorem is used.

The linearized stencil is straight summation on shifted links averaged with $w_z$, plus a coarse gradient from the two connectors. On conserved currents the gradient drops out. In a unitary Fourier convention the diagonal covariance recursion on transverse tests has image weights
\[
  \frac14\cos^2(p_\mu/2)\prod_\nu\cos^4(p_\nu/2),\qquad 2p=q\bmod 2\pi.
\]
Indeed the length-two sum contributes squared amplitude $4\cos^2(p_\mu/2)$, the unitary decimation contributes $1/16$, and a centered shift contributes $\cos^2(p_\nu/2)$ in amplitude. A coarse divergence-free current pulls back to a fine divergence-free current. Equivalently the quadratic minimum is the inverse covariance of a Maxwell field observed with independent Gaussian link errors of variances $(\gamma b_r)^{-1}$, modulo gradients.

On the axis only the two temporal images remain. The operation
$\mathcal L f(q)=\frac14\sum_{2p=q}\cos^4(p/2)f(p)$ sends $1/x,1,x$ respectively to
\[
 1/x-3/16,\qquad 1/4-x/32,\qquad x/16.
\]
Start with $(b_K x)^{-1}$. For $r=K-1,\ldots,0$ the constant and linear terms in the inverse symbol are updated simultaneously by
\[
 (A,T)\longmapsto (A/4-3/(16b_K)+1/(\gamma b_r),\ T/16-A/32)
\]
from $(0,0)$. This gives (7), including the bound on $T_K$. The denominator has a real negative simple root $x_K=-(A_K b_K)^{-1}(1+O(1/b_K))$ for large $K$. It is not canceled by the numerator. At $q=i\,2\operatorname{arsinh}(\sqrt{-x_K}/2)$ this gives (8). Volume-uniform exponential decay in position would give holomorphy in a fixed smaller strip after taking the infinite-volume limit at fixed $K$, by absolute summation. The real axial symbols on all arbitrarily fine momentum grids fix that continuation uniquely.

**Control case.** If every multiplier uses $b_K$ and $\gamma=16/3$, then $A=T=0$ on the axis at every step. Centering and normalization by themselves do not imply (8). Running the noise weight against a still-bare stiffness is the cause. This is an obstruction to separating an unrenormalized multilevel tree minimum and a uniformly local radiative remainder. It is compatible with redoing the quadratic extraction at each step after fluctuation integration.

## Why the classical bound does not give thermal Peierls control

A terminal event costs energy by (1), but the right side of the local pathwise estimate includes an entire fine backward neighborhood. Even the conditional noise costs there are extensive. For a link, given the earlier field, put $t=\kappa|M|$, so its cost in the exponent is $t(1-\langle V,\widehat M\rangle)$. The exponential moment at $0<\sigma<1$ is exactly
\[
 e^{\sigma t}\,z((1-\sigma)t)/z(t)\ \longrightarrow\ (1-\sigma)^{-3/2}>1 .
\]
Thus direct positive exponential-moment charging of all those independent noises incurs a volume factor even at a flat input. The required bound must integrate out typical fluctuations relative to the *same* normalized background, or otherwise capture their cancellations. Equations (1) and (7) do not by themselves bound any two-loop coefficient of the thermal marginal.
