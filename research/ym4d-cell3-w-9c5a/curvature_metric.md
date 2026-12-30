# Removing the first-order curvature loss from gradient transport

30 December 2026, w-9c5a. Proof for review. The time-zero Dirichlet problem asks for control in three spatial dimensions, and the centered RG problem uses four. The following computation works in both. It concerns one deterministic map $P$ given by the direction of the centered quaternion mean. There are 27 shifts in dimension three and 81 in dimension four. A first-order obstruction in the usual gradient norm is real, including on gauge-invariant scalars. A local change of quadratic form cancels the whole first-order term on iteration.

## 1. Statement

Let the dimension $d$ be 3 or 4, all periods even and sufficiently large for the local stencils. Use a homogeneous periodic link configuration $X$, $Y=P(X)$, and left angular velocities in imaginary quaternions. The site gauge velocities are
\[
           (G_X h)_{x,\mu}=h_x-\operatorname{Ad}_{X_{x,\mu}}h_{x+\mu}.
\]
Here $x+\mu$ means a unit step along $\mu$. Use counting measure in all link and site norms. Put $F_{\mu\nu}(X,x)=\operatorname{Im}X_{\partial(x,\mu,\nu)}$ for the oriented face going first along $\mu$, and $q_p=|1-X_p|$. For a left link covector $b$ define
\[
    \mathcal R_X(b)=\sum_x\sum_{\mu<\nu}
                 \langle F_{\mu\nu}(X,x),b_{x,\mu}\times b_{x,\nu}\rangle,
     \qquad
    \mathcal M_X(b)=\|b\|^2-\tfrac43\mathcal R_X(b).
 \tag{1}
\]
On small-plaquette configurations this is a gauge-covariant positive quadratic form uniformly equivalent to the counting norm squared. Write
\[
        \mathcal L_Y(b)=\sum_{y,\mu,\nu}
          |b_{y,\mu}-\operatorname{Ad}_{Y_{y,\nu}}b_{y+\nu,\mu}|^2 .
\]
Use $r_y$ for the maximum fine plaquette chord in a sufficiently large fixed box around $2y$, and $|b_y|^2=\sum_\mu |b_{y,\mu}|^2$.

**Theorem.** There are absolute $\delta,c,C>0$ such that if $\max q_p\le\delta$ and $G_Y^* b=0$, then
\[
       2^{d-2}\mathcal M_X((DP_X)^* b)
              \le \mathcal M_Y(b)-c\mathcal L_Y(b)
                                  +C\sum_y r_y^2 |b_y|^2 .
 \tag{2}
\]
The radius for $r_y$ can be enlarged by a fixed amount throughout. The exact derivative sends site directions to site directions on the retained vertices, so its adjoint carries the constraint to the next finer level. In particular, along a deterministic history $X^0,\ldots,X^K$ with $X^{j+1}=P(X^j)$, let $s_j$ be the maximum chord at level $j$. For any smooth gauge-invariant real $f$ and $m=2^K$, if $s_j\le\delta$ at all inputs, then
\[
       \|\nabla(f\circ P^K)(X^0)\|^2
          \le C m^{2-d}
                 \exp\left(C\sum_{j<K}s_j^2\right)
                         \|\nabla f(X^K)\|^2 .
 \tag{3}
\]
This is an improvement over the loss with $\sum s_j$ obtained from (5) of [the spatial variance estimate](spatial.md). For $d=3$ the prefactor is precisely $1/m$. The important part of (2) is local and includes a dissipation term. In the uncorrected norm the replacement of the first-order loss by a quadratic one **fails even at one step**. Section 5 constructs the counterexample.

## 2. Local derivative and the loss from averaging

Use independent ordered shortest connectors at both ends, a common shift $z$ with probability $w_z=2^{-d-|z|_1}$, and the two straight middle steps. For a fine velocity $w$ let $H_X w$ at a retained site be the expected left velocity of its initial connector. This is independent of the outgoing direction. Work with
\[
       D_X=DP_X-G_Y H_X .
\]
On $G_Y^*b=0$ we have $D_X^*b=(DP_X)^* b$. We prove (2) with $D_X^*$ for all $b$.

For one path $\pi$ denote by $h_\pi$ and $k_\pi$ the velocities of the two connectors oriented **outward** from their respective retained vertices. Let $s_\pi$ be the sum of the velocities of the two middle links transported to the start by their prefixes. The path product $U_\pi$ has left velocity $h_\pi+s_\pi-\operatorname{Ad}_{U_\pi} k_\pi$. Write $U_\pi\bar Y=t_\pi+a_\pi$ with $a_\pi$ imaginary, suppressing the link index, and $\rho=|M|$ for the mean length. Then $\mathbb E_\pi a_\pi=0$, $\mathbb E_\pi t_\pi=\rho$. In a bounded local tree gauge all links, path products and the output in this box are within $O(r_y)$ of the identity by fixed plaquette fillings. In particular $t_\pi,\rho=1+O(r_y^2)$. Taking the imaginary part of the differentiated mean times $\bar Y/\rho$ gives the exact derivative. The term from the final connector uses **right** multiplication by $-\operatorname{Ad}_Y k_\pi$. Hence, with $S_X w=\mathbb E_\pi s_\pi$,
\[
 \begin{split}
 (D_X w)_{y,\mu}
   = (S_X w)_{y,\mu}
        +\mathbb E_\pi\big[(h_\pi+s_\pi+
                        \operatorname{Ad}_Y k_\pi)\times a_\pi\big]
                           +O(r_y^2 |w|_{\rm loc}).
 \end{split}
 \tag{4}
\]
Here and below a local norm is a square sum root over a fixed enlarged box. The plus sign on the last connector in the cross product is essential.

Let $\sigma=2^{d-2}$ and $\tau=2^{1-d}$. The middle map has a representation by orthogonal transports with positive weights. The scalar row sum is 2 and column sum $\tau$. In the column count the transverse parities have probability $1/2$ each, and in the longitudinal direction exactly one of the two steps has a given parity. Thus $2\sigma\tau=1$. For a fine link $i$ let $c_{\alpha i}$ index all individual middle occurrences contributing to it, with weights including the path probabilities, and let $u_{\alpha i}$ be the corresponding coarse component of $b$ transported back to the fine link. Then
\[
     \sigma\|S_X^*b\|^2=\|b\|^2-\mathcal J_{\rm path},\qquad
     \mathcal J_{\rm path}=\tfrac{\sigma}2
        \sum_i\sum_{\alpha,\alpha'} c_{\alpha i} c_{\alpha'i}
                               |u_{\alpha i}-u_{\alpha'i}|^2 .
 \tag{5}
\]
Replace the transport between the two coarse bases in each difference by a fixed coordinate-order path on $Y$. Any bounded local paths with these endpoints differ by $O(r_y)$ in operator norm, including paths on $Y$ by comparison with the double links. Denote the result by $\mathcal J_Y(b)$. With $B_y$ the local norm of $b$ and $L_y$ the local norm of the differences in $\mathcal L_Y$, the replacement error is bounded by
\[
              C\mathcal E,\qquad
             \mathcal E=\sum_y(r_y^2 B_y^2+r_y B_y L_y).
 \tag{6}
\]
Indeed the chosen path differences are bounded by $C L_y$ by telescoping. This error convention will be used several times.

For clarity the resulting quadratic form is
\[
 \mathcal J_Y(b)=\tfrac12\sum_{\mu,z}\rho_\mu(z)
       \sum_y |b_{y,\mu}-\operatorname{Ad}_{Y_{[y,y+z]}}
                                          b_{y+z,\mu}|^2 ,
 \tag{7}
\]
where $\rho_\mu$ is a product distribution on $\{-1,0,1\}^d$. It has probability $3/16$ at each of $-1,1$ on axis $\mu$, and $1/8$ at each on all other axes. These are the normalized autocorrelations at **even** displacement of $(1,3,3,1)/4$ and $(1,2,1)/4$, respectively. In particular $\mathcal J_Y\ge c_1\mathcal L_Y$ by its individual nearest-neighbor terms.

## 3. First-order terms as translated strips

Let $\bar b_{x,\mu}$ be $b_{\lfloor x/2\rfloor,\mu}$ transported to the fine site $x$ via a fixed short path on $X$ from $x$ to the even root. Define
\[
       \mathcal A=2^{-d}\sum_{x,\mu<\nu}
                  \langle F_{\mu\nu}(X,x),
                                \bar b_{x,\mu}\times\bar b_{x,\nu}\rangle .
\]
We show
\[
 \begin{split}
  \sigma\|D_X^* b\|^2 &=\|b\|^2-\mathcal J_Y(b)-4\mathcal A+O(\mathcal E),\\
  \sigma\mathcal R_X(D_X^* b)&=\mathcal A+O(\mathcal E),\\
  \mathcal R_Y(b)&=4\mathcal A+O(\mathcal E).
 \end{split}
 \tag{8}
\]

Some local conventions justify comparing the different bases in (8). In a tree frame of the fixed box all links are $1+O(r_y)$. After identification in this frame, each nearby coarse $b_\nu$ differs from $b_{y,\nu}$ by $O(L_y+r_y B_y)$. Since $S_X$ has column sum $\tau$ and $D_X-S_X$ has coefficients $O(r_y)$, both $S_X^*b$ and $D_X^*b$ at a nearby fine $\nu$ link equal
$\tau b_{y,\nu}+O(L_y+r_y B_y)$. When contracted against a curvature and another bounded link component the total replacement costs $O(\mathcal E)$, also for products of two replaced components by the local bound $C B_y$. These arguments are local and gauge-covariant. In particular no global small-link gauge is required. The second equation in (8) follows since $\sigma\tau^2=2^{-d}$. For the third, the linear face formula (2) in [the classical estimate](classical.md) applies without noise. Its proof is unchanged in dimension three. Each centered face is the weighted sum of $2$ by $2$ translates of fine faces up to local conjugation and $O(r_y^2)$. The sum of these weights over coarse bases at a given fine face is $4\cdot2^{-d}$ by the parity count, proving the claim.

To prove the first line, the square of the correction in (4) costs $O(\mathcal E)$. Use (5) for the middle square and evaluate
$2\sigma\langle b,(D_X-S_X)S_X^*b\rangle$. In the first-order term of (4) replace the fine velocity by $\tau b_{y,\nu}$ per axis and the transports by identity in the local frame, at total cost $O(\mathcal E)$. Each connector now contributes $\tau\sum_\nu z_\nu b_{y,\nu}$, and the two middle steps are parallel to $b_{y,\mu}$. Using $2\sigma\tau=1$, the cross term becomes
\[
        2\sum_{y,\mu,\nu}\langle b_{y,\mu}\times b_{y,\nu},
                              \mathbb E_\pi[z_\nu a_\pi]\rangle
                          + O(\mathcal E).
 \tag{9}
\]
Only $\mu\ne\nu$ matters. For fixed $y,\mu,\nu$ the shifts with $z_\nu=0$ do not enter. With the other shifts held fixed, subtract the paths at $z_\nu=-1$ from those at $z_\nu=1$, each with factor $1/4$ times the probability of the other shifts. The contribution of $\bar Y$ cancels to first order. This difference is the following combination of local loops to within $O(r_y^2)$:

* The $2$ by $2$ strip oriented first along $\nu$, then $\mu$, starting at $2y+z_{\ne\nu}-e_\nu$. Here $z_{\ne\nu}$ denotes the shift with the $\nu$ coordinate set to zero.
* An initial connector loop and the negative of the identically distributed connector loop at the other endpoint.

To check this, write the path as $C_+ B_+ (C'_+)^{-1}$ or $C_- B_- (C'_-)^{-1}$ with the $B$'s the middle segments. Let $L$ go from the minus shift to the plus shift by two $\nu$ links, and $L'$ be its translate at the end. The strip is $L B_+(L')^{-1} B_-^{-1}$. The residual initial loop is $C_+ L^{-1} C_-^{-1}$ and the terminal loop uses the primed paths. Adding their signed linear parts gives exactly the difference of the full paths. This calculation is valid for any paired connector orders with the stated marginals. All loop imaginary parts are transported to the local frame, and the dropped products of two errors are $O(r_y^2)$.

In the global sum (9) the connector loops telescope up to $O(\mathcal E)$: shift $y$ by one coarse $\mu$ step and move the two factors of $b$ by the local comparison above. For the strip, each of its four face terms is weighted by $1/4$ times the distribution of the shifts on the other axes. At a fixed fine base there is one choice of the $\nu$ step position for its parity, one choice of the $\mu$ step position for each $\mu$ shift, and probability $2^{-(d-2)}$ for the other parities. Thus the coefficient summed over $y$ is $2^{-d}$. Replace the factors of $b$ by $\bar b$ at the fine base. We obtain
\[
         2^{1-d}\sum_{x,\mu\ne\nu}
              \langle \bar b_{x,\mu}\times\bar b_{x,\nu},
                                                F_{\nu\mu}(X,x)\rangle
                        + O(\mathcal E)=-4\mathcal A+O(\mathcal E).
\]
This proves (8).


## 4. The corrected norm

For a coefficient $\lambda$ the change in $\|b\|^2+\lambda\mathcal R(b)$ after the normalized adjoint step is
\[
            -\mathcal J_Y(b)+(-4-3\lambda)\mathcal A
                                          +O_\lambda(\mathcal E).
\]
Thus $\lambda=-4/3$ removes the undifferentiated curvature term. In (6) use Young's inequality, bounded overlap and (7) to absorb at most half the dissipation and leave $C\sum_y r_y^2 |b_y|^2$, after a fixed enlargement of $r_y$. This proves (2). Positivity in (1) follows by $|\mathcal R_X|\le C\max q_p\|b\|^2$ and the output chord estimate $\max q(Y)\le C\max q(X)$ for small inputs. Apply (2) successively to the co-closed gradients starting at the last test. Each step costs a factor at most $1+C s_j^2$ in the corrected norm after the factor $2^{d-2}$. The norm equivalence is used only at the two ends. This proves (3).

## 5. A magnetic obstruction for the uncorrected norm

There are periodic small-field inputs with maximum fine chord $a+O(a^3)$ and unit co-closed $b$ on which
\[
         \sigma\|(DP_X)^* b\|^2 = 1+\tfrac34 a+o(a),
                           \qquad a\downarrow0 .
 \tag{10}
\]
The excess can also be realized to at least this order at irreducible outputs by actual gradients of smooth gauge-invariant scalars. In particular a uniform factor $1+C(\max q)^2$ in the **ordinary** norm with no end correction is impossible.

### Background and polarization

Let $n$ be an even integer tending to infinity. Use periods $2n$ in the first two directions and even periods in the others. Put $v=2\pi/n$, $a=v/4$. Take a constant flux in the $12$ plane in the $\mathbf k$ subgroup,
\[
       X_2(x)=\exp(\mathbf k a x_1),\qquad
       X_1(x)=
       \begin{cases}
          \exp(-\mathbf k\, 2n a x_2)&x_1=2n-1,\\
          1&\text{otherwise}.
       \end{cases}
\]
Other links are 1. Every oriented 12-plaquette has angle $a$ including both seams. As in the flux calculation in [the ordered estimate](ranks.md), opposite shifts give a positive real multiple of the straight link in the mean. Thus $Y_2(y)=\exp(\mathbf k v y_1)$, $Y_1=1$ including the seam, and $Y$ is trivial in the other directions. The seam squares to 1 on even transverse coordinates. Work in the charged $\mathbf i,\mathbf j$ plane identified with complex numbers. Conjugation by $\exp(\mathbf k t)$ acts by $e^{2it}$. Write $T_\nu$ for the forward covariant translation by $Y_\nu$ on this plane. Then
\[
            T_1 T_2=e^{2iv} T_2 T_1,\qquad
              G_Y\phi=((1-T_\nu)\phi)_\nu .
\]

For $r=y_1-n/2,\ s=y_2-n/2$ set
\[
       f(y)=\exp(-v(r^2+s^2)/2-i v r s),\qquad
                      b^0=(f,-if,0,\ldots,0).
\]
Use the periodic array of these values, independent of the other coordinates, and normalize $b^0$ in the counting norm. In the formulas for $f$ below use the same scalar normalization on both components. We record
\[
 \begin{split}
    \|G_Y^* b^0\|&=O(v),\\
    \|(T_1-1)f\|^2=\|(T_2-1)f\|^2+o(v)
                       &=v\|f\|^2+o(v),\\
    \|(T_\mu-1)(T_\nu-1) f\|&=O(v).
 \end{split}
 \tag{11}
\]
For example, except at the seams the ratios $T_1 f/f$ and $T_2 f/f$ are respectively
$e^{-v/2-v r-i v s}$ and $e^{-v/2-v s+i v r}$. The extra constant from translation of the origin in the second is $e^{iv n}=1$. The linear terms are $d_1=-v r-i v s$, $d_2=-v s+i v r$ and $d_1-i d_2=0$. The backward differences have the corresponding opposite first-order terms. The quadratic remainders times $f$ have norm $O(v)$ by Gaussian summation. The Gaussian-weighted mean of $r^2+s^2$ is $(1+o(1))/v$ by scaling the sums by $\sqrt v$. Differences of the exponents over a fixed number of sites are $O(v)$ at second order. The seam errors are exponentially small in $n$ in all these approximations. This proves (11).

### Exact co-closure without changing the leading dissipation

Project $b^0$ orthogonally to $\ker G_Y^*$ within the charged sector. The scalar magnetic Laplacian $\Delta=G_Y^*G_Y$ has lower bound $c v$. Indeed on a unit vector $\phi$ set $E=\|G_Y\phi\|^2$. Then
\[
  2|\sin v|\,|\langle\phi,T_2 T_1\phi\rangle|
   =|\langle\phi,[T_1,T_2]\phi\rangle|
   \le 2\|(T_1-1)\phi\|\|(T_2-1)\phi\|\le E .
\]
Use the commutator of $T_1-1,T_2-1$ and unitarity. The inner product on the left has absolute value at least $1-\sqrt{2E}$. This proves the bound.

Put $\phi=\Delta^{-1}G_Y^* b^0$ and $c=G_Y\phi$. Then $\|\phi\|=O(1)$ and $\|c\|=O(\sqrt v)$. Also
\[
                         \mathcal L_Y(c)=O(v^2).
 \tag{12}
\]
To check it, put $D_i=1-T_i$. All commutators $[D_i,D_j]$ and $[D_i,D_j^*]$ are $O(v)$ in operator norm by the magnetic relation. Expanding the squares and commuting once gives
\[
    \sum_{i,j}\|D_i c_j\|^2
     =\left\|\sum_i D_i^*c_i\right\|^2+
             \sum_{i<j}\|D_i c_j-D_j c_i\|^2+O(v)\|c\|^2 .
\]
The divergence is $G_Y^* b^0$ and the curl entries are commutators on $\phi$. This proves (12). Let $b$ be $b^0-c$ normalized to a unit vector. It is co-closed, independent of spectator coordinates and has zero spectator components. The normalization factor differs from 1 by $O(v)$. We have $\|b-b^0\|=O(\sqrt v)$ and $\mathcal L_Y(b-b^0)=O(v^2)$.

### Computing the gain

Equation (7) and (11) give
\[
                  \mathcal J_Y(b)=\tfrac5{16}v+o(v).
\]
Indeed for each displacement $z$ the leading difference on a component of $b^0$ is the sum of $z_i$ times its two first differences, up to norm $O(v)$. The cross term averages to zero under the product of symmetric displacements, and the two squared differences enter with coefficients $3/16$ and $1/8$. The projection changes this by $O(v^{3/2})$ by (12) and the upper bound $\mathcal J_Y\le C\mathcal L_Y$. Also $\mathcal R_Y(b)=-v/2+o(v)$ since $b^0_2=-i b^0_1$ and the flux is positive. Here $\mathcal E=O(v^{3/2})$. By (8)
\[
 \begin{split}
       \sigma\|(DP_X)^* b\|^2-1
          &=-\tfrac5{16}v+\tfrac12 v+o(v)
                 =\tfrac3{16}v+o(v),\\
       \sigma\mathcal M_X((DP_X)^* b)-\mathcal M_Y(b)
          &=-\tfrac5{16}v+o(v).
 \end{split}
\]
This proves (10). In particular changing the **sign** of the correction in (1) would instead leave $11v/16+o(v)$ growth.

### Realization by scalar observables

The Abelian background has an extra stabilizer, so a charged co-closed vector there need not be the gradient of an invariant scalar. For each fixed $n$ perturb every link in direction 3 to $\exp(\mathbf i t)$ with real $t$ sufficiently small and nonzero. The result is still translation invariant in all spectator directions. Reflection of direction 3 equals conjugation by $\mathbf k$, so the output 1- and 2-links remain in the $\mathbf k$ subgroup by reflection covariance. Other spectator links aside from 3 stay trivial. Project the same $b^0$ onto the co-closed plane using just the two charged translations in directions 1 and 2, and normalize. This varies continuously at $t=0$ by the strictly positive lower eigenvalue just proved. Extended constantly in the spectator directions with zero components there, it is co-closed for the full perturbed output.

The output at a fixed base near the start of the positive coordinate system, such as $(1,1,0,\ldots)$, has a noncentral 12-plaquette in the $\mathbf k$ subgroup. Its 3-holonomy is noncommuting with that plaquette for all sufficiently small nonzero $t$. Indeed the 3-link at $t=0$ is 1, and its derivative in the plane tends to $2\mathbf i$ as $n\to\infty$ by local smoothness at the identity and the constant-shift response there. This base and its stencil avoid the seams. The repeated 3-link is the same along its column, so taking its power around the period multiplies the nonzero derivative by the period. Hence the stabilizer is exactly the common center, by parallel transport from this base. Choose $t$ sufficiently small for each $n$ that the gain and maximum chord in (10) change by $o(a)$. For the local smallness parameter one can equally use the actual maximum chord in (10).

At such an output the compact site gauge group modulo the constant center acts freely on a neighborhood of the orbit. The quotient carries the Riemannian submersion metric induced by the link product metric. The horizontal covector therefore comes from a cotangent vector of this finite-dimensional smooth quotient. A linear coordinate function with a local bump in the quotient and its pullback give a bounded smooth gauge-invariant scalar with this exact gradient, extended by zero away from the neighborhood. This justifies the scalar obstruction without treating the extra symmetry of the Abelian input as generic.

## 6. Scope and checks

`curvature_metric_checks.py` verifies the signed strip counts by rational arithmetic, the gauge and vertical identities on a nonlinear Abelian background and the magnetic example by projection on periodic grids. In the charged planar computation the normalized squared gain divided after subtracting one by $v$ is about $0.18821$ at $n=256$. The corrected change divided by $v$ is about $-0.31026$. An independent 3D finite-difference test at $n=16$ with the spectator perturbation gives a normalized squared gain lower estimate about $1.08097$ at a field with noncommuting holonomies.

Equation (3) does not give (H3) for the physical trajectory. It uses deterministic normalized means on small fields. For a time-zero observable the spatial history itself still needs probability control, the gradient at cutoffs still matters, and a uniform estimate on the sum of the **maxima** over the growing cones is too expensive. A stochastic transition would also generate radial and angular terms from differentiating the law of the draw. The local form (2) isolates a quadratic weighted loss for deterministic gradient transport. It does not bound that loss by its unweighted spatial average.
