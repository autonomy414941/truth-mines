# Concentration near the double characteristic

Consider a sequence $k\to\infty$ of allowed characters, and maybe varying $z\in[z_-,z_c]$, at which the stationary form has a kernel. Write
$$
           \epsilon=1/k,\qquad d=\sqrt\epsilon,\qquad
           \delta=z_c-z .
$$
Use the fixed norms of [Spaces](../RingPerturbations/Spaces.md) and normalize a kernel element by $\|u\|_0=1$. Denote the scaled first norm by $\|u\|_{1,\epsilon}=\epsilon\|u\|_1$, which controls $\|u\|_0$ by (3) there. On compact principal sets after factoring the angle exponential, this scaled norm is equivalent to the ordinary base $L^2$ norm plus that of $\epsilon\partial_y$.

By (10) of [Gauge](../RingPerturbations/Gauge.md) this scaled norm is bounded, and $z\to z_c$ by exclusion on compact intervals of strict positive sign. Off any fixed neighborhood of the point $o$ of [Orbit](Orbit.md) the joint problem stays uniformly elliptic on the stationary $V$-invariant sector including the tip and infinity. For any invariant cutoff which is zero on a neighborhood of $o$ and constant on the ends, (11) of Gauge without the last angular terms there gives
$$
                         \|\chi u\|_{1,\epsilon}=O(\epsilon).      \tag{5}
$$
In fact $Eu=Du=0$. The commutators with the cutoff cost $O(\|u\|_0)$ in the unscaled negative and zero norms. This uses only estimates where the cutoff is supported and absorption by (3) of Spaces.

## 1. Local differential operator

Use fixed base coordinates $y$ from Orbit and stationary coordinate components on a small rectangle. Remove the angular exponential. In the flat coordinate integral $dy$ use the matrix differential operator $L=L_{\epsilon,z}$ representing $\epsilon^2 b_z$, where $b_z$ is (4) of Spaces, with the two angles integrated out. Include positive densities in the matrices. Thus $L$ is formally Hermitian, of order at most two in $\epsilon D_y=-i\epsilon\partial_y$. In this computation physical component fields can be used on the rectangle for all $z$. A change relative to the fixed spaces is a smooth invertible matrix with uniform bounds. The leading polynomial matrix $B(y,\eta,z)$ is the full principal symbol of the form at covector
$$
                     \xi=\zeta+\eta_i dy^i .
$$
Indeed each angular differentiation acts as multiplication by $ik$ times the corresponding component of $\zeta$. All coefficients of the remaining polynomial in scaled derivatives are $O(\epsilon)$ with fixed-order derivatives. By (5) we may take $f$ to be a localized $u$ after factoring, with a fixed cutoff supported on the small rectangle and equal to one on a neighborhood of $o$. In these coordinates
$$
             \|Lf\|_{L^2}\le C\epsilon,\qquad
              \|f\|_{L^2}\asymp1,\qquad
              \|\epsilon\partial_y f\|_{L^2}\le C .                \tag{6}
$$
The first bound uses just the first-order commutator with the cutoff. Here and below use the regularity of the kernel elements from [Solutions](../RingPerturbations/Solutions.md).

Let $\Pi$ be the flat orthogonal projection onto the kernel of $B_0=B(0,0,z_c)$, of complex dimension five. For some fixed $M,c>0$ and all sufficiently small $\delta\ge0$,
$$
 B+M B^2 \ \ge\
  c\left[(\delta+|y|^2+|\eta|^2+|\eta|^4)I+(1-\Pi)\right]           \tag{7}
$$
on the rectangle and all real $\eta$, as Hermitian matrices.

To see this put $p_g=g^{-1}(\xi,\xi)$. Near the center,
$$
          p_g\asymp \delta+|y|^2+|\eta|^2
$$
by the block form, the derivative and the Hessian. Temporarily allow the stationary angular and time covector components of the symbol to vary, keeping the base components fixed. Since the length differential in the covector is nonzero at $\zeta$, there is a nearby smooth real null covector $\widehat\xi=\xi+O(p_g)$ obtained by changing just one orbit component. This is an algebraic extension of the two principal symbols in the form, using the full bundle metrics for the gauge symbol. The null matrix there has a five-dimensional kernel, smooth in the point and covector, and no other small eigenvalues on its orthogonal complement. The derivative in squared length on the kernel is positive definite by (13) of [Sign](../RingPerturbations/Sign.md). That calculation applies equally to variation of the covector, since the gauge subspace remains a kernel of the Einstein symbol and the gauge square has zero first variation there on the joint kernel. In the decomposition at $\widehat\xi$ the upper block at $\xi$ is therefore $p_g$ times a uniformly positive matrix up to $O(p_g^2)$, the off-diagonal block is $O(p_g)$ and the other block stays invertible. Taking $M$ large makes the other block of $B+M B^2$ uniformly positive and the off-diagonal cost after completing the square is $O_M(p_g^2)$. Shrink the neighborhood if necessary. In replacing the moving projection by $\Pi$ its difference has size $O(|y|+|\eta|+\delta)$, whose square is controlled by $p_g$. This proves (7) locally. On bounded $\eta$ outside that neighborhood the matrix $B$ is invertible by the gauge symbol and strict sign. For large $\eta$, $B/|\eta|^2$ is uniformly invertible by positivity of the inverse base metric and the same symbol argument at pure base covectors. Increasing $M$ finishes (7), since $B^2$ is nonnegative.

## 2. A polynomial estimate with an error of order $\epsilon$

We give the localization argument for (7). If a Hermitian polynomial $A(y,\eta)$ of degree at most four in $\eta$ with smooth bounded coefficients and derivatives is nonnegative, its quantization, with coefficients placed on the left, satisfies
$$
       \operatorname{Re}(f,A(y,\epsilon D_y)f)
                         \ge -C\epsilon\|f\|_{2,\epsilon}^2,        \tag{8}
$$
where $\|f\|_{2,\epsilon}$ sums scaled base derivative norms through two. It is enough to have positivity near the support of $f$ by multiplying the polynomial by a square cutoff first.

For a verification use the real $L^2$-normalized Gaussian $G_\epsilon$ of width $\sqrt\epsilon$ on the base. Integrate the nonnegative Fourier pairing of $A(x,\eta)$ against the scaled Fourier transform of $G_\epsilon(y-x)f(y)$ over $x,\eta$, with unitary normalization. By Plancherel this is the sum of the terms with coefficients averaged against $G_\epsilon^2$ and terms with at least one scaled derivative falling on a Gaussian. The averaged coefficients differ from the original ones by $O(\epsilon)$ with two derivatives, by symmetry and Taylor. For exactly one derivative on the Gaussian use $\int G_\epsilon\partial_jG_\epsilon=0$ or integrate the derivative onto the coefficient, gaining $O(\epsilon)$. With two or more derivatives use $\int |G_\epsilon(\epsilon\partial)^\alpha G_\epsilon|=O(\epsilon^{|\alpha|/2})$. The bounds on these coefficient errors hold with two $y$ derivatives by changing the integration variable to $y-x$. Integrating by parts at most twice gives (8).

Apply (8) to the difference in (7). The leading polynomial of $L+M L^2$ is $B+M B^2$, with all discrepancies $O_M(\epsilon)$ in polynomial coefficients through degree four because every scaled derivative of a coefficient costs $\epsilon$. Formal symmetry and (6) give
$$
 \begin{split}
  &\delta\|f\|^2+\||y| f\|^2+\|\epsilon\partial f\|^2+
              \|\epsilon^2\partial^2 f\|^2+\|(1-\Pi)f\|^2\\
  &\hspace{22mm}\le C\left(\operatorname{Re}(f,Lf)+M\|Lf\|^2
                                  +\epsilon\|f\|_{2,\epsilon}^2\right)
                   \le C'\epsilon+C'\epsilon\|f\|_{2,\epsilon}^2 ,
 \end{split}                                                       \tag{9}
$$
where the first constant can be enlarged with a corresponding enlargement of the positive error in the parentheses. The highest derivative error is absorbed. In particular $\delta=O(\epsilon)$.

## 3. Compact rescaled limit

Set $t=\delta/\epsilon$ and after a subsequence take $t\to t_0\ge0$. The scaled functions
$$
                       F(Y)=d f(dY),\qquad Y\in\mathbb R^2
$$
are bounded in $H^1$ and in the norm $\||Y|F\|_2$ by (9). They converge on a further subsequence strongly in $L^2$ by Rellich compactness and the tail bound, to a nonzero function taking values in $\operatorname{ran}\Pi$. Also $\|\epsilon\partial_y f\|_2=O(d)$. Consequently if two such sequences after the same dilation have proportional limiting fields, a fixed nonzero linear combination canceling the limits tends to zero in the full scaled first norm. This last claim uses (5), the derivative bound, the common angular factor and the smooth fixed-space identifications at $z_c$. It holds also if the two parameters are different and both tend to $z_c$.
