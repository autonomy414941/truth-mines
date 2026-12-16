# Moving cusp: the entire stiff-outer triple branch

**Draft local result.** Suppose three light bodies tend to one restricted cusp with positive stiff Hessian \(h\) and nonzero reduced soft cubic, while the primary masses approach the cusp parameters. Write \(M\) for total light mass and \(R\) for their diameter. If \(M/R^3\) stays bounded away from zero, their physical points are eventually isolated in their own fixed-mass fibres. This holds for comparable distances and for a nested pair of arbitrary vanishing mass fraction. In combination with the comparable weak-interaction addenda, the remaining outer-triple regime is a nested pair with \(M/R^3\to0\).

## Uniform scales and the comparable chart

At one fixed physical configuration, let \(F\) denote the smooth external field including motion of the primaries, with their positions held fixed when evaluating \(F\) at different light positions. It has a bounded spatial Lipschitz constant \(C\) near the restricted site. For normalized weights \(w_i\), positions \(q_i\), weighted centre \(p\), and distances \(r_{ij}\), the weighted virial identity gives
\[
 M\sum_{i<j}w_iw_j/r_{ij}
 =\sum_i w_i(q_i-p)\cdot F(q_i)
 =\sum_{i<j}w_iw_j(q_i-q_j)\cdot(F(q_i)-F(q_j))
 \le C\sum_{i<j}w_iw_jr_{ij}^2 .
\]
Because the weights are positive before taking limits, \(M/R^3\le C\) independently of their ratios. Thus \(R\asymp\delta=M^{1/3}\).

For comparable distances set \(q_i=p+\delta Y_i\), with weighted mean \(\sum_i w_iY_i=0\). Use the common centre \(p\), the weighted mean force equation, and the mean-zero projected force equations divided by \(\delta\). The graph can be expressed in independent coordinates by eliminating one deviation with a weight bounded away from zero. Nonzero scaled gaps give analytic force laws. Smooth differences divided by \(\delta\) extend by divided differences; the light contribution to heavy motion has factor \(M\). At the limiting centre the projected equations are the rank-one linear equations with stiffness \(\operatorname{diag}(0,h)\) and ordered inverse-square pair forces. The horizontal equations give \(Lx=0\), where \(Lz=\sum_{j\ne i}w_j(z_i-z_j)/|Y_i-Y_j|^3\). Its kernel consists only of constants: at a positive-weight extreme in the positive-weight subsystem the row forces all positive sources equal, and each zero-weight row then fixes its own value. Thus all limiting horizontal coordinates coincide. The derivative of the horizontal relative equations is \(-L\) on the weighted mean-zero space, hence invertible; the vertical block is \(hI+2L\), invertible by strict row diagonal dominance and preserving that space. Mixed blocks vanish at the vertical configuration. This argument includes every zero-weight face.

## Nested chart and the small pair's effective stiffness

If a unique pair has gap \(r=o(R)\), put \(S\) for its total mass and \(p_P\) for its weighted centre. Subtraction of the two pair rows gives
\[
 (S/r^3)(q_2-q_1)=F(q_2)-F(q_1)
 -\mu_3\left(\frac{q_2-q_3}{|q_2-q_3|^3}-\frac{q_1-q_3}{|q_1-q_3|^3}\right).
\]
The last parenthesis is Lipschitz \(O(R^{-3})\) along the short segment. Hence \(S/r^3=O(1)\) and \(S/M\to0\). The pair-weighted mean cancels its internal force. Subtract the singleton equation from that mean and divide by \(\delta\); the limiting displacement \(Y=(p_P-q_3)/\delta\ne0\) solves
\[
 \operatorname{diag}(0,h)Y=Y/|Y|^3 .
\]
Therefore \(Y\) is vertical and \(|Y|^{-3}=h\). Along the inner pair segment, the derivative of the external field minus the singleton attraction tends to \(\operatorname{diag}(-h,3h)\): the derivative of \(z/|z|^3\) at a vertical vector has horizontal and vertical factors \(+|z|^{-3}\) and \(-2|z|^{-3}\). The pair-difference identity now forces \(S/r^3\to3h\), since its nonnegative limit is an eigenvalue of the effective matrix and \(-h<0\). The limiting inner direction is vertical and \(r\asymp S^{1/3}\), regardless of the split of \(S\).

For analytic variables use \(\epsilon=(S/M)^{1/3}\), \(p_P-q_3=\delta Y\), and \(q_2-q_1=\delta\epsilon V\), with \(p\) the all-light centre and the pair split an independent parameter. Use the pair-group versus singleton difference divided by \(\delta\), the pair difference divided by \(\delta\epsilon\), and the overall mean. All extend analytically: group interdistances are \(\delta\) times analytic vectors bounded away from zero, the pair gap is \(\delta\epsilon\) times its nonzero vector, and differences of smooth fields or of the scaled singleton force inside the pair are divided differences. Its mass is \(M(1-\epsilon^3)\), while the pair mass is \(M\epsilon^3\). The group block at \(\epsilon=0\) is independent of \(V\), with derivative \(\operatorname{diag}(-h,3h)\). The inner difference equation there is \(\operatorname{diag}(-h,3h)V=V/|V|^3\). Its derivative at the limiting vertical \(V\) is \(\operatorname{diag}(-4h,9h)\). Thus the combined relative block is triangular and invertible.

## The remaining centre equation

In either chart use the normal component of the overall mean equation to solve the centre's stiff coordinate together with the relative equations. At \(\delta=0\) the mean equation has no dependence on the scaled gaps, since all actual positions coincide and the mutual terms cancel exactly. Its stiff derivative is \(h\). The remaining scalar soft equation is analytic and, at \(\delta=0\), exactly the primary force reduced on its stiff graph. Its third derivative is nonzero at the cusp, so on a small neighbourhood the continued scalar force has nonvanishing third derivative for all nearby fixed mass parameters. Its local real zeros are isolated (indeed there are at most three on the interval). All analytic scales and weights were chosen from the masses, not a measured gap. This proves the asserted fixed-fibre isolation without a lower bound on any light mass ratio. No Lean proof is claimed.
