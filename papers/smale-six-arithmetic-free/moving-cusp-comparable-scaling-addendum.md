# Physical scaling of comparable soft triples at the moving cusp

**Draft local result.** Fix a restricted cusp with positive stiff Hessian and negative reduced cubic soft force. Let nearby primary masses vary. Consider three light bodies tending to that cusp, let \(M\) be their total mass and \(R\) their diameter, and assume all their pair distances are bounded below by a fixed positive multiple of \(R\) and \(L=M/R^3\to0\). Write \(\alpha,\beta\) for the linear and constant coefficients of the reduced force about its inflection point for the primary configuration alone. Then necessarily
\[
\alpha>0,\qquad X^2+M/R^3\le C\alpha,\qquad
|\beta|\le C\alpha^{3/2},\qquad M\le C\alpha^{5/2},
\]
where \(X\) is the maximum absolute soft coordinate. In the mass scale \(t=\sqrt{\alpha}\), these configurations are locally isolated in their fixed-mass physical fibres whenever the limiting scaled diameter \(R/t\) is positive, or whenever \(R/t\to0\) and the limiting common soft coordinate is a simple root of the normalized cubic. The latter root must have positive derivative. The conclusion concerns sequences approaching the cusp and holds eventually on each of the indicated convergent branches. The remaining comparable soft case is collapse onto a double root of the normalized cubic; nested and stiff outer distances are not included.

## Scale from the sign of the cubic

Use the same heavy rotation slice, stiff graph and Cartesian axes as in the moving-fold comparable-triple addendum, but centre the graph at the zero of the second derivative of its reduced force. This point continues analytically since the third derivative is nonzero. With \(z_i\) the displacement of each stiff coordinate from the graph and \(Z=\max |z_i|\), the smooth force components are
\[
F_s=f_\sigma(s)+A_\sigma(s,z)z+O(M),\qquad
F_{\rm stiff}=h_\sigma(s,z)z+O(M).
\]
Here \(f_\sigma(s)=\beta+\alpha s-K_\sigma s^3+O(s^4)\), \(K_\sigma\to K>0\), \(h_\sigma\to h>0\), and both \(A_\sigma\) and the graph slope tend uniformly to zero on the shrinking configurations. Write \(o(1)\) for either of these uniform bounds. The heavy correction is analytic with factor \(M\), by the regular primary slice and absence of heavy-light collisions. As all mutual distances are comparable, the stiff equations give \(Z\le C[M+L(o(1)R+Z)]\). Absorb \(CLZ\), and use \(M=LR^3\) to obtain \(Z=o(LR)\). Thus all stiff gaps are \(o(R)\), and all soft gaps are comparable to \(R\). The error in each Cartesian soft equation is \(o(LR)\).

Label the extremes \(s_-\le s_+\) and put \(D=s_+-s_-\asymp R\). The difference of their mutual soft forces is at least \(LD\): for each source its two nonnegative numerator contributions add to \(D\), with every nonzero denominator bounded above by \(R^3\); self rows contribute zero. The exterior force secant, on the other hand, is
\[
\frac{f_\sigma(s_+)-f_\sigma(s_-)}D
=\alpha-K_\sigma(s_+^2+s_+s_-+s_-^2)+O(X^3)
\le \alpha-cX^2.
\]
The \(o(LR)\) error is \(o(L)\) after division by \(D\), proving the first two estimates. Since \(R\le CX\), the bound on \(M\) follows. Each individual mutual force is \(O(LR)\); any one row now gives the bound on \(\beta\).

## Analytic chart with positive scaled diameter

Write \(s_i=tY_i,\ z_i=t^3 Z_i,\ M=t^5\lambda\), and \(\beta=t^3\gamma,\ \alpha=t^2\). The normalized weights are fixed in each fibre. All variables are bounded, with distinct limiting \(Y_i\). Divide the stiff equations by \(t^3\). They extend analytically, with limiting rows \(hZ_i\), because the graph slopes and the heavy correction divided by \(t^3\) vanish. More explicitly the graph difference divided by \(t\) is analytic by the difference quotient, and pair norms divided by \(t\) have analytic nonzero square-root branches. Subtract the constant and linear Taylor terms in \(f_\sigma\) before dividing by \(t^3\), then insert the displayed scaled coefficients as independent parameters. After eliminating the stiff variables, the normalized soft equations are analytic with central fibre exactly the ordered three-body cubic system of the pole addendum, since \(A_\sigma\to0\). That addendum gives isolated complex zeros for all limiting weights and \(\lambda\), including zero. A small ball around such a zero has no central zeros on its boundary; nearby fibres have none there either, and their compact complex analytic zero sets inside the ball are finite. This proves the required physical isolation without assuming a simple soft Jacobian.

## Fully collapsing relative scale at a simple root

If \(R/t\to0\), then \(L/t^2\) is bounded and the normalized mutual forces are \(O(LR/t^3)=o(1)\). The common limiting \(Y_*\) is a root of \(p(Y)=\gamma+Y-KY^3\). The extreme secant shows \(p'(Y_*)\ge0\). Suppose \(b=p'(Y_*)>0\). Upper and lower bounds on the mutual extreme difference, together with its \(o(LR)\) smooth error, give \(L\asymp t^2\). Thus \(R\asymp ta\) for \(a=(M/t^5)^{1/3}\to0\). The normalized primary force has an analytically continued simple root \(Y_*(t,\sigma,\gamma)\); the single-row force bound and the lower bound on the nearby derivative give \(|s_i-tY_*|=O(R)\).

Put \(s_i=tY_*+ta V_i,\ z_i=t^3a W_i\). Again the remaining normalized gaps are nonzero, so divided pair norms have analytic branches, and the graph increment divided by \(ta\) is analytic. The divided heavy correction carries factor \(M/(t^3a)=t^2a^2\). The stiff and soft rows divided by \(t^3a\) extend by subtracting the exact primary root and taking divided differences, with central stiff rows \(hW_i\) and soft rows \(b V_i-\sum_{j\ne i} w_j(V_i-V_j)/|V_i-V_j|^3\) on the real ordered chart. The real soft Jacobian has diagonal \(b+2\sum_{j\ne i}w_j/|V_i-V_j|^3\) and nonpositive off-diagonals of total magnitude \(2\sum_{j\ne i}w_j/|V_i-V_j|^3\). Strict row diagonal dominance gives invertibility even for zero limiting weights. The implicit function theorem completes this subcase. All scales and centres used in these fixed-fibre charts are functions of the mass parameters; neither \(R\) nor a solution-dependent gap is held fixed.

No Lean proof or claim of uniform finiteness near the entire cusp is made.
