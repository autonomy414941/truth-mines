# Moving cusp: the coupled secondary fold with a resolved outer gap

**Draft local closure.** In the nested weak-outer geometry, suppose the outer separation stays nonzero in the mass scale \(t=\sqrt{\alpha}\). The preceding stiff- and soft-inner addenda handle the stiff branch and positive effective soft stiffness. This note treats zero effective soft stiffness, even when the singleton also lies at a double root. It completes the resolved-outer-gap geometry at the moving cusp. It does not address an outer separation collapsing in the mass scale.

## Independent gap and force variables

Keep the mass parameters of the preceding soft-inner chart, but replace its mass-only inner scale \(a\) by an independent normalized positive gap \(d=(s_2-s_1)/t\), and introduce independently \(n=(S/t^5)/d^3\). In the present branch \(d,n\to0\). Distribute the gap \(td\) about the soft pair centre \(tY_P\). Take the two group stiff graph deviations \(t^3W_P,t^3W_Q\) and the difference of the pair deviations \(t^3d U\) as before, with the internal pair weights used for the distribution. The estimates of that addendum give \(W_P,W_Q,U\to0\). The normalized inner vertical gap divided by \(td\) is a graph divided difference plus \(t^2U\); the inner Euclidean norm is continued as \(td\) times its nonvanishing analytic factor from the real ordered branch. The outer norm branches are analytic because the normalized outer gap is nonzero.

Divide the two group stiff rows by \(t^3\) and the inner stiff difference by \(t^3d\). The mutual coefficient in the latter is now \(n\), with its directional norm factor analytic, and all other divisions use the same graph and smooth divided differences as in the soft-inner addendum. These rows extend analytically and retain central derivative \(hI\) in \(W_P,W_Q,U\). The soft group rows divided by \(t^3\) and the soft inner difference divided by \(t^3 d\) likewise extend after this normal solve. In particular the mutual part in the inner difference is \(n\) times its analytic directional factor, not an actual pole in these independent variables. All physical equations are recovered by imposing \(nd^3=S/t^5\) with the mass parameters fixed.

## Eliminating two outer coordinates at the fold

Denote the two normalized group rows by \(F_P,F_Q\), and the divided soft inner difference by \(D_P\). At the central \(t=d=n=0\) the group equations are the two-particle cubic equations. Let \(P,Q\) be the limiting normalized locations. The derivative of \(F_P\) with respect to \(P\) is the effective stiffness \(B=0\), and the derivative of \(D_P\) with respect to \(P\) is the effective second derivative \(E''(P)\ne0\) established in the soft-inner addendum.

If the limiting outer interaction \(\lambda_0\) is positive, the limiting pair fraction is zero. In this case \(\partial_Q F_P=-2\lambda_0/|P-Q|^3\ne0\), so \(D_P,F_P\) solve analytically for \(Y_P,Y_Q\). This choice does not divide by the singleton derivative. In particular it covers a simultaneous double root at \(Q\). For a concrete check of this necessity, take \(P-Q=1,\ K=48/25,\ Q=-5/12,\ \lambda_0=12/25\) and choose the constant term of \(p\) so \(p(Q)=0\). Then \(p'(Q)=B=0\) while \(E''(P)=-48/5\) and \(\partial_Q F_P=-24/25\).

If \(\lambda_0=0\), use \(D_P,F_Q\) instead. The two limiting points are distinct roots of \(p(Y)=\gamma+Y-KY^3\); the pair point is a double root, so the singleton point is simple. The determinant is \(p''(P)p'(Q)\ne0\). This also covers a nonzero limiting pair fraction since all normalized inter-group forces vanish when \(\lambda_0=0\).

In both cases the remaining group row is a scalar holomorphic residual \(\Phi(d,n;\theta)\) on a product of fixed small discs around \((0,0;\theta_0)\), where \(\theta\) denotes the other mass parameters. The physical scales and remaining mass parameters are fixed along each fibre; the introduced gap is not held fixed.

## The annulus rules out a nonisolated fibre

At the central mass parameters and \(n=0\), \(\Phi(d,0;\theta_0)\) is not identically zero. Otherwise for all small positive \(d\) the central group equations and divided difference would hold simultaneously. If \(\lambda_0>0\), the pair has zero fraction, the singleton is a root of the fixed cubic, and the two massless test locations each solve that cubic minus the inverse-square singleton force on their side of \(Q\). After clearing the nonzero denominator this is a nonzero polynomial in either test location. Hence there are finitely many such ordered pairs and finitely many possible gaps, a contradiction. If \(\lambda_0=0\), all three locations are roots of the fixed cubic, with the same contradiction. Choose a fixed small positive \(d_*\) with nonzero residual.

For a sequence of nearby fixed physical masses put \(\eta=S/t^5>0\). On the connected complex annulus
\[
 (\eta/r_n)^{1/3}<|d|<r_d
\]
contained in the product chart after substitution \(n=\eta/d^3\), the remaining scalar equation is holomorphic. A nonisolated physical zero would imply the substituted residual vanishes identically on that annulus. For all sufficiently small masses along the sequence, \(d_*\) belongs to it and the residual there converges to \(\Phi(d_*,0;\theta_0)\ne0\), a contradiction. This is an identity-theorem argument, not a claim that the limiting eliminated Jacobian is nonsingular in the gap. It remains valid at vanishing pair fractions and simultaneous double roots. No Lean proof is claimed.
