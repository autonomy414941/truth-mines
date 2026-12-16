# Three comparable soft gaps in the moving-cusp model

This is a local algebraic input, not an assertion of uniform six-body finiteness near the moving restricted cusp. It removes the need for a genericity assumption in the central three-particle soft model whenever both scaled gaps stay nonzero. The missing steps are the physical blow-up estimates and the charts with a collapsing scaled gap.

## Proposition

Let \(P\in\mathbb C[X]\) have positive degree, \(a,b,c\geq0\) satisfy \(a+b+c=1\), and \(\kappa\in\mathbb C\). In the complex chart continued from real order \(x_1<x_2<x_3\), put \(u=x_2-x_1\) and \(v=x_3-x_2\). On the open set \(uv(u+v)\ne0\), the equations
\[
P(x_1)=\kappa[-b/u^2-c/(u+v)^2],\quad
P(x_2)=\kappa[a/u^2-c/v^2],\quad
P(x_3)=\kappa[a/(u+v)^2+b/v^2]
\]
have only finitely many complex solutions. In particular this holds for the moving-cusp central polynomial \(P(X)=\beta+\alpha X-KX^3\), \(K\ne0\), at every fixed central parameter, including zero normalized interaction and zero limiting mass fractions.

## Proof

If \(\kappa=0\), the coordinates independently belong to the finite root set of \(P\). Otherwise suppose there is an irreducible algebraic curve in the collision-free solution locus. Work with its meromorphic coordinates on its smooth projective normalization. If \(t=v/u\) is constant, it is neither \(0\) nor \(-1\). If \(u\) is nonconstant it has a pole. There all three right sides vanish and hence all three coordinates are bounded, contradicting \(u=x_2-x_1\). If both \(u,t\) are constant, the first equation makes \(x_1\) constant, also impossible.

If \(t\) is nonconstant, reverse indices and send \(x_i\mapsto -x_{4-i}\) and \(P(X)\mapsto-P(-X)\) if necessary to arrange \(b+c>0\). This replaces \(t\) by \(1/t\). Choose a point where \(t=0\).

1. If \(u\) has a pole, the first right side tends to zero, so \(x_1\) is bounded. Then \(x_2/u,x_3/u\to1\). The weighted sum \(bP(x_2)+cP(x_3)=\kappa a[b/u^2+c/(u+v)^2]\) tends to zero by cancellation of the singular mutual pair term. But its leading coefficient relative to \(u^{\deg P}\) is \((b+c)\operatorname{lc}(P)\ne0\).
2. If \(u\to0\), all coordinate differences tend to zero. If one coordinate has a pole, all have its leading term; the sum \(aP(x_1)+bP(x_2)+cP(x_3)=0\) then has nonzero leading term. Hence all coordinates are bounded, but multiplying the first equation by \(u^2\) and taking limits gives \(0=-\kappa(b+c)\).
3. If \(u\) tends to a finite nonzero value, the first force and hence \(x_1\) are bounded, so all coordinates are bounded. Yet \(v^2[P(x_3)-P(x_2)]\to\kappa(b+c)\ne0\).

All cases contradict a curve. A positive-dimensional complex algebraic locus contains an algebraic curve, by taking successive hypersurface sections of an affine component in the collision-free open set. With no such curve, the locus is zero-dimensional and finite.

## Use and limitations

The proof does not require a simple Jacobian. Once an analytic moving-cusp chart has been constructed using mass-based scale and fixed-fibre parameters, every noncolliding central solution of the displayed system is an isolated complex zero. The local finite-fibre argument can then use the isolated zero, rather than try to prove nonsingularity. This does not bound the number in the original six-body fibre. It does not treat a scaled gap tending to zero or justify replacing the physical chart by these equations before deriving its scale estimates. No formal proof is claimed.
