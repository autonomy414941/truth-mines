# Collinear primaries and the full four-primary/two-light transfer

**Draft boundary-regime theorem.** For every fixed positive four-primary mass vector \(m\), there exist a neighbourhood \(U\) of \(m\) and \(\varepsilon>0\) such that every positive primary vector in \(U\), augmented by any two positive lights of total mass below \(\varepsilon\), has finitely many planar central configurations modulo direct similarities. Neither an arithmetic condition nor a lower bound on the light mass ratio is required. This closes the collinear scalar case left open by the transfer, isotropic-gap and noncollinear addenda. It does not address six-mass vectors away from this small-two-light region. The proof candidate is not independently reviewed or Lean-verified.

## A pole over a central primary on the line

At a scalar site with an even force-coordinate germ, use the paired algebraic curve with common \(w\) and opposite \(u=F_z\) from the even-germ addendum. At a pole of \(w\), first suppose that both branches approach the central primary, placed at zero. The other three real source positions must lie two on one side and one on the other. Orient so the two lie on the positive side. Put \(\epsilon=w^{-1/2}\), let \(D_j=[\epsilon^3]c_j\) for the other sources, and put \(D=\sum D_j,\ E=\sum z_jD_j\). The \(\epsilon^3\) and \(\epsilon^8\) coefficients of \(u\) are \(E,AD^2/\lambda\), where \(A^3=m_c^2/\lambda^2>0\). These are the same central-source formulas as in the centred-triangle replay; the \(\epsilon^8\) coefficient does not require equal outer radii. On each branch the solitary-side coefficient is nonzero and perpendicular in complex phase to the two other coefficients, since the source positions have opposite real signs. In particular \(D\ne0\).

Comparison of \(E\) on the two branches forces the solitary-side term to reverse its sign. Unless the two other signed terms cancel and remain unchanged, their signs both reverse as well: equality of two sums with independently signed nonzero terms forces reversal of both, except when the two magnitudes agree. If both reverse, \(D'=-D\) and the \(\epsilon^8\) comparison forces \(A'=-A\), impossible. The remaining alternative therefore requires equality of the two positive-side magnitudes \(m_j/\sqrt{z_j}\). Normalize their positions to \(1,t^2\) with \(t>1\) and their masses to \(1,t\). Centre of mass and vanishing force at the central primary then put the lone other body at \(-t\) with mass \(M=(1+t^3)/t\).

Now write \(D=d+e\), \(D'=-d+e\), where \(d\) is the solitary-side coefficient and \(e\) the sum of the two others, in orthogonal complex phases. The square of their magnitude ratio is
\[
 q=|e/d|^2=\frac{t(t-1)^2}{(t^2-t+1)^2}\le1/4 .
\]
The inequality follows by writing \(|e/d|=v/(1+v^2)\), \(v=(t-1)/\sqrt t\). The \(\epsilon^8\) test says \((D/D')^2=-A'/A\); cubing gives \((D/D')^6=-1\). With the perpendicular phases this implies \(1-15q+15q^2-q^3=0\), hence \(q^2-14q+1=0\). There is a second necessary comparison: writing \(G=\sum z_j^2 D_j\), the \(\epsilon^5\) coefficient of \(u\) is \(\tfrac32(AD+G)\). In the two-side cancellation arrangement \(G+G'=-2t^2 e\). Combining the \(\epsilon^5\) and \(\epsilon^8\) comparisons gives
\[
 -2A dD/D'=2t^2 e .
\]
As \(|D/D'|=1\), this requires \(|A|=t^2|e/d|\), or \((m_c/\lambda)^4=t^{12}q^3\). The physical primary equations at \(1\) and \(-t\) are
\[
 \lambda=m_c+\frac{M}{(1+t)^2}-\frac{t}{(t^2-1)^2},\qquad
 t\lambda=\frac{m_c}{t^2}+\frac1{(t+1)^2}+\frac{t}{(t^2+t)^2}.
\]
Their determinant is nonzero at \(t>1\), so solve for \(m_c/\lambda\). The exact verifier proves that the numerator of the resulting fourth-power condition is coprime to the numerator of \(q^2-14q+1\). This excludes a central pole.

## A pole over an equal antipodal pair on the line

Otherwise the preceding pole lemma gives opposite, equal-mass primaries at \(\pm a\). The other two bodies lie on opposite sides with weighted first moments equal. The sum of the force equations at \(\pm a\) then says that the two other distances from the origin give the same value of \(H(x)/x\), where
\[
 H(x)=\frac{\operatorname{sgn}(a-x)}{(a-x)^2}-\frac1{(a+x)^2}.
\]
For \(0<x<a\), \(H(x)/x=4a/(a^2-x^2)^2\) is positive and strictly increasing. For \(x>a\) it is negative and strictly increasing, since each negative reciprocal of \(x(x\pm a)^2\) increases. Thus the other two distances coincide and their masses are equal. Normalize the primaries to \(\pm1,\pm r\), \(r>1\), with masses \(k\) and \(1\) on the respective pairs. Their equations give
\[
 k=\frac{17r^4-2r^2+1}{r^2(r^5-2r^3-8r^2+r-8)},\qquad
 \lambda=k/4+(r+1)^{-2}-(r-1)^{-2}.
\]

At an outer pole source \(+r\), the three leading \(\epsilon^3\) terms of the force are individually real, up to sign, with magnitudes \(\alpha=1/\sqrt{2r}\), \(\beta=k/\sqrt{r+1}\), \(\gamma=k/\sqrt{r-1}\). For the paired source \(-r\) the three are imaginary. They can sum to zero only if each signed sum separately vanishes. At an inner pole source \(+1\) their phases are two real and one imaginary, with magnitudes \(\alpha=k/\sqrt2,\ \beta=1/\sqrt{r+1},\ \gamma=1/\sqrt{r-1}\); the phases are reversed at \(-1\). Thus \(|\pm\alpha\pm\beta|=\gamma\) is necessary. In either case a necessary squared condition is
\[
 (\alpha^2-\beta^2-\gamma^2)^2-4\beta^2\gamma^2=0.
\]
The verifier isolates all roots \(r>1\) of the two rational numerators: two for the outer and four for the inner condition. Two of the inner roots have \(k<0\) and are inadmissible. For the four other enclosures, the restricted Hessian cannot be scalar. An axial test point has unequal diagonal entries \(\lambda+2W\) and \(\lambda-W\), where \(W=\sum m_j/r_j^3>0\). In each open half-plane there is at most one test point: in coordinates \((x,x^2+y^2)\) the restricted potential is a linear function plus a sum of strictly convex inverse-square-root terms of affine squared distances with spanning gradients. The coordinate domain above the parabola is convex and the Hessian there is positive definite. Reflection of the symmetric primaries across the transverse axis then requires the off-axis points to have \(x=0\). Their height \(y>0\) satisfies the strictly monotone equation
\[
 \lambda=2k/(1+y^2)^{3/2}+2/(r^2+y^2)^{3/2}.
\]
The interval replay brackets this root and excludes zero from \(3^{-1}(H_{xx}-H_{yy})/2\), namely \(k(1-y^2)/(1+y^2)^{5/2}+(r^2-y^2)/(r^2+y^2)^{5/2}\). This excludes every admissible pole candidate at a scalar site.

Every collinear scalar restricted germ is therefore non-even. The noncollinear addendum already excludes even germs at the noncollinear limiting configurations. Combining their conclusions with the isotropic-gap and general four-primary transfer charts removes the last local collision obstruction: for an alleged sequence of infinite fibres, take a nonisolated physical point in each semialgebraic fibre and pass to a restricted limiting allocation by the compactness theorem. The relevant chart excludes the sequence. This proves the stated small-two-light regime, including degenerate four-body primaries, subject to independent review of the analytic argument.
