# Moving cusp: control of the nested weak-outer scale

**Draft scale reduction, not yet a local-fibre theorem.** This removes an uncontrolled primary-asymmetry scale in the last untreated triple-cluster geometry of the moving cusp: a short pair of gap \(r=o(R)\), a singleton at distance comparable to \(R\), and \(L=M/R^3\to0\). The reduction applies uniformly to vanishing short-pair mass fractions and either inner eigenvalue branch. In this geometry the mass-only soft scale \(t=\sqrt{\alpha}\) is forced by
\[
 \alpha>0,\qquad X^2+L\le C\alpha,\qquad
 |\beta|\le C\alpha^{3/2},\qquad M\le C\alpha^{5/2}.
\]
Here \(X\) is the maximum absolute soft coordinate and \(\alpha,\beta\) are the reduced primary force's linear and constant terms at its inflection point. The remaining issue is isolation of the coupled two-group and inner charts at this scale, not its existence.

## Exact unfolding coordinates

Take base vertices \((-\tfrac12,0),(\tfrac12,0)\), apex \((0,\sqrt3/2)\), and normalized primary masses \((1+d,1-d,c)\). At the axial cusp let \(y\) be its height, \(u=y^2+1/4\), \(b=\sqrt3/2-y\). The axial field is \(F_y=(2+c)y-c\sqrt3/2-2y/u^{3/2}+c/b^2\), and its horizontal Hessian entry is \(A=2+c-2/u^{3/2}+(3/2)u^{-5/2}-c/b^3\). The horizontal force is identically zero on the axis at \(d=0\). At the cusp \(f'=f''=0\), so motion of the reduced inflection centre makes no first-order contribution to \(\alpha,\beta\). Reflection gives \(\beta_c=\alpha_d=0\), and direct differentiation gives
\[
 \beta_d=1-u^{-3/2},\qquad
 \alpha_c=1-b^{-3}-A_y (b^{-2}-b)/(\partial_yF_y).
\]
The exact outward-rounded replay uses the previously certified cusp intervals and verifies \(\beta_d\in(-2,-1)\), \(\alpha_c\in(10,15)\), \(\partial_yF_y\in(10,20)\). Thus the unfolding map is a local diffeomorphism. In particular, writing \(D\) for the primary parameter displacement, \(D\le C(|\alpha|+|\beta|)\).

## Group projection estimates

Use the stiff graph \(y=\psi(s)\) of the unperturbed relevant primary field translated to the reduced inflection point. Then \(\psi'(s)=O(X+D)\) on the cluster, since the reference graph has zero slope at the cusp. Let \(z=y-\psi(s)\), \(Z=\max_i|z_i|\), \(\delta=M^{1/3}\), and \(\nu=S/r^3\) where \(S\) is the pair mass. The pair-difference identity gives \(\nu=O(1)\), since the outer derivative is bounded by \(O(L)\); hence \(\nu r\le C\delta\) and \(\nu r^2\le C\delta^2\). Stiff rows give \(Z\le C[M+L((X+D)R+Z)+\delta]\), so \(Z=O(\delta)=o(R)\). In particular the outer groups are horizontally separated by a quantity comparable to \(R\), and \(R\le CX\).

Project onto the graph tangent \((1,\psi'(s))\), varying from row to row. For the unperturbed primary field the projected force is the \(s\)-derivative at fixed \(z\) of the pulled-back potential. That potential has the form \(V_0(s)+h(s)z^2/2+O(z^3)\) with analytic coefficients. At the symmetric cusp \(h'(0)=0\) by reflection. Thus the smooth error in each projected row is \(O((X+D)\delta^2+M)\), including the heavy perturbation and the cubic remainder.

The projected internal pair residue in its mass-normalized mean is bounded by \(C\nu|d_s d_y|\), where \(d_s,d_y\) are its Cartesian gap components: the cancellation defect uses the difference of graph slopes. In the pair difference equation the segment-averaged effective matrix tends to \(\operatorname{diag}(0,h)\). Its mixed entry is \(O(X+D+M+L(X+D+\delta/R))\), by the primary Hessian and the cross derivatives of the inverse-cube outer force along the pair segment. Since the two limiting eigenvalues are distinct, one component of the gap is bounded by that mixed-entry bound times \(Cr\), by the transverse row whose denominator stays away from zero. Accordingly the projected pair residue is at most
\[
 C\left[(X+D)\delta^2+M\delta^2+L\delta^3/R\right].
\]
This does not require a lower bound on \(\nu\) or on the normalized pair weights. The outgoing projected forces between outer groups have opposite signs. Their difference is at least \(c LR\), because horizontal components are comparable to \(R\), vertical components are \(o(R)\), and the two opposite-source total fractions add to one. In the all-light mean the cross-group projected defects are at most \(C L R[(X+D)R+\delta]=O(LR^2)\), by the product of a tangent difference \(O(R)\) and the outer vertical gap.

## Absorption

The mean of all three soft rows now gives
\[
 |\beta|\le C\bigl(|\alpha|X+X^3+(X+D)\delta^2+LR^2\bigr).
\]
Here \(M=LR^3\), and the pair term \(L\delta^3/R\) is \(o(LR^2)\). Substitute into \(D\le C(|\alpha|+|\beta|)\) and absorb \(D\delta^2\):
\[
 D\le C\bigl(|\alpha|+X^3+X\delta^2+LR^2\bigr).
\]
The primary secant between a pair member and the singleton is \(\alpha-K(s_i^2+s_i s_j+s_j^2)+O(X^3)\), and the quadratic expression is at least \(cX^2\) uniformly in both comparisons. Indeed the pair length is \(o(R)\), the cross gap is comparable to \(R\), and either the pair or the singleton reaches the maximum \(X\). Averaging these secants with their positive gap factors and dividing by the averaged outer gap yields an upper bound \(\alpha-cX^2\), before projection errors. The displayed residue and smooth-error bounds contribute only \(o(X^2+|\alpha|+L)\) after division by \(R\): use \(R\le CX\), \(\delta/R\to0\), \(M/R=LR^2\), and the bound on \(D\). Comparison with the outgoing lower bound proves \(X^2+L=O(\alpha)\) and forces \(\alpha>0\). The mass bound follows from \(M=LR^3\), and substitution into the mean proves the claimed bound on \(\beta\).

The remaining task is to resolve the outer two-group equations and then the short-pair equations in their joint blown-up fibre, especially when the pair fraction or the outer normalized interaction tends to zero. Neither the exact unfolding replay nor this scale reduction proves those local fibres finite. No Lean proof is claimed.
