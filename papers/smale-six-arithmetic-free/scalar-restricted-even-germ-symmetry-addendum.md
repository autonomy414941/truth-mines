# Even force germs require a central primary or an equal antipodal pair

**Draft obstruction for the remaining scalar light-pair case.** For a finite planar configuration of distinct positive Newtonian primaries, at a scalar restricted equilibrium the force-coordinate germ \(\gamma\) of the isotropic-gap addendum can be even only if either a primary is at the rotation centre, or two primaries of **equal mass** are antipodal about that centre. For a noncollinear four-body primary central configuration this reduces the possible even-germ shapes to a centred equilateral triangle with a central primary, or a rhombus with equal masses on each pair of opposite vertices. Together with the earlier local analysis, other noncollinear primary configurations cannot obstruct the small-two-light result, even at an equal limiting light ratio and a scalar restricted site. This is a necessary condition, not a claim that the listed shapes produce even germs or nonisolated fibres. No independent review or Lean proof is claimed.

## A paired algebraic curve

Place the rotation centre at the origin in global isotropic coordinates \(z,w\), with source coordinates \((z_j,w_j)\) and positive masses \(m_j\). Write
\[
 c_j=m_j/r_j^3,\qquad r_j^2=(z-z_j)(w-w_j),\qquad
 F_w=\lambda w-\sum c_j(w-w_j),\quad F_z=\lambda z-\sum c_j(z-z_j).
\]
All signed distance variables are retained on the algebraic cover; the local real branch chooses the positive signs. Relative to the scalar site, the implicit restricted germ \(F_w=0\) has the force coordinate \(u=F_z\), with \(w=w_{\rm site}+\gamma(u)\). Its nonconstancy was proved in the isotropic-gap addendum. If \(\gamma\) is even, a neighbourhood of that germ supplies paired solutions with the same \(w\) and opposite \(u\). Consequently an affine algebraic locus, given by both sets of distance equations, both \(F_w=0\) rows, the common \(w\), and \(F_z+\widetilde F_z=0\), has an algebraic curve on which \(w\) is nonconstant. One can obtain such a curve by taking a component with dominant \(w\)-projection and cutting to a curve whose projection is still dominant. Work on its smooth projective normalization and choose a pole of \(w\).

## Expansion at the pole

Consider either of the two points over that pole. If \(z\) also has a pole, each \(c_j\to0\), contradicting \(F_w/w=0\). If \(z\) has finite limit distinct from every \(z_j\), again all \(c_j\to0\). Thus \(z\to z_i\) for a unique \(i\). For \(j\ne i\), \(c_j=O(w^{-3/2})\), so \(F_w=0\) gives \(c_i=\lambda+O(w^{-1})\). In particular
\[
 r_i^2=A_i+O(w^{-1}),\qquad A_i^3=m_i^2/\lambda^2,\qquad
 z-z_i=A_i/w+O(w^{-2}).
\]
The expansions are local Puiseux expansions at the chosen pole; all estimates can be compared in a common fractional power of \(1/w\). To isolate the integer-power coefficient, eliminate \(c_i\) in \(F_z\) by the equation \(F_w=0\). This gives the exact identity
\[
 F_z=\lambda z_i-\lambda w_i\,\frac{z-z_i}{w-w_i}
 +\sum_{j\ne i}c_j\left[z_j-z_i+(z-z_i)\frac{w_i-w_j}{w-w_i}\right].
\]
Every \(j\ne i\) term has a leading order \(w^{-3/2}\) and error \(O(w^{-5/2})\): its squared distance is \((z_i-z_j)w(1+O(w^{-1}))\). Hence
\[
 u=\lambda z_i+D_iw^{-3/2}-\lambda w_i A_i w^{-2}+O(w^{-5/2})
\]
for a branch-dependent \(D_i\), with no other contribution of order \(w^{-2}\).

For the paired point write analogous expansions with source \(i'\). From \(u+\widetilde u=0\), the constant term gives \(z_{i'}=-z_i\). Since these are real primary locations in isotropic notation, \(w_{i'}=-w_i\) as well. If \(z_i=0\), a source is at the rotation centre and this argument stops. Otherwise \(w_i\ne0\), so the \(w^{-2}\) coefficient forces \(A_{i'}=A_i\). Cubing and using positivity gives \(m_{i'}=m_i\). No choice of the other square-root signs affects this conclusion.

## Consequence for four primary bodies

If a noncollinear four-body central configuration has a primary at the centre, the three other position vectors have rank two and their mass-weighted sum is zero. The force equation at the central primary gives another positive null vector, with each coefficient additionally divided by the cube of its radius. The rank-two nullspace is one-dimensional, so the three radii agree. Removing the central radial force leaves a noncollinear three-body central configuration; hence it is equilateral and its three masses are equal from the centred moment condition.

Otherwise suppose two opposite positions \((\pm a,0)\) have the equal mass just proved. Noncollinearity and the vertical centre-of-mass relation force both other primaries off the line, with opposite nonzero vertical coordinates. The vertical force equation at each axial primary forces its distances to these two companions to be equal. Comparing their two equal-distance equations gives the same horizontal coordinate for the companions and opposite vertical coordinates. The vertical centre-of-mass relation now gives equal companion masses, and the horizontal relation makes their common horizontal coordinate zero. The four vertices are therefore a rhombus with equal opposite masses.

The even-germ obstruction is now confined to these symmetry classes in the noncollinear four-primary problem, and to the corresponding central or equal-antipodal arrangements in the collinear case. The proof uses an algebraic continuation of the restricted curve, not a claim that the light pair remains a real pair along the pole.
