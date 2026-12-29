# The square-root test X. A finite number of stationary shells cannot repair the neighboring-maximum weight

Strengthening VIII after IX. We now allow **any fixed finite set of extra stationarity equations**, using different inner data. This is local. No global stationary counterexample is asserted.

## 1. Result

Use the actual combined numerator \(A_C=e_C+\eta_C Y_C-\ell_C-s_C\) of VII, with half the symmetric edge term allotted at each end. Put \(m_C=\max_{D=C\ {\rm or}\ D\sim C}u_D\) and
\[
                  \eta_C=u_C^{-1} w(m_C/u_C).
\]
Suppose \(w(1)=1,\ w'(1)=-\kappa\ne0\) and w is positive and one-sided \(C^2\) near 1. This includes (17) in the one-shell proposal, for which \(\kappa=1/4\), and each of
\[
 1/\sqrt{u_Cm_C},\qquad 2/(u_C+m_C),\qquad 1/m_C,\qquad
                  (1/u_C+1/m_C)/2 .
\]

**Theorem.** For every nonempty finite set H of cubes, every finite set of links where stationarity is required, and every finite constant B, there are compactly supported SU(2) fields on the infinite lattice satisfying the specified equations and those on all cubes in H, with positive plaquette real parts and arbitrarily small positive total Wilson action, such that
\[
                    A_C>B u_C^2>0\qquad(C\in H)                                  \tag{1}
\]
for \(B>0\), with the same conclusion using any positive majorant otherwise. They can have noncommuting plaquettes at a common basepoint **inside H**. The weights are needed only in and immediately around H, where all amplitudes are positive. They can be extended to arbitrary positive bounded weights elsewhere. Continuous regularizations preserving the local values in the limit work for sufficiently small regulator after the field is fixed.

Thus taking any fixed number of shells, testing stationarity on all their links and even paying the *total action* of the resulting field cannot prove the proposed local estimate for this class of weights. This includes any positive averaging of the indicated \(A_C\) on the fixed region. A necessary condition for such a rule is \(w'(1)=0\). The result does not address a global sum, a changed flux allocation, a new compensating term involving nonstationary exterior links, or the reciprocal weight \(\kappa=0\).

## 2. Infinitesimal field and the cubic coefficient

Number directions 0 to 3. On the first three coordinates measured relative to \((1/2,1/2,1/2)\), put the potential below on direction-3 links, independent of the fourth coordinate. Set all other components to zero. Use one fixed unit imaginary quaternion as color.
\[
 a(t,y,z)=t+\lambda(t^2/2-(y^2+z^2)/4)
              +\mu\lambda^2(t^3/6-t(y^2+z^2)/4).
\]
This is discrete harmonic exactly. Hence its infinitesimal curvature V is both closed and co-closed. At a cube centered at \((t,y,z)\) in these shifted coordinates, set \((T,Y,Z)=(t,y,z)+b/2,\ b\in\{-1,1\}^3\) for the corner. Its components in planes 03, 13, 23 are
\[
 \left(1+\lambda t+\mu\lambda^2(t^2/2+1/24-(Y^2+Z^2)/4),
      -\lambda y(1+\mu\lambda T)/2,\ -\lambda z(1+\mu\lambda T)/2\right).          \tag{2}
\]
In this section compute \(A_C^{\rm lin}\) from this V, identity transports and \(Y_C=0\). The latter follows from zero Bianchi defect and commuting linear shifts. We prove, uniformly on finite sets, as \(\lambda\downarrow0\),
\[
              A_C^{\rm lin}=\kappa(\mu-1/2)\lambda^3+o(\lambda^3).               \tag{3}
\]

Indeed with \(u^2\) the corner mean of \(|V|^2\), (2) gives
\[
 u=1+\lambda t+\lambda^2[\mu t^2/2-\mu/12+(1/8-\mu/4)(y^2+z^2)]+O(\lambda^3).
\]
The maximum is strictly at the positive 0 neighbor. Put \(h=\eta_C,\ h_0=1/u_C,\ \delta h=h-h_0\). Taylor expansion gives
\[
 \delta h=-\kappa\lambda+[\kappa(2-\mu)t+c_0]\lambda^2+o(\lambda^2)
\]
with a constant independent of the cube. The facet means \(J_{C\mid D}=u_C^2+O(\lambda^2)\) and the transverse differences \(O_{C,i}=O(\lambda^4)\), since all first-order component changes are in-plane.

For all these weights \(s_C=O(\lambda^4)\). To see this, the tensor G at first order in \(\lambda\) has diagonal entries on the three indicated components \(1,-1/2,-1/2\). The first-order part of \(q\otimes V\) has entry \(-1\) in the first position only, with \(q_i=\sigma_i(h-F_i\eta)\) and the inward sign \(\sigma_i=-b_i\). Adding \(3q\otimes V/(2h)\) leaves three equal entries, annihilated by \(P_0=1-(K^*K+W^*W)/3\).

For \(d=\eta_D-\eta_C\), the term in \(\ell_C\) is
\[
 -d[u_D^2-u_C^2+(O_{C,i}-O_{D,i})/2]/2
               -\tfrac38 d^2[J_{C\mid D}/h+J_{D\mid C}/\eta_D].
\]
At the reciprocal weight this equals \((\sqrt{u_D}-\sqrt{u_C})^2+O(\lambda^4)\) by substitution. For \(D=C+j e_0,\ j=\pm1\), the initial difference is \(-j\lambda+O(\lambda^2)\) and the change in d is \(j\kappa(2-\mu)\lambda^2+o(\lambda^2)\). The change of the bracket multiplying \(d^2\) is \(2\kappa\lambda+O(\lambda^2)\). Thus each of these two terms changes by
\[
   \big[-(2-\mu)+\tfrac32(2-\mu)-\tfrac34\big]\kappa\lambda^3+o(\lambda^3).
\]
All other directions contribute no cubic change. This proves (3). Choose \(\mu=1\) for positive \(\kappa\), and 0 for negative \(\kappa\). Fix a common sufficiently small positive \(\lambda\) throughout the finite region.

## 3. Exact SU(2) realization

Choose a large finite box. All links incident to the prescribed cubes and all specified links lie strictly inside, with room for all weights and stencils. Prescribe the potential of §2 on this larger region and trim to zero farther out, with the trim outside every plaquette meeting a variable link. Call the resulting one-cochain a. Add a second potential b with orthogonal unit color and constant infinitesimal curvature in plane 12 on that region, for example \(b_2(x)=x_1\) in the second color, likewise trimmed. Use exponential coordinates
\[
               U=\exp(\epsilon a+\epsilon^2 b+v).
\]
Here v varies only on the links with both endpoints in the interior box of variable vertices. Take all edges joining nearest neighbors there, zero extension elsewhere. Choose the box large enough that the stars being tested lie strictly within it.

For precision, let E be this finite vector space of link corrections, \(N=\ker(d:E\to C^2)\) using the full lattice difference. Every such closed cochain is a gradient by path integration around plaquettes, and its primitive can be made zero on the connected exterior. Its gradient vanishes on every fixed link, so the primitive is zero also on variable-box vertices having an exterior neighbor. Gauge transformations generated by these primitives preserve the fixed links exactly. At zero field their tangent vectors span N.

Restrict v to \(N^\perp\), and solve the projected stationarity equation there. At zero the Hessian of the Wilson action on E is the form \(\|dv\|^2\), positive definite on \(N^\perp\). The finite-dimensional implicit function theorem gives an analytic correction. The gradient vanishes also on the exact gauge tangents, which together with \(N^\perp\) still span E by continuity. Thus **all variable link equations hold exactly**. Both prescribed infinitesimal potentials solve the linear Maxwell equation on those links. At quadratic order the pure a term in the gradient vanishes since a has a single color and the force is a sum of sines, odd along that ray, with each force parallel to that color. Equivalently the coordinate gradient pulls back that parallel force unchanged. Hence \(v=O(\epsilon^3)\). The 03 and 12 holonomies based at a common vertex have a nonzero leading commutator of order \(\epsilon^3\).

Take \(\epsilon\downarrow0\) after fixing \(\lambda\). The total action is \(O(\epsilon^2)\), and \(u_C(U)=\epsilon(u_C^{\rm lin}+o(1))\). By homogeneity and continuity of the displayed expressions \(A_C(U)=\epsilon(A_C^{\rm lin}+o(1))\). The curvature term \(\eta_C Y_C\) has zero coefficient of \(\epsilon\) since the linear Bianchi defect and linear commutator term vanish. This proves (1) simultaneously at every C in H.

## 4. Verification

The companion maxwelljet.py uses rational formal power series through degree four in python-flint. It compares the local square computation with the oriented flux formula, checking six rules and five cube positions for each of three harmonic polynomials. In particular the (17) coefficient at \(\mu=1\) is \(+1/8\) and the geometric-mean coefficient is \(+1/4\). The reciprocal has zero cubic and, at the origin with \(\mu=1\), a negative quartic \(-9/64\). The analytic argument above treats all fixed finite sets without an enumeration.
