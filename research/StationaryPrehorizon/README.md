# No local Killing prehorizon for the stationary field

Paper candidate for mathematical audit. No machine-checked global claim.

**Proposed theorem.** Let \(T\) be the stationary Killing field of a smooth, four-dimensional, asymptotically flat, stationary vacuum, \(I^+\)-regular spacetime. In its domain of outer communications there is no nonempty smooth null hypersurface, even an immersed local patch, on which \(T\) is null, nonzero and tangent. No relative closedness of the patch or of the union of such patches is assumed.

This concerns the stationary field normalized as a time translation at infinity. The statement allows null orbits, critical zeros of \(g(T,T)\) of finite order, actual horizon components of any degeneracy or rotation, and Killing horizons for other fields. It makes no global uniqueness claim.

## Relation to the uniqueness problem

Chruściel and Galloway, [arXiv:1004.0513](https://arxiv.org/abs/1004.0513), Theorem 1.1, exclude a closed union of Killing prehorizons. Their Proposition 2.4 supplies closure in static or sufficiently symmetric settings. The additional step proposed here constructs a closed union in the smooth four-dimensional stationary vacuum setting with just one symmetry. We use their causal Theorem 2.5 unchanged. For the ergosurface application, compare the off-axis stationary axisymmetric Ernst reduction in Chruściel, Greuel, Meinel and Szybka, [gr-qc/0603041](https://arxiv.org/abs/gr-qc/0603041). We do not use a Weyl chart, an axial field, a maximal section, nontrapping, or nondegeneracy of the level set. For the general uniqueness problem see Chruściel, Costa and Heusler, [arXiv:1205.6112](https://arxiv.org/abs/1205.6112), Conjecture 3.4.

## 1. A first order equation at arbitrary surface gravity

By Chruściel and Costa, [arXiv:0806.0016](https://arxiv.org/abs/0806.0016), Theorem 4.5 with one stationary symmetry, use the product of stationary time and a spacelike section \(\Sigma\). The action is translation and the lapse is positive. Put
\[
 X=g(T,T),\quad \alpha=T^\flat,\quad F=d\alpha/2,\quad
 T=Nn+\beta,\quad \lambda=\alpha|_\Sigma=\beta^\flat.
\]
Here \(n\) is the future unit normal. Near \(X=0\), \(|\beta|>0\). Use the stationary frame
\[
 e_0=T,\qquad e_1=\frac{n-\beta/|\beta|}{N+|\beta|},\qquad
 e_2,e_3\text{ orthonormal in } H=\ker\lambda\subset T\Sigma .
\]
Choose a local orientation with volume component \(+1\) in this frame. Write \(\psi_i=2(*F)_{i0}\). These are components of a locally exact one-form by the vacuum Killing identity and Cartan's formula. No global twist potential is needed. Both \(X,\psi\) are stationary.

The inverse of the first metric block is \(\left(\begin{smallmatrix}0&-1\\-1&-X\end{smallmatrix}\right)\). Direct contraction using \(F_{i0}=X_i/2\) gives
\[
 \psi_1=-2F_{23},\qquad
 \psi_2=X_3-2XF_{13},\qquad
 \psi_3=-X_2+2XF_{12}.
\]
Put \(L=e_2+i e_3\), \(b=2(F_{12}+iF_{13})\), \(W=X-i\psi\). Then
\[
 LW=bX,\qquad d\lambda(e_2,e_3)=-\psi_1,\qquad
 \iota_Ld\alpha=b\alpha+E,\qquad |E|\le C|d\psi|_\Sigma.                 \tag{1}
\]
Indeed the discrepancy in the third identity on \(T\) is \(LX-bX=iL\psi\), on \(e_1\) it is zero and on \(e_2,e_3\) it is bounded by \(|\psi_1|\). For any stationary function \(u\), \(e_1u=-\beta(u)/(N|\beta|)\). All norm estimates are local in smooth frames on a fixed precompact chart.

Fix any real constant \(\kappa\), including zero. Use smooth spatial coordinates and let
\[
 P_j=\partial_jW+2\kappa\lambda_j,\qquad V=(X,P).
\]
Differentiating the first identity in (1) gives
\[
 LP_j=(\partial_j b)X+b\,\Re P_j-(\partial_jL^i)P_i+2\kappa E_j .
\]
In fact \(L^i\lambda_i=0\) converts the two coefficient derivatives into \(2\kappa(\iota_Ld\lambda)_j\), whose first term cancels \(-2\kappa b\lambda_j\). Consequently
\[
                |LV|\le C|V|,\qquad |d\lambda(e_2,e_3)|\le C|V|.       \tag{2}
\]
These inequalities hold on the whole chart, without dividing by \(X\).

## 2. A disk from horizontal flatness

Suppose \(V\) and every iterated derivative of its components along smooth local fields in \(H\) vanish at \(o\). This condition is intrinsic by the product rule. Use coordinates \((a_1,a_2,z)\) centered at \(o\) with the two horizontal directions orthonormal at the center. Reparametrize the transverse fibers by horizontally lifting the straight segments from \(a=0\) to \(a\) with initial transverse coordinate \(z\). This is a smooth chart by the ordinary differential equation and inverse function theorems. Write
\[
 H_j=\partial_{a_j}+A_j\partial_z,\qquad a^j A_j=0,\qquad
 [H_i,H_j]=K_{ij}\partial_z .
\]
Radial contraction, including the nonlinear terms, gives
\[
 (a\cdot\partial_a+1)A_j=a^iK_{ij},\qquad |K|\le C |V| .             \tag{3}
\]
The last inequality uses \(\lambda([H_i,H_j])=-d\lambda(H_i,H_j)\) and the nonzero transverse coefficient of \(\lambda\).

Restrict to the single disk \(z=0\) and retain the original smooth components of \(V\). All radial lines on this disk are integral curves of constant linear combinations of the \(H_j\), so \(V\) is flat at its center by polarization. Equation (3) gives flatness of \(A\) on the disk by integrating along radii. Write \(L=\sum d_jH_j\) with \(d(0)=(1,i)\). The planar operator \(L_0=\sum d_j(a,0)\partial_{a_j}\) satisfies
\[
                       |L_0 V|\le C(|V|+|A|) .                         \tag{4}
\]
The only new cost is \(A\) times bounded ambient derivatives of \(V\). This is why the transverse derivative was included in the unknown before restriction.

We give a real-variable proof of the disk estimate. In polar variables \(r=|a|,\ t=\log r,\ \theta=\arg a\), divide \(rL_0\) by its complex radial coefficient \(d\cdot(\cos\theta,\sin\theta)\), whose modulus tends uniformly to one. The resulting operator is
\[
 \partial_t+(p+i q)\partial_\theta,\qquad
 p=O(r),\quad q=1+O(r).
\]
The errors retain their order under \(\partial_t,\partial_\theta\) by smoothness at the center. For \(r\le R\) take \(1/2\le q\le2\). Choose a large fixed \(B>0\), then decrease \(R\) so \(BR<1/2\). For \(\tau\ge1\) put
\[
 \varphi=-t+Br,\quad m=\tau(1-Br),\quad
 Y=e^{\tau\varphi}V,\quad Z=e^{\tau\varphi}A,\quad D=\partial_t+p\partial_\theta .
\]
Equations (3) and (4) imply
\[
 |DY+i qY_\theta+mY|\le Cr(|Y|+|Z|),\qquad
 |Z_t+(1+m)Z|\le Cr|Y| .                                               \tag{5}
\]
Use the real Euclidean pairing of complex vectors. In the square of the first left side divided by \(q\), discard the two nonnegative squares of \(DY\) and \(i qY_\theta+mY\). The remaining terms are
\[
          2\langle Y_t,iY_\theta\rangle+(m/q)D|Y|^2.
\]
Integrate over \(t\le T_0=\log R\) and the full circle with measure \(dt\,d\theta\). The first term integrates to \(\int\langle Y,iY_\theta\rangle(T_0,\theta)d\theta\), by skew symmetry and angular periodicity. The second gives the nonnegative upper end term \(\int(m/q)|Y|^2\) and the bulk coefficient
\[
 -\partial_t(m/q)-\partial_\theta(pm/q)
 =\tau Br/q-m\big(\partial_t(1/q)+\partial_\theta(p/q)\big)
 \ \ge\ \tau r
\]
by the choice of \(B\). All lower end terms vanish by flatness for each fixed \(\tau\). The first upper end term in absolute value is at most \(C_R e^{2\tau\varphi(T_0)}\), since the weight has no angular derivative. Hence
\[
 \tau\int r|Y|^2\le C\int r^2(|Y|^2+|Z|^2)+C_R e^{2\tau\varphi(T_0)} .
\]
The second inequality of (5) gives
\(\partial_t |Z|^2+(1+2m)|Z|^2\le C r^2|Y|^2\).
Thus \(\int |Z|^2\le C\int r^2|Y|^2\), with the upper end term of the good sign. Absorb for small fixed \(R\) and let \(\tau\to\infty\) on \(r<R/2\), where \(\varphi\) exceeds its upper end value by a fixed positive amount. We get \(V=0\) there, then \(A=0\) by (3). We have obtained a smooth disk tangent everywhere to \(H\), on which \(X=d\psi=dX+2\kappa\lambda=0\).

## 3. A closed invariant union

For each fixed \(\kappa\) take **all** points on the section with \(X=0\) at which \(V\) vanishes to every horizontal order. This is a closed subset of the section because \(\beta\ne0\) on that level. The definition uses only the twist differential and is independent of local orientations. Every such point has a disk as above. Every point on that disk again belongs to the closed set since the horizontal fields are tangent there and \(V\) vanishes there. The orbits of local horizontal flows therefore partition this set into disjoint smooth immersed surfaces. Indeed two spanning fields give a neighborhood on each disk by successive flows, and disks through a common point coincide locally by uniqueness. Equivalently use the smooth orbit theorem.

Saturation of each surface by \(T\) is a null hypersurface with sole null direction \(T\). Along it \(dX=-2\kappa\alpha\) holds also on spacetime by evaluation on \(T\), so \(\nabla_TT=\kappa T\). Each tangent null geodesic is a reparametrized stationary orbit. A finite affine endpoint corresponding to infinite stationary parameter cannot be a point in the domain by the product decomposition. Thus the saturated union is closed, invariant and spatially bounded by asymptotic timelikeness, and satisfies exactly Definition 2.3 of Chruściel and Galloway. The causal Theorem 2.5 there rules it out.

Finally, on any local Killing prehorizon the null tangent field \(T\) is normal. The vacuum zeroth law is local, by the Killing horizon identity \(T_{[a}\nabla_{b]}\kappa=\pm T_{[a}\operatorname{Ric}_{b]c}T^c\) and \(T\kappa=0\). Thus \(dX=-2\kappa\alpha\) for a constant \(\kappa\) on a small connected patch. The pullback of \(\alpha\) vanishes, hence \(d\alpha\) vanishes on tangent pairs and \(\alpha\wedge d\alpha=0\) there as a spacetime form. This says \(d\psi=0\). The intersection with the spacelike section, after translation if needed, is a horizontal disk on which \(V=0\). All horizontal iterates vanish, contrary to the preceding paragraph. This proves the proposed theorem.

## A finite order consequence

At an infinite-order zero of \(X\), the contraction of the Killing wave identity in the same frame gives
\[
 \Box X=-4X(F_{12}^2+F_{13}^2)+4(F_{12}X_2+F_{13}X_3)+\psi_1^2-X_1^2.
\]
Thus \(\psi_1^2\) is flat. Its real smooth square root up to sign, \(\psi_1\), is flat by considering the first nonzero homogeneous term. The two horizontal identities then give flatness of \(d\psi\). This would be a point of the excluded set for \(\kappa=0\). Hence \(X\) has finite order at every interior zero, with a uniform finite bound on compact sets. This consequence alone does not force its gradient to be nonzero.
