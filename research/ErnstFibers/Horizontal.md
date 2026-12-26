# No local Killing prehorizon for the stationary field

Paper candidate for mathematical audit. No machine-checked global claim.

**Proposed theorem.** Let \(T\) be the stationary Killing field of a smooth, four-dimensional, asymptotically flat, stationary vacuum, \(I^+\)-regular spacetime. In its domain of outer communications there is no nonempty smooth null hypersurface, even an immersed local patch, on which \(T\) is null, nonzero and tangent. No relative closedness of the patch or of the union of such patches is assumed.

This concerns the stationary field normalized as a time translation at infinity. The statement allows null orbits, critical zeros of \(g(T,T)\) of finite order, actual horizon components of any degeneracy or rotation, and Killing horizons for other fields. It makes no global uniqueness claim.

## Relation to the uniqueness problem

Chruściel and Galloway, [arXiv:1004.0513](https://arxiv.org/abs/1004.0513), Theorem 1.1, exclude a closed union of Killing prehorizons. Their Proposition 2.4 supplies closure in static or sufficiently symmetric settings. The additional step proposed here constructs a closed union in the smooth four-dimensional stationary vacuum setting with just one symmetry. We use the time-of-flight proof of their Theorem 2.5, specifying why local embedded disks suffice even at an accumulation of leaves. For the ergosurface application, compare the off-axis stationary axisymmetric Ernst reduction in Chruściel, Greuel, Meinel and Szybka, [gr-qc/0603041](https://arxiv.org/abs/gr-qc/0603041). We do not use a Weyl chart, an axial field, a maximal section, nontrapping, or nondegeneracy of the level set. For the general uniqueness problem see Chruściel, Costa and Heusler, [arXiv:1205.6112](https://arxiv.org/abs/1205.6112), Conjecture 3.4.

## 1. A first order equation at arbitrary surface gravity

By Chruściel and Costa, [arXiv:0806.0016](https://arxiv.org/abs/0806.0016), Theorem 4.5 with one stationary symmetry, use the product of stationary time and a spacelike section \(\Sigma\). The action is translation and the lapse is positive. The DOC is globally hyperbolic by hypothesis, T is complete and timelike near infinity, and vacuum gives null convergence. The temporal product can be chosen in the stationary end gauge as there. Put
\[
 X=g(T,T),\quad \alpha=T^\flat,\quad F=d\alpha/2,\quad
 T=Nn+\beta,\quad \lambda=\alpha|_\Sigma=\beta^\flat.
\]
Here \(n\) is the future unit normal. Near \(X=0\), \(|\beta|>0\). Use the stationary frame
\[
 e_0=T,\qquad e_1=\frac{n-\beta/|\beta|}{N+|\beta|},\qquad
 e_2,e_3\text{ orthonormal in } H=\ker\lambda\subset T\Sigma .
\]
Choose a local orientation with volume component \(+1\) in this frame. Write \(\psi_i=2(*F)_{i0}\). These are components of a locally exact one-form by the vacuum Killing identity and Cartan's formula. Equivalently \(d\psi=-2\iota_T(*F)\), using first-slot contraction. This convention is the negative of that in some Ernst-potential treatments. No global twist potential is needed. Both \(X,\psi\) are stationary.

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

Fix any real constant \(\kappa\), including zero. The complex one-form on the section is \(P=d_\Sigma X+2\kappa\lambda-i\,d_\Sigma\psi\). Reversing orientation conjugates it. In smooth spatial coordinates put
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

Restrict to the single disk \(z=0\) and retain the original smooth components of \(V\). All radial lines on this disk are integral curves of constant linear combinations of the \(H_j\), so \(V\) is flat at its center by polarization. Equation (3) gives flatness of \(A\) on the disk by the exact radial integral \(A_j(a,0)=\int_0^1 s a^i K_{ij}(sa,0)\,ds\). Write \(L=\sum d_jH_j\) with \(d(0)=(1,i)\). The planar operator \(L_0=\sum d_j(a,0)\partial_{a_j}\) satisfies
\[
                       |L_0 V|\le C(|V|+|A|) .                         \tag{4}
\]
The only new cost is \(A\) times bounded ambient derivatives of \(V\). Ambient smoothness is sufficient for this cost. Including the transverse component of \(P\) in the unknown is what controls the curvature by \(|V|\) in (3), since \(\psi_1\) is a transverse derivative.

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
Integrate first over \(T_1\le t\le T_0=\log R\) and the full circle with measure \(dt\,d\theta\). The first term integrates, apart from its lower endpoint, to \(\int\langle Y,iY_\theta\rangle(T_0,\theta)d\theta\), by skew symmetry and angular periodicity. The second gives the nonnegative upper end term \(\int(m/q)|Y|^2\) and the bulk coefficient
\[
 -\partial_t(m/q)-\partial_\theta(pm/q)
 =\tau Br/q-m\big(\partial_t(1/q)+\partial_\theta(p/q)\big)
 \ \ge\ \tau r
\]
by the choice of \(B\). Pass to \(T_1\to-\infty\) with fixed \(\tau\). All lower end terms vanish by flatness, including angular and radial derivatives. The bulk integrals are finite for the same reason. The first upper end term in absolute value is at most \(C_R e^{2\tau\varphi(T_0)}\), since the weight has no angular derivative. Hence
\[
 \tau\int r|Y|^2\le C\int r^2(|Y|^2+|Z|^2)+C_R e^{2\tau\varphi(T_0)} .
\]
The second inequality of (5) gives
\(\partial_t |Z|^2+(1+2m)|Z|^2\le C^2 r^2|Y|^2\).
Thus \(\int |Z|^2\le C^2\int r^2|Y|^2\), with the upper end term of the good sign. The constants in the residual and coefficient estimates are chosen on the initial disk, independently of \(\tau\). First choose \(B\) so \(B/2\) dominates \(1+\sup r^{-1}|\partial_t(1/q)+\partial_\theta(p/q)|\). Next shrink \(R\) so \(BR<1/2\) and \(C R(1+C^2R^2)<1/2\), increasing the common \(C\) first as necessary. Absorb at this fixed \(R\) and let \(\tau\to\infty\) on \(r<R/2\), where \(\varphi\) exceeds its upper end value by a fixed positive amount. We get \(V=0\) there, then \(A=0\) by (3). We have obtained a smooth disk tangent everywhere to \(H\), on which \(X=d\psi=dX+2\kappa\lambda=0\).

## 3. Closedness, including variable surface gravity

First consider any local Killing prehorizon. Shrink to an embedded patch transverse to the spacelike section after translation if needed. The null tangent field \(T\) is normal. Hence \(dX=-2\kappa\alpha\) there for a smooth function \(\kappa\), initially allowed to vary. The pullback of \(\alpha\) vanishes, so \(d\alpha\) vanishes on tangent pairs and \(\alpha\wedge d\alpha=0\) as a spacetime form there. Thus \(d\psi=0\). On the intersection disk \(P=0\) with this variable \(\kappa\). Differentiate along the tangent operator \(L\) using the equation before (2), with the sole added term \(2\lambda_j L\kappa\). The left side and all the original right-side terms vanish, and \(\lambda\ne0\). Thus \(L\kappa=0\). Since \(\kappa\) is real, it is constant on the connected section disk and hence on the saturated patch. This proves the local zeroth law here without any assumption away from that patch.

Every horizontal derivative of \(V\) thus vanishes on the disk with this fixed parameter. Conversely §2 produces a disk, hence a saturated local prehorizon, at any point satisfying that horizontal infinite-order condition. Its induced spatial metric is positive and \(T\) is null and orthogonal to its tangent plane, so the saturation is indeed a null hypersurface.

The union of **all** local stationary prehorizons is relatively closed in the DOC. At a limiting zero one has \(|\beta|=N>0\). Locally fix a smooth transverse field \(D_0\) with \(\lambda(D_0)\ne0\). For a sequence of points of patches converging to that zero, the corresponding constants
\[
                   \kappa_j=-D_0 X/(2\lambda(D_0))
\]
evaluated at those points converge to a finite \(\kappa_*\). All horizontal iterates at a point are continuous functions of the point and of the **frozen** parameter, so the limit satisfies the infinite-order condition with \(\kappa_*\). This also proves closedness separately at every fixed surface gravity.

There is a second way to do this last step without jets. Use the radial graph construction at nearby centers with a smooth choice of frame and transverse coordinate, rotating and normalizing the two independent coordinates at each center. All charts, coefficients and their indicated derivative bounds are uniform on a fixed smaller disk by smooth dependence on the center. The same \(B,R\) work on a compact set of centers and parameters. At the center of an actual patch the radial graph agrees with that patch on some possibly much smaller disk by ODE uniqueness. In the proof of §2 all lower end terms then vanish identically for sufficiently negative \(T_1\), at each center. The conclusion gives a disk of **common positive radius**. Pass to the limit of these smooth graphs. This version uses no Taylor classification and makes the quantitative continuation content of the closedness assertion explicit.

## 4. Time of flight

Here is the precise causal step. Denote the closed saturated union by \(\mathcal K\). Through each point it contains an embedded null disk times a time interval. Distinct disks through a common point agree as germs, since in radial gauge any horizontal graph \(z=h(a)\) through zero has \(d h(sa)/ds=0\). For the causal argument even this uniqueness is unnecessary.

Use Chruściel–Galloway, proof of Theorem 2.5, pp. 3–4. We check the use of leaves directly. The union misses the entire outer cylinder and its exterior for large radius since \(T\) is timelike there. If nonempty, a causal trip from the cylinder through the union back to the cylinder exists by two-way access and time translation. Require the meeting to have time zero. Bounded flight time then bounds both endpoint times. Compactness of the endpoint strips, global hyperbolicity and relative closedness give a minimizing trip meeting \(\mathcal K\) at a point \(p\) of time zero. Equivalently take convergent subsequences of both endpoints and of the intermediate points in their common compact causal diamond, and use closedness of the causal relation.

As in that proof the two parts are null geodesics, normal at the outer time spheres. Either timelike improvement would shorten the trip while keeping the marked point. Both future tangents at \(p\) have \(g(T,\dot\gamma)<0\) by conservation from the timelike outer region. For the one smooth local patch through \(p\) this is strict transversality in the **same** crossing sense for both half-rays, since a conormal is \(T^\flat\) there. Take points on the two arcs on opposite sides in a single small submersion box. All sufficiently close deformations still cross this patch. A corner could be made timelike with the original endpoints, then translated to return a crossing to time zero and shortened, a contradiction. Thus there is a smooth null geodesic locally minimizing flight time even among nearby curves without a marked point. This contradicts the final step of the cited proof, [6, Proposition 3.3] there, applied to the large inner-trapped time spheres. All required deformations use just this submersion box. Neither accumulation of other patches nor an open set covered by patches changes the argument.

If one wants the partition in Definition 2.3 as well, take orbits of the local horizontal flows on the spatial closed set. Times of membership along a local horizontal integral curve are relatively open by disk tangency and uniqueness for ODEs, and relatively closed by continuity. Thus the set is preserved along each such maximal interval. Each small flow along it carries disk germs to disk germs, preserving the rank-two plane there. Compositions do as well by subdivision on compact time intervals. The orbit theorem now gives immersed two-dimensional leaves since all transported directions lie in the plane and two of them span. One can use a countable cover of the open set \(\lambda\ne0\) and two local spanning fields on each chart. The flow charts from finite words of this countable family cover each orbit and give a second-countable leaf by taking countably many local flow boxes in each parameter domain. The saturated leaves have unique null direction \(T\) with \(\nabla_T T=\kappa T\), so maximally continued tangent null geodesics remain on them. Infinite stationary parameter cannot converge to a point in the product. This is an alternative application of the same causal theorem.

## A finite order consequence

On a full neighborhood of any zero of \(X\) in the DOC the contraction of the Killing wave identity \(\Box X=2F^{ab}F_{ab}\) in the same frame gives
\[
 \Box X=-4X(F_{12}^2+F_{13}^2)+4(F_{12}X_2+F_{13}X_3)+\psi_1^2-X_1^2.
\]
At an infinite-order zero, stationarity gives full spacetime flatness of \(X\) from flatness on the section. Thus \(\psi_1^2\) is flat. Its real smooth square root up to sign, \(\psi_1\), is flat by considering the first nonzero homogeneous term. The two horizontal identities then give flatness of \(d\psi\). This would be a point of the excluded set for \(\kappa=0\). Hence \(X\) has finite order at every interior zero, with a uniform finite bound on compact sets. This consequence alone does not force its gradient to be nonzero.

The conclusion is weaker than a spacelike ergosurface gradient. Compare Radu [arXiv:2609.23872](https://arxiv.org/abs/2609.23872), Lemma 2.2 with nontrapping, and Alexakis [arXiv:2612.32747](https://arxiv.org/abs/2612.32747), condition (E). This argument permits isolated characteristic points and singular stationary limits.
