# The square-root test XVIII. Arbitrarily large local source in the smaller chirality even after subtracting the angles

This tests a possible use of the smaller global chiral mass in the shell argument. The gain in that mass is real. The local equation couples to the other chirality, even on very small exactly stationary patches. We give a family in which the **actual scalar Laplacian** has an unbounded normalized positive part. This includes powers 1 and 1/2 and the ordinary clover.

## 1. Quantifiers

Use the fields and metric of XVII. Put \(R_s=\sum_x E_\sigma |P_s V(x,\sigma)|^2\). Equivalently sum the squared 16-corner RMS of each four-cube. The density with star inserted has sum \(R_+-R_-\).

**Theorem.** Fix any nonempty finite set H of anchors, any additional finite set of links, \(p>0\), and \(K<\infty\). There are SU(2) link fields, identity outside a finite set, of arbitrarily small positive total Wilson action, with noncommuting plaquettes and with \(R_-< R_+\). They are exactly stationary at every link needed for the local equations on H and at all the additional links. Simultaneously at every anchor in H they satisfy
\[
                         Lh^p>K h^{p+1},\qquad h>0                              \tag{1}
\]
for the following choices of h in the **minus** chirality, including any fixed finite list of the choices.

* A single sign, vertex RMS, four-cube RMS, or any fixed translation-invariant, positively one-homogeneous scalar mean of finitely many lengths \(|P_- V(x+\ell,\sigma)|\), normalized on positive constants and continuously differentiable there.
* The Euclidean norm after **linear mixing in the sign index at one vertex** applied identically to all planes and colors, with an arbitrary fixed real matrix T satisfying \(T{\bf1}\ne0\). This includes the norm of the coherent clover \(P_- E_\sigma V\). We take the usual sum norm on the output rows and include normalizations in T.

One can also specify any fixed finite list of powers and bounds. Reflection gives the opposite choice of smaller chirality. The total mass comparison in this statement concerns the original 16-corner masses. The theorem excludes a finite-shell proof via (1) with the reverse weak inequality, even summed on a prescribed finite set with nonnegative weights. It does **not** disprove any full-lattice stationary inequality or any test retaining both chiralities on its right side.

## 2. A Maxwell tangent and exact stationarity

Use imaginary unit colors A,B,C with \(A\times B=C\). At real face centers y prescribe the affine two-form
\[
\begin{array}{ll}
 F_{01}=F_{23}=d y_0 A,& F_{02}=F_{31}=d y_0 B,\\
 F_{03}=d(y_2 A-y_1 B)-(1+e)C,&
 F_{12}=d(y_2 A-y_1 B)-(1-e)C .
\end{array}                                                                    \tag{2}
\]
Here \(d>0\) will be small, \(e=0\) initially and ultimately \(e=d^2\). The varying part is self-dual, and \(\sum_i\partial_{y_i}F_{ij}=0\) by cancellation of the two slopes for j=1 and 2 and separately for j=0 and 3. Thus F is also closed. Its exact face integrals are the midpoint values. They are discrete closed and co-closed, since opposite midpoint differences give exactly the derivatives. A polynomial lattice potential is obtained by integrating \(\int_0^1 r\,y_i F_{ij}(ry)\,dr\) (summed on i) along each j-link.

For every fixed finite box large enough to include the given links, anchors, shifts and their neighbors, take an analytic Wilson solution on it with this tangent and small parameter \(t>0\). For clarity, the realization only needs §3 of XIII. Gauge the polynomial potential to temporal gauge and axial gauge along 1 on the time-zero slice. At time zero use the normalized unit links with the specified first derivatives, initialize the imaginary electric plaquettes in directions 2,3 with their prescribed linear data, and do the same in direction 1 at spatial coordinate \(x_1=0\). Solve Gauss by summing along 1 where links are identity. The linear data already satisfy Gauss. At each new time the spatial link equations add the spatial force to the incoming electric variable. Left multiplication by the unit quaternion with that new imaginary part and positive real part updates the link. The inverse steps work backwards. Covariant divergence of the spatial force vanishes by gauge invariance, so Gauss propagates. These are finitely many analytic operations at zero and differentiation gives the original Maxwell data by uniqueness of the linear recursion. Use a collar before setting exterior links to identity. Total action is \(O(t^2)\) for each fixed box. Plaquettes 01 and 02 with both signs positive at a common base do not commute, since \(x_0+1/2\ne0\).

In these gauges
\[
 V_{ij}(x,\sigma)=tF_{ij}(x+\sigma_i e_i/2+\sigma_j e_j/2)+O(t^2).
\]
On giving the 01,02,03 entries only, with the other three fixed by anti-self-duality, this gives \(P_- V=tX^\sigma+O(t^2)\), where
\[
 X^\sigma=\big(d\sigma_0 A/4,\ d\sigma_0 B/4,\
                      d(-\sigma_2 A+\sigma_1 B)/4-e C\big).                    \tag{3}
\]
The key is that **X is constant in x at every sign**, and comes mostly from sampling the large chirality on displaced faces.

## 3. The compulsory quadratic source

Write \(P_- L_A V=t^2Y^\sigma(x)+O(t^3)\). The following coefficients are sufficient. Superscripts AB and C refer to the two indicated color components and the remaining one, respectively.
\[
\begin{split}
 Y^{AB}\big|_{e=0}
  &=d\big((2\sigma_0,-\sigma_3),(\sigma_3,2\sigma_0),(-\sigma_2,\sigma_1)\big),\\
 Y_{03}^C&=-d^2(5/2+6\sigma_0 x_0+\sigma_1 x_1+\sigma_2 x_2).
\end{split}                                                                    \tag{4}
\]
Changing e changes the first line by \(O_H(de)\) and leaves the second unchanged. In estimates with shifts we enlarge H by those shifts and their neighbors.

Here are the finite formulas to check (4), so no unknown second derivatives of the chosen solution enter. For each cyclic triple i,j,k let \(p_i=\sigma_j\sigma_k F_{jk}(x+\sigma_j e_j/2+\sigma_k e_k/2)\), \(a_i=p_i(x+\sigma_i e_i)\), cyclically. The near and transported opposite quaternions satisfy \(q_i\overline{q_k'}q_j=q_j'\overline{q_k}q_i'\) by link cancellation. Their first imaginary derivatives are p and a. Equating second-order imaginary coefficients yields
\[
 B^{[2]}_{ijk}=\sigma_i\sigma_j\sigma_k
 (a_k\times p_i+p_i\times p_j+p_j\times a_k
     +a_j\times p_k+a_i\times a_j+p_k\times a_i).
\]
Indeed the terms linear in the second-order coefficients on moving the far ones to the opposite side give the sign-adjusted difference of far and near, exactly the defect. By XVII (1),
\[
             Y=P_-\left(-2\sum_{k\notin\{i,j\}} E_k(\sigma_k B^{[2]}_{kij})\right)_{ij}.
\]
Substitution proves (4). The appended rational check evaluates all signs on \(0,e_i,e_i+e_j\ (i\le j)\), a determining set for polynomials of degree at most two. In the cross products AB needs one slope and one constant, C needs two slopes. Thus \(d=1,e=0\) suffices for the two displayed coefficients and the dependence asserted above follows by bilinearity.

## 4. From (4) to the actual scalar test

The squared norm on the three displayed entries of an anti-self-dual field has a factor two. For \(e=0\), every sign has
\[
              |X|^2=d^2/2,\qquad \langle X,Y\rangle=3d^2.
\]
For \(e=d^2\) the changes are \(2d^4\) and \(O_H(d^4)\), respectively. For each fixed d, all unit vectors at corresponding sites agree to \(O_d(t)\) after transport by (3), so the angular term in XVII (6) is \(O_d(t^3)\). More explicitly, writing \(h=t h_0+t^2 w(x)+O_d(t^3)\), one gets
\[
    h_0=|X|,\qquad Lw=\langle X,Y\rangle/|X|,\qquad
 \lim_{t\downarrow0}\frac{Lh^p}{h^{p+1}}
               =p\,\frac{\langle X,Y\rangle}{|X|^3}
               =\frac{6\sqrt2\,p}{d}+O_{H,p}(d).                              \tag{5}
\]
The same leading answer holds for all the scalar means. Taylor expansion at the common positive diagonal after dividing by t averages w with fixed derivatives summing to one, with remainder \(o_d(t)\) in the divided variable. Even if some derivatives have negative sign the common leading value survives.

For a sign matrix T let \(z_i=T\sigma_i,\ c=T{\bf1}\). Then
\[
\begin{split}
 |TX|^2&=(d^2/8)(2|z_0|^2+|z_1|^2+|z_2|^2)+2e^2|c|^2,\\
 \langle TX,TY\rangle&=(d^2/2)(4|z_0|^2+|z_1|^2+|z_2|^2)+O_{H,T}(d^4)
                                      \qquad(e=d^2).
\end{split}
\]
If any of the three displayed z's is nonzero, the first limit formula of (5) with TX,TY diverges positively as d tends to zero. Otherwise the work is **exactly** \(5ed^2 |c|^2\) by the second line of (4), so this case also diverges. For the clover the limit is \(5p/(2\sqrt2 d^2)\). In all cases choose d first and then t. This proves the strict local comparisons in (1).

## 5. Selecting the smaller global mass without altering any local data

Take a distant translated orientation-reversing reflected copy of the compact perturbation. An axis reflection permutes the sign array and reverses star. The two contributions to \(R_+-R_-\) therefore cancel. In another distant blank region put \(U=\exp(t c A)\) on three positive links with the following nonzero coefficients c, with the origin relative to that region:
\[
       (0,1):1,\qquad(-e_0,1):-1,\qquad(-e_0-e_2-e_3,2):-1 .
\]
Here each pair denotes (base, direction). Its contribution to \(R_+-R_-\) is
\[
                (2\sin^2 t-\sin t\,\sin(2t))/8>0 .
\]
Indeed the two complementary planes have independent sign pairs. For each vertex take all pairs of incident complementary faces with positively oriented integer curls a,b. Inserting the star sign and the signs of ab gives net counts 2 for \((|a|,|b|)\) sorted to (1,1), and \(-1\) for (1,2), zero otherwise, as enumerated below. The prefactor is \(2/16\). Separate the supports enough to make all signed plaquette neighborhoods disjoint. The full action remains \(O(t^2)\). This finishes the theorem.

The new example obstructs a scalar comparison with the smaller chirality alone. The actual global sum of the signed work, a comparison involving both chiralities, and coherent averaging with transports **between** vertices involve different estimates.
