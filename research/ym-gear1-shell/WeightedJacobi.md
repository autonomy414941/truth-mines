# The square-root test XLV. Exact weighted Jacobi identity with no wedge defect, and positive fourth powers at all ratios

We replace the adjoint transverse derivatives in XLIII by the fundamental double commutators of XLIV. The Jacobi equation is exact at every corner. The change of representation has a calculable effect on the weighted identity. On the curvature side it averages the two weights of a shared facet. In the kinetic term both the moving midpoint and the two endpoint norms now refer to the same pair. In particular a scalar fourth-power term survives with a positive sign even above ratio two. A trace comparison for these moving midpoints remains necessary.

## 1. Corner data

Use a four-cube C, a vertex x of C and the four inward signs \(\sigma\). Use the site sum and sign mean as in XLIII. The flip \(F_i\) changes only the i sign, moving from C to the neighbor through the incident facet normal to i. Write
\[
 \eta_C=\Phi_C^{-2},\quad r_i=(F_i\Phi)/\Phi,\qquad
 z_i=1-r_i^{-2},\quad \eta_i=F_i\eta=\eta(1-z_i).
\]
Any bounded strictly positive \(\Phi\) bounded away from zero is allowed, on the full lattice at finite action or on a torus. On the increasing triple of axes take its three cyclic permutations i,j,k and use
\[
 \begin{aligned}
 V_{jk}&=\sigma_j\sigma_k\operatorname{Im}P_{jk},\quad f_i=-\sigma_i V_{jk},\quad
 y_i=1-\operatorname{Re}P_{jk},\\
 A_i&=U_{jki}-U_{kji},\qquad R_i=U_{ijk}-U_{ikj},\qquad B_i=R_i-A_i .
 \end{aligned}
\]
All products start at the indicated corner, along inward directions. The lengths \(|A_i|,|R_i|\) are the chords of the near and far jk faces. The quantities indexed by i in these formulas belong to the given triple. Write \(x^i\) for the corner obtained by moving across edge i inside the cube.

For distinct i,j let \(D_{ij}(x)\) be the difference of transports from \(x^i\) to \(x^j\), first via x and second via \(x^{ij}\). Define a triangle scalar for each triple
\[
             \tau(x)=\operatorname{Re}(D_{ij}D_{jk}D_{ki}),\qquad
             Q_i=2[y_i(y_j+y_k)-\tau(x)] .
\]
This scalar is invariant under orders of the three axes. Its absolute value is at most \(\ell_i\ell_j\ell_k\) with \(\ell_i^2=2y_i\). It is the triangle product for the staggered matrix of XLIV, since the three factors from the choices of edge signs via x multiply to one.

Form eight disjoint groups of three slots, with the entries \((i,X,Y)\) as follows.

* In the group for the directed j-edge use \((i,\sigma_i V_{ij},\sigma_i F_i V_{ij})\), for \(i\ne j\). These are imaginary quaternions.
* In each triple use \((i,R_i,A_i)\) for its three cyclic choices. These are full quaternions.

Let \(G=X-Y\) in each slot, \({\cal H}\) the group sum, \(D_j=({\cal H}G)_j\) the force in the first kind of group. In the other kind \(G=B_i\) so \({\cal H}G=0\) by Jacobi. Put \(P_0=I-{\cal H}^*{\cal H}/3\). Norms of slot or group arrays sum over all their entries. Write \(Z=z_i X\) in plane and \(Z=z_i Y\) in the transverse slots.

## 2. Weighted equation

Using the sum on triples and i on the left, and all slots on the right, we have
\[
 \begin{split}
 {\cal C}&=\int\eta\sum_{{\rm triples},i}(2-z_i)Q_i,\\
 \boxed{\quad {\cal C}+\int\eta\big[|D|^2+{\cal H}Z\cdot{\cal H}G\big]
        =\int\eta(|G|^2+Z\cdot G)
        =\int\eta\sum_{\rm slots}(X-r_i^{-2}Y)\cdot G .\quad}                  \tag{1}
 \end{split}
\]
Thus only \(D=0\) is needed to remove the force terms. In particular there is no error for nonzero adjoint wedge on a Wilson field.

The key polarizations, in the cyclic convention with either order for the pair i,j, are
\[
 \begin{aligned}
        A_i\cdot A_j&=\tau(x^k)-y_i y_j+f_i(x)\cdot f_j(x),\\
        A_i\cdot R_j&= y_i(x)y_j(x^j)-f_i(x^j)\cdot f_j(x^j).                    \tag{2}
 \end{aligned}
\]
For the first, use the three-cube staggered matrix from XLIV in the parity containing x. The product of the W entries on \(x,x^{jk},x^{ki}\) has real part \(\tau(x^k)\). Expand the middle factor W as the sum of two paths. Via the opposite vertex the contribution is \(A_i\cdot A_j\), since the signed pairs of three-edge paths have the same overall sign for cyclic permutations. Via \(x^k\) it is the dot product of the two subtracted staples on the shared k-edge. Their real parts are \(y_i,y_j\), their imaginary dot product is \(-f_i\cdot f_j\) by the common orientation on that edge. For the second formula the two differences \(A_i,R_j\) have a common path with the same sign. In the gauge in which that path has trivial links, their dot product is the corresponding dot product of subtracted staples on the middle k-edge starting at \(x^j\). For example \(A_2=U_{012}-U_{102}\) and \(R_1=U_{120}-U_{102}\).

Define \(\Gamma\)-means as in XLIV. For any scalar h depending only on the sign of i inside a given three-cube, (2) gives
\[
 \left\langle h\left(2 f_i\cdot\sum_{j\ne i}f_j - A_i\cdot B_i\right)\right\rangle
                       =\langle h Q_i\rangle .                                 \tag{3}
\]
Indeed \(B_i=\sum_{j\ne i}(A_j-R_j)\) and the reflected terms use only flips in j or k. In particular on summing in i with \(h=1\),
\[
             \left\langle\sum_i Q_i\right\rangle
                     =12c_\Gamma+{\cal O}_\Gamma/2,
\]
since \(\langle 2 A_i\cdot B_i\rangle=-\|B_i\|^2\) by equality of the near and far mean squared chords. Here \(3c_\Gamma=\sum_{i<j}\langle f_i,f_j\rangle\).

For completeness, relabel the old transverse jets of XXXVIII as \(g_i=f_i+S_i f_i\) where \(S_i\) is the transported reflection. The weighted Hodge equation IV, before completing any squares, gives
\[
 \int\eta (24c_\Gamma)_C
   =\int\eta\left[
        |G_{\rm in}|^2+Z_{\rm in}\cdot G_{\rm in}
            -|D|^2-{\cal H}Z\cdot{\cal H}G
                   +\sum_{{\rm triples},i} z_i f_i\cdot\sum_{j\ne i}g_j\right]. \tag{4}
\]
The left notation denotes a four-cube sum with the half sum on its eight facets. To see (4), the old charge \(2\langle\sum f_i,\sum g_i\rangle\) is \(24c_\Gamma+\sum\|g_i\|^2\), cancelling the old transverse squares. In the first derivative term the old transverse weight jet divided by \(\eta\) is \(-z_i f_i\). Its diagonal pairing cancels from the difference with the wedge pairing. For \(i\ne j\) in the same triple, \(S_j\) fixes both \(z_i\) and \(f_i\), so \(g_j\) in the remaining integral can be replaced by \(2f_j\).

Use (3) with \(h=z_i\) and then its constant version in (4). This gives the first equality of (1). For the last, only the in-plane slots change, by an integral of \(\eta z_i |G|^2\), zero by \(F_i\). This proves (1) for arbitrary links. Without any change of representation the last equality with both kinds of slots would have an extra wedge term.

## 3. A signed completion and a magnitude bound at the actual ratios

On each triple let \(\sum_{i<j}\) mean its three unordered pairs. Then exactly
\[
 \int\eta\left(|{\cal H}Z|^2-|Z|^2\right)
       =2\int\eta\sum_{{\rm triples},i<j} z_i z_j (\tau-y_i y_j).              \tag{5}
\]
Indeed the off-diagonal dot product from the k-edge is \(-z_i z_j f_i\cdot f_j\), and the other is \(z_i z_j A_i\cdot A_j\). Use (2) and reflect k, preserving both ratios. Now put
\[
 {\cal C}'=\int\eta\sum_{{\rm triples},i<j}
          \big[(4-z_i-z_j)(2y_i y_j-\tau)+\tfrac32 z_i z_j(y_i y_j-\tau)\big].
\]
The factor \(4-z_i-z_j\) includes **both** orderings of the i,j contribution, with each triple's \(\tau\) split equally between the two partners of each i. Expanding the square in (1) gives
\[
 \boxed{\quad {\cal C}'+\tfrac23\int\eta |D|^2
       =\int\eta\left[
          -2 Z\cdot G-\tfrac32 |Z|^2+|P_0(G+3 Z/2)|^2\right].\quad}              \tag{6}
\]
For the weight from XLI §5, \(1-2.592^2\le z_i\le1-2.592^{-2}\). On this rectangle both \(4-z_i-z_j+\tfrac32 z_i z_j\) and \(2(4-z_i-z_j)+\tfrac32 z_i z_j\) are positive, by their endpoint values. Thus an upper bound for \({\cal C}'\) follows by replacing \(-\tau\) by \(\ell_i\ell_j\ell_k\) throughout. Neither \({\cal C}\) nor \({\cal C}'\) equals the unshifted isotropic price for nonconstant weights.

## 4. Moving midpoint with a positive fourth power

There is a useful alternative to (6) using the last expression in (1). Write \(M=(X+Y)/2\) per slot and use
\[
 d(r)=(r+r^{-3})/2,\quad t(r)=(r^2-1)(2r^2-r+2)/r^3,\quad
 w(r)=(r-1)^2(r^2+r+1)/r^3,\qquad N=t(r)M/(2d(r)).
\]
The scalar actually shifted is
\[
 \begin{aligned}
 {\cal P}_*&=2\int\eta\sum_{\rm slots}(1-r_i)(|X|^2-r_i^{-3}|Y|^2)\\
 &=2\sum_C\eta_C u_C^2({\cal L}\Phi)_C/\Phi_C
   +2\int\eta\sum_{{\rm triples},i}(1-r_i)\big[y_i^2+|R_i|^4/4\big].
 \end{aligned}                                                                \tag{7}
\]
For the sine squares this is the scalar shift of XLIII. In the transverse slots the near and far squared chords exceed the corresponding sine squares by \(y_i^2, |R_i|^4/4\). The near-face scalar is invariant under \(F_i\) as the same plaquette occurs across the shared facet. Changing signs there gives the indicated plus sign.

At every positive ratio the shifted slot expression of (1) becomes
\[
 \begin{aligned}
 &(X-r^{-2}Y)\cdot G-2(1-r)(|X|^2-r^{-3}|Y|^2)\\
 &\quad=d|G|^2+t M\cdot G+2w|M|^2
       =d|G+N|^2-\tfrac13d|N|^2+J(r)|M|^2,\\
 &J(r)=2w-\tfrac{t^2}{6d}
   =\frac{(r-1)^4(2r^4+6r^3+11r^2+6r+2)}{3r^3(r^4+1)} .
 \end{aligned}                                                                \tag{8}
\]
All these are scalar identities after expansion. At stationarity \({\cal H}G=0\). For each group g of three slots l, put \(S_g=\sum_{l\in g} 1/d_l,\ L_g=\sum_{l\in g}N_l\). Thus (1) becomes
\[
 \begin{split}
 {\cal C}-{\cal P}_*=\int\eta\bigg[
    &\sum_l J(r_l)|M_l|^2+\sum_g\sum_{l\in g} d_l
             |G_l+N_l-L_g/(S_g d_l)|^2\\
    &+\sum_g |L_g|^2/S_g-\tfrac13\sum_l d_l|N_l|^2\bigg].                     \tag{9}
 \end{split}
\]
Off shell add the two force terms of (1) on the left and use \(L_g=\sum_{l\in g}(N_l+G_l)\). Equation (9) follows by subtracting the vector of least d-weighted norm with sum \(L_g\). Importantly \(d(r)>0\) at **every** positive ratio, without a bound on the sum over opposite axes. The expression on the last line need not be discarded or assumed positive. The in-plane and transverse midpoints use different face frames, and the coefficients d may differ even inside one group. All identities extend to the full lattice under the stated bounds by summability of squared chord lengths.

## 5. Remaining global comparison

For XLI use \(a\in(.998,1)\) and write \({\cal T}=\sum\eta_C T_C\). Then (7) is \({\cal T}/a+{\cal P}_{\rm corr}\), with the last integral on its right defining \({\cal P}_{\rm corr}\). Let \({\cal B}\) denote the entire right of (9). A stationary field requires
\[
            ({\cal C}-{\cal T})-{\cal P}_{\rm corr}-{\cal B}
                       =(a^{-1}-1){\cal T} .
\]
An upper bound on the left strictly below the right for positive \({\cal T}\) remains open. XLIV bounds the **unshifted** version of \({\cal C}\) with a deduction for opposite chord variations. The shifted weights here, that deduction and the last line of (9) need a joint estimate. Equation (9) has no unpriced adjoint wedge interaction. It is not a consequence of the bare scalar comparison with all the squares deleted.

Run jacobiedge.py with sharpforce.py, standard Python. It checks the two polarizations separately at each corner on rational cubes. The full identity with force, (3) summed against varied weights, (5)–(9) are checked by exact rational arithmetic on an off-shell periodic field of sizes \(3,2,2,2\). Its first direction distinguishes the two neighbors. Negative real parts are allowed in the algebra.
