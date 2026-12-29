# The square-root test XXXVI. Paying the unshifted triangle after the change of test

Here is a rational certificate for the local curvature expression after XXXV. Changing the test reverses a mixed term of unknown sign, so the previous local upper bound cannot simply be copied. This version also gives a segment of valid intermediate tests.

## 1. Local inequality

Use \(u,\chi,M,Q,T,P,{\cal C}_0\) of XXXII, so M and Q are the sums of the signed mixed cross products and squared cross products over the 12 cyclic pairs with the site sign mean. The new expression is
\[
 {\cal C}_-=-4\mathbf E_\sigma\sum_{\rm triples,cyc}h_k\det(a,b,c')
                                     +\tfrac83 (Q+\tfrac12 M).
\]
This uses the full coefficient on \(4|H|^2\) inside the reference \(2/3\) wedge price. In particular \({\cal C}_-={\cal C}_0-8M\). At a site with its eight incident links stationary the following is valid
\[
 \boxed{\quad P+\tfrac{13}8 (Q+\tfrac12 M-u^4/3)
               \le u^4(\tfrac{97}{100}+\tfrac3{100}\chi^2).\quad}             \tag{1}
\]
Here \(P=\frac32\sum_{a<b}\|\Pi_W[X_a,X_b]\|^2\) on the seventeen modes of XXVII. At zero use the polynomial interpretation of \(\chi u^2\). This inequality has no cap assumption.

Use the same rational basis, row convention, and trace and trace-free decomposition as in XXXII §2. In the target of its verifier put \(C=13/8,\ Z=Q+M/2,\ b=3/100\), so before subtracting P the trace-sector target is
\[
            (1-b+C/3)u^4+b(\chi u^2)^2-C Z.
\]
The attached code supplies the two auxiliary rational Gram matrices for this target and recomputes the third. It verifies all three by exact pivots after the sign-character splitting. The ranks are \(143,130,151\) in the order B, C', A' of XXVII. Only the formula for Z and the target and Gram coefficients change. The check works in the original vertex averaging convention including both signs of M.

With nonnegative plaquette real parts, sine cap \(m=.3195\), and \(c=4/\sqrt6\), we obtain
\[
 {\cal C}_-\le2c u^3\left(\sqrt{1-u^2/6}+\frac{2u}{3\sqrt6}
                                        -.026(1-\chi^2)\right).               \tag{2}
\]
Indeed let \(r=u/\sqrt6,\ \tau=|T|/(4r^3)\) on the nonzero sites. By XXVII and XXXII, \(\tau^2\le P/u^4,\ 1-\tau\ge(37/324)(1-\chi^2)\), and the signed cosine term in these units is at most \(\sqrt{1-r^2}-.911(1-\tau)\). The new quartic is bounded by
\[
       \frac{2r}{3}+\frac{16r}{13}
                       \left(2(1-\tau)-\tfrac3{100}(1-\chi^2)\right).
\]
The remaining coefficient of \(1-\tau\) in the saving is nonnegative, and
\[
     (.911-32r/13)\frac{37}{324}+\frac{48r}{1300}
                                   >.026 \qquad(0\le r\le .3195)
\]
by both endpoints. This proves (2).

## 2. The full interpolated estimate

Let \(0\le t\le1\) be a single number throughout the lattice. Use the jet \(Z^*+tT^{\rm add}\) of XXXV in XXXIV (2), and replace mix by \((1-t){\rm mix}\). Then its left side is \(\sum\eta{\cal C}_t\) with
\({\cal C}_t=(1-t){\cal C}_0+t{\cal C}_-\), by linearity. If one uses XXVIII's completed-square version instead, one must recompute both quadratic expressions on that jet.

At \(0<R=\sum u^2,\ S_{\rm def}\le12\pi^2/11\) on the full lattice with all equations and the preceding cap and real-part assumptions, put \(\mu=u^2/R,\ f=\sqrt u\) for the **unregularized** field. For any weight \(0\le\eta\le1/u\) at nonzero sites, finite on zero sites,
\[
  2 E(f)-\sum\eta{\cal C}_t >
       2cR\left(.022+(.045-.019t)\mathbf E_\mu(1-\chi^2)\right).                \tag{3}
\]
Indeed both local brackets in (2) and XXXII (1) are positive. The linear bound in t follows by packing their common first two terms with exactly the radial calculation of XXXII §4. No new approximation of that calculation is needed.

For clarity define the two signed trace terms in XXXIV by
\[
 {\cal T}=\tfrac13(\int\eta|{\cal H}Z|^2-\|Z\|_d^2),\qquad
 {\cal U}=\int\eta\sum_\ell R_\ell|\Delta_\ell|^2/[3(3+R_\ell)] .
\]
Using its regularization and notation, a putative stationary solution necessarily has
\[
\begin{split}
 \lim_{\epsilon\downarrow0}\bigg[
 &\int\eta\big((1-t){\rm mix}+\tfrac23(|B|^2-4|H|^2)\big)
     +\int {\cal H}(Z^*+t T^{\rm add}+\tfrac23\eta Z)\cdot{\cal H}G\\
 &\hspace{28mm}+{\cal U}-{\cal T}-P_4-S\bigg]
      > 2cR\left(.022+(.045-.019t)\mathbf E_\mu(1-\chi^2)\right).
\end{split}                                                                    \tag{4}
\]
The limit of the combination exists by the identity, dominated convergence on the local triangle, and the edge argument in XXXIV. The strict margin follows by applying (3) to the limiting weight, assigned any finite value on zero sites. The coefficient of mix is zero at \(t=1\). The wedge defect, weight pairing and trace costs are not thereby removed. Establishing a conflicting upper bound on the combination in (4) is open. This is an integrated one-shell reduction, with no assumption of global sign of a local energy deficit.

Run gramlow.py with standard Python. For the other inputs to (3) use the certificates of XXVII, XXIX and XXXII.
