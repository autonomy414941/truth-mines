# The square-root test XXXII. Absorbing the local signed triangle and the full leading wedge square at .3195

Here is a partial closure of the one-shell inequality on the **actual stationary site stars**. At sine peak .3195 the local signed triangle including the mixed quartic, **plus** the reference wedge square with its full coefficient, is below the radial budget. The relative margin in units \(8R/\sqrt6\) is .022 with no charge or imbalance hypothesis. The local reduction keeps a signed quadratic expression in the transverse differences, the difference between the actual and reference wedge squares, and the exact derivative price. No estimate of those three residual terms by the margin is assumed.

## 1. The part which can be paid

Use the site sign average, triangles and reflected derivatives of XXVIII. In each cyclically ordered triple use \(a=V_{jk}, b=V_{ki}, c'=V_{ij}\), and \(h_k\) the real part paired with \(c'\). Put
\[
\begin{gathered}
 L_i=\sigma_i b\times c',\quad H_{ijk}=L_i+L_j+L_k,\qquad
 Q=\sum_{\rm triples,cyc}\mathbf E_\sigma |L_i|^2,\quad
 M=\sum_{\rm triples,cyc}\mathbf E_\sigma L_i\cdot L_j,\\
 {\cal C}_0=\mathbf E_\sigma\bigg[
    \sum_{\rm triples,cyc}\left(-4h_k\det(a,b,c')+4L_i\cdot L_j\right)
                                  +\tfrac83 |H|^2\bigg].
\end{gathered}
\]
Thus the reference for the actual wedge defect \(B=WG\) is \(2H\), using the **near faces** only. No comparison between B and this reference is part of the definition. Write \(u^2=\mathbf E_\sigma |V|^2,\ \chi u^2=\mathbf E_\sigma\langle V,*V\rangle\) and \(c=4/\sqrt6\).

Let the real parts be nonnegative and the sine peak be at most \(m=.3195\). At a vertex with all incident links stationary,
\[
 \boxed{\quad
 {\cal C}_0\le 2c u^3
   \left(\sqrt{1-u^2/6}+\frac{2u}{3\sqrt6}-.045(1-\chi^2)\right).\quad}           \tag{1}
\]
On the full lattice at action at most \(12\pi^2/11\), assume all equations and put \(0<R=\sum_x u_x^2,\ \mu_x=u_x^2/R,\ f=\sqrt u\). For any weight \(0\le\eta_x\le1/u_x\) at positive u, with finite values at zeros, we obtain
\[
 \boxed{\quad 2 E(f)-\sum_x\eta_x {\cal C}_0(x)
       > 2 c R\left(.022+.045\mathbf E_\mu(1-\chi^2)\right).\quad}              \tag{2}
\]
The real-part condition in (1) and (2) is not implied by the sine cap alone.

## 2. A second exact certificate on the seventeen modes

Use W and the three skew matrices of XXVII. The additional signed term can be built into the same type of rational Gram certificate. Write \(P=\tfrac32\sum_{a<b}\|\Pi_W[X_a,X_b]\|^2\) with a,b now color indices, \(Z=Q+\tfrac72 M,\ C=281/200\). Then
\[
                 P+C(Z-u^4/3)
                 \le u^4\left(\tfrac9{10}+\tfrac1{10}\chi^2\right) .            \tag{3}
\]
This bound is sharp on the pure chiral triples of XXVII. The sign and coefficient on M are essential for this certificate.

For exact verification use the rational site basis and the trace and trace-free decompositions of XXVII §2. There the variable called Q is the Gram of the 17 coefficient rows. Here call this variable Y. For two linear forms a,b on the basis coordinates the color dot product is \(a^tY b\), whose coefficient for \(2Y_{ij}, i<j\) is \((a_i b_j+a_j b_i)/2\), and on the diagonal it is \(a_i b_i\). In the formula for the trace-sector matrix of XXVII (3) use \((9/10+C/3)u^4+(\chi u^2)^2/10-CZ\) as the target before subtracting P. The extra terms in the code are the symmetrized products just described, using
\[
 |a\times b|^2=|a|^2|b|^2-(a\cdot b)^2,\qquad
 (b\times c')\cdot(c'\times a)=(b\cdot c')(c'\cdot a)-(a\cdot b)|c'|^2.
\]
The code uses the anchor i, other axes j,l, so that \(a=V_{li}, b=V_{ij}, c'=V_{jl}\) and the mixed sign is \(\sigma_j\sigma_l\). The three exact Gram ranks in the order B, C', A' of XXVII are 143, 130, 151. The checker recomputes all coefficients from the specified target and tests Schur pivots by fractions. It needs no numerical solver.

## 3. Charging the signed quartic to the triangle deficit

Assume \(u>0\), put \(r=u/\sqrt6,\ h_*=\sqrt{1-m^2}\), and let \(\tau\) denote the absolute signed T of XXVII divided by \(4 r^3\). Thus
\[
 0\le \tau\le1,\qquad
   \tau^2\le P/u^4,\qquad
   1-\tau\ge\tfrac{37}{324}(1-\chi^2)
\]
by XXVII. Let \(p\) be the corner mean of the sum of the four products of the three lengths, divided by \(4r^3\). We have \(\tau\le p\le1\) by XXXI §2.

In the signed cosine term, take \(h_*\) times the signed determinant and bound only the remaining part by absolute values. The mean of the three cosines is at most \(\sqrt{1-y^{2/3}}\) when the product of lengths is y. By concavity of \(y(\sqrt{1-y^{2/3}}-h_*)\) and Jensen, in units \(2c u^3\) the cosine term is at most
\[
       h_*\tau+p(\sqrt{1-r^2 p^{2/3}}-h_*)
       \le \sqrt{1-r^2}-.911(1-\tau).                                        \tag{4}
\]
Indeed the derivative of the second term as a function of p is at least \(-m^2/(3h_*)\), and \(h_*-m^2/(3h_*)>.911\). The derivative need not be positive. This is why the lower bound \(p\ge\tau\) matters.

Since \(\mathbf E |H|^2=Q+2M\), the **whole** quartic in \({\cal C}_0\) is \(8Z/3\). In the same units its upper bound by (3) is
\[
 2 r Z/u^4\le \tfrac{2r}{3}
       +\frac{2r}{C}\left(2(1-\tau)-\tfrac1{10}(1-\chi^2)\right).
\]
Now \(.911>4m/C\). In the resulting saving, the coefficient of \(1-\chi^2\) is at least
\[
        (.911-4r/C)\tfrac{37}{324}+\tfrac{2r}{10C}>.045
\]
by the endpoints \(0,m\). This gives (1), also valid at zero.

## 4. The radial estimate with an extra price on the peak moment

It would be too wasteful here to use only \(E(f)/(cR)>1.150\) and substitute the peak in (1). Put \(z=\mathbf E_\mu u/(\sqrt6 m)\). By concavity and the positive upper bound in (1),
\[
       \frac{\sum\eta {\cal C}_0}{2cR}
       \le \sqrt{1-m^2 z^2}+\tfrac{2m}{3}z-.045\mathbf E_\mu(1-\chi^2).
\]
In XXIX raise **only** k to \(k'=47/150\), keeping the reserve and continuous coefficient at \(m=.3195\). The change on the right of its (2) is exactly \(s z,\ s=k'-2m/3>0\). For auxiliary data use a three-to-two mixture of the .45 and .50 rows rounded as in the checker. Repeating the Bernstein bound gives
\[
 \frac{c R}{E(f)}\le D-s z,\qquad
                D=154466467709/163840000000 .
\]
Consequently
\[
 \frac{E(f)}{cR}-\sqrt{1-m^2 z^2}-\tfrac{2m}3 z >.02206865 .
\]
Use the tangent for the reciprocal at \(z=.756\) and
\(\sqrt{1-m^2 z^2}\le(h+(1-m^2 z^2)/h)/2\) with \(h=.97039\). The resulting quadratic is positive above the stated lower bound even on the real line. This proves (2).

## 5. The remaining one-shell condition

For \(\ell_s^2=(1+s\chi)/2\) take \({\cal A},t,\nu,\alpha\) as in XXX, so \(t=\mathbf E_\mu(1-\chi^2)/4\). The two positive terms in that scalar argument give
\[
 \frac{{\cal A}-\sum\eta{\cal C}_0}{2cR}
        >.022+.18\max\{t,\ .688\nu-.021\} .                                    \tag{5}
\]
Indeed (2) gives the first alternative, retaining the entire angular excess if desired. When \(t<.688\nu-.021\), use XXX's
\(1.15027+1.56(.688\nu-t)\) and the upper \(\sqrt{1-m^2}+2m/3-.18t\) from the monotonicity of the cosine-plus-linear bound in z. The claim at equality of the alternatives uses
\(1.15027+1.56\cdot.021>.022+.94759+2m/3\), and the slope gives the rest.

Here is the exact outstanding estimate in the notation of XXVIII (3). For example take \(\eta=(u+\epsilon)^{-1}\), \(\epsilon>0\). Define
\[
 {\cal E}_{\eta}=
 \int\eta\left[\tfrac23(|B|^2-4|H|^2)
             -2\sum_{\rm triples,cyc}g_i\cdot(\operatorname{Ad}P_{\sigma_i i,\sigma_j j}-1)g_j\right]
             -{\cal S}_\eta^*+({\cal A}-{\cal L}_\eta^*) .                       \tag{6}
\]
The integral includes the sign average. Then (3) of XXVIII gives \({\cal E}_\eta={\cal A}-\sum\eta{\cal C}_0\) on shell, hence (5) is a necessary **lower** bound on (6). In a global exclusion proof, a joint **upper** bound by the right side of (5) times \(2cR\) for even one admissible weight would suffice. In particular one must control the difference of wedge squares with its sign, and changing Z in the completed square changes the price too. This does not deduce a bound on (6) from a formal replacement \(B=2H\), nor claim that the lattice gap or the continuum step is closed.

## 6. Reproduction

Run gramfc.py with standard Python. Run loadedrad.py beside radialgreen.py of XXIX. The comparison using \(\chi\) also invokes gramverify.py of XXVII, and the second alternative in (5) uses radsplit.py from XXX.
