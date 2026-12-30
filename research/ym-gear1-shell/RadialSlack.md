# The square-root test LII. A strict full-lattice separation of the one-shell radial condition from every face test

Even with **positive** chords, arbitrarily small cap, neighboring ratios uniformly tending to one and an inverse-fourth-power tail, all the scalar face tests of XLVI can hold strictly below \(12\pi^2/11\). We include the sharper in-plane sine expression and the independent diagonal choices, and also the scalar half-mesh equation of LI with the smallest allowed edge costs. The radial condition on the **same** edges rejects the example at one point. These are scalar data, not links, and in particular are not stationary Wilson fields.

## 1. A one-point test with no free parameters

Use the notation of LI, \(z\pm i=z\pm e_i/2\), \(L_{2,i}\) the positive unit-step Laplacian. Let \(l_i(z)\) be the lower bound on \(g_i(z)\) in LI §2, from the sum of squared differences of sine lengths in plane and of chords transversely. Set
\[
 \begin{split}
 D_0&=\sum_i(l_i(z)+l_i(z-i)),\qquad D_1=\sum_i(l_i(z-2i)+l_i(z+i)),\\
 c_i&=|\delta_i H_i-l_i(z)+l_i(z-i)|,\qquad R=4K H,\\
 b&=C^+-\tfrac12\Big(\sum_i L_{2,i}H_i+D_0+D_1\Big).
 \end{split}                                                              \tag{1}
\]
All of these numbers are prescribed. Let \(t_*\) be the smallest \(t\ge0\) such that
\[
       \sum_i\min(c_i,\rho)^2\le R(D_0+t),\qquad
       \sum_i(c_i-\rho)_+=t,\qquad 0\le\rho\le\max_i c_i.                    \tag{2}
\]
One need only search through \(t\le\sum_i c_i\). A necessary condition is
\[
                                   b\ge t_*/2 .                             \tag{3}
\]
It is exact for the test that imposes (5) of LI with upper price at z, its inequality (6) at z, and just the lower bounds on all the involved edges. On the full lattice it is in general a relaxation.

Indeed, distributing an excess \(t_i\) between the two incident half edges can reduce the absolute value of \(2J_i\) to \((c_i-t_i)_+\), and no further. At fixed total t the minimum squared norm is obtained by reducing all entries above a common level to this level. This follows by transferring between two unequal residuals if some reduction has been used on the smaller one. It gives (2) including \(R=0\). Conversely take the minimizing distribution and leave all the outer costs at their lower bounds. The upper price then requires exactly (3). A weaker necessary condition, convenient below, is
\[
                       (|c|-2b)_+^2\le R(D_0+2b),\qquad b\ge0,                \tag{4}
\]
where \(|c|\) is Euclidean length. This uses the triangle inequality on the change of the four-vector.

For each inward face p write \(m_p=\ell_p\sqrt{1-\ell_p^2/4}\) and
\[
                 E_p=m_p L_\parallel m_p+\ell_p L_\perp\ell_p .
\]
The quantity subtracted from \(C^+\) in (1) is exactly the sum of \(E_p\) over the six faces at z. In fact in each direction the two half steps out to either unit neighbor change disjoint sets of lengths. For each face just one of the two changes its length. The two squared differences on that side of z therefore give precisely the endpoint squared difference for each component of \(H_i\). Use \(2a(a-b)=a^2-b^2+(a-b)^2\). This identity holds for arbitrary lengths.

## 2. A positive profile with small action

For \(s=|y|^2\) put
\[
 P(t)=(100-397t+650t^2-680t^3+498t^4-195t^5)/100,\quad
 u(s)=P(s/(4+s)),\qquad v(s)=1/[50(1+s)^2].
\]
Take \(f(y)=\max(u(s),v(s))\) for \(s\le6\) and \(f(y)=v(s)\) thereafter. For a geometric plaquette with center p in the unit lattice set
\[
                         \ell_p=h^2 f(hp),\qquad h\downarrow0 .                \tag{5}
\]
This is a strictly positive length assignment. The sup is at most \(h^2\). Ratios at any fixed bounded distance are \(1+O(h)\) uniformly, by bounded log derivative of the two active pieces. The tail is exactly \(h^2/[50(1+h^2|p|^2)^2]\).

Here are rational checks used in the construction. With primes denoting s derivatives, on \(0\le s\le6\)
\[
 A=4s u''+8u'+8u^2>3/1000,\quad u'<-1/60,\quad
                     u(2)>1/5,\quad u(6)<0 .                               \tag{6}
\]
At \(s=1\), writing \(G=4s(u')^2\),
\[
             1/20<6u A<3/50,\qquad 3G/2>3/50 .                             \tag{7}
\]
Also \(4s v''+8v'=8(s-2)/[50(1+s)^4]\), positive where v is active. Riemann sums give
\[
 \lim_{h\downarrow0}\tfrac12\sum_p\ell_p^2
  =3\int_{\mathbb R^4} f^2
  \le\pi^2\left(3\int_0^6 s u(s)^2\,ds+\frac1{5000}\right)
  <1.081\pi^2<12\pi^2/11 .                                                \tag{8}
\]
For the tail of the Riemann sum one may dominate by the integral of a constant times \((1+|y|)^{-8}\) over the union of the translated cells. The bound on the v contribution uses \(\int_0^\infty s/(1+s)^4\,ds=1/6\).

Run radialslack.py with standard Python. In \(t=s/(4+s)\), \(u'=(1-t)^2 P'(t)/4\). Check (6) in Bernstein form on ten equal intervals in \(0\le t\le3/5\). For the integral in parentheses before the tail fee, integrate \(48 t P(t)^2/(1-t)^3\) using the first 61 terms of the inverse-cubic series. Bound the rest with \(|P|\le1\) there and the geometric ratio \(5/8\). The upper bound including the fee is less than 1.079914.

## 3. Passing every individual scalar test

For **every** sufficiently small h and every face, even the following sharpened version of XLVI (3) holds:
\[
 E_p < \ell_p\sum_{\Gamma\supset p}
        \left[\frac{\ell_p}2\sum_{q\ {\rm side}} y_q+
                2\bar A_\Gamma\bar B_\Gamma-2|\delta A_\Gamma\delta B_\Gamma|\right].
                                                                            \tag{9}
\]
Here \(A_0,A_1\) and \(B_0,B_1\) are the side chord pairs of XLVI. The absolute values are inside the sum. The bound is necessary with a weak sign for Wilson stationarity since the diagonal-dependent changes cancel separately in each three-cube in XLVI (2). Likewise **at every z** the half-mesh surplus b is strictly positive, so \(g=l\) is feasible when (6) of LI is dropped.

To see this, first work on a bounded rescaled region, say \(|hp|^2\le8\). At a face use whichever smooth branch w realizes f there, extended to a neighborhood. At all translates used in the comparison the actual lengths are at least the corresponding w values times \(h^2\). This is uniform for small h since u is negative near the cutoff, and v is active only at a positive distance beyond \(s=2\). The sine length is increasing for these small arguments, including on a small negative extension. Thus
\[
           E_p/h^6\le -w\Delta w+O(h^2)
                        \le8 f(hp)^3-c f(hp)+O(h^2)
\]
with a **uniform** \(c>0\) on that compact set by (6) and the v derivative. The extra error from the sine is harmless by the smooth expansion on each branch. The right side of (9) divided by \(h^6\) is \(8 f(hp)^3+O(h)\) by local Lipschitz continuity. Since f has positive minimum here, (9) follows. At a half site \(C^+/h^6=48 f(hz)^3+O(h)\) by LI (7). The six estimates just proved, centered at \(hp=hz+O(h)\), give \(b>0\) there as well.

For the unbounded region the active branch is v. Its spatial derivatives through order four satisfy \(|\partial^j v|\le C_j v(1+s)^{-j/2}\). The same bounds with an extra factor \(h^4 v^2\) hold for the correction \(m(h^2v)/h^2-v\), by the smooth sine-length formula. Taylor expansion in symmetric pairs gives
\[
 E_p/h^6=-v\Delta v+O\big(h^2 v^2/(1+s)^2+h^4 v^4/(1+s)\big)<0
\]
uniformly for \(s\ge7\), since \(\Delta v\gtrsim v/(1+s)\). This proves both claims also at arbitrarily large radii. The two regions overlap for all centers and their fixed neighborhoods when h is small.

## 4. Failure within one layer

Choose half sites with \(hz\to(1,0,0,0)\). All relevant smooth values now come from u. Write \(f,G\) below at this limiting point, so \(G=|\nabla f|^2\). Directly from the length differences one has
\[
 \begin{split}
 b/h^6&\longrightarrow 48 f^3+6 f\Delta f=6u A,\\
 D_0/h^6&\longrightarrow 6G,\qquad
 R/h^4\longrightarrow16 f^2,\qquad |c|/h^5\longrightarrow12 f\sqrt G .
 \end{split}                                                                \tag{10}
\]
Indeed in each direction three faces change on each of the two incident half edges, with an actual displacement of one unit. For \(\delta_i H_i\) all six faces contribute, with the two compared centers one unit apart for each face. The lower costs are of order \(h^6\). Use the actual cap or \(h^2\) in K.

Divide (4) by \(h^{10}\) and take the limit. It would require \(6u A\ge 3G/2\), in contradiction to (7). The two numbers are approximately .05355 and .64063. Thus the obstruction holds for every sufficiently small h. Equivalently (2) requires \(t_*/h^6\to3G\), since the excesses of order \(h^6\) do not affect the leading vector of order \(h^5\).

The stronger condition in this example uses an incident group of eight half edges at a **single** corner with the surrounding costs kept in the price. No assumption of a radial form for a stationary field is made. The result shows a strict distinction between necessary conditions. It does not classify solutions of the combined inequalities at finite amplitude.
