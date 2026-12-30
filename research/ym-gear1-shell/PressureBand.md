# The signed replica estimate XXIV. A finite band of real pressure integrals at the critical two-loop width

We give a sufficient condition for the ordinary periodic Wilson problem. It uses **one real quadratic integral per dyadic side**, without derivatives of the pressure or evaluation at complex coupling. Only \(O((\log N)^3(\log\log N)^5)\) Fourier indices can occur at side N. The largest constants are substantial. This is a different condition from XXIII, where a single high derivative sufficed at larger radius. We keep the full critical strip width of XIV in the running variable, including the two-loop power, using an auxiliary holomorphic multiplier and a positive kernel. The multiplier is used on trigonometric polynomials, regardless of the location of Fisher zeros of either partition function.

The size and order estimates, starting conditions and implications below are proved. For the interacting measure we have not proved the required upper estimates on the new pressure integrals beyond the starting range. A signed cancellation in them still has to be proved for 4D SU(2).

## 1. Real data and statement

Use Haar probability and exponent \(b\sum_p \operatorname{Re}U_p\) with normalized trace. On periodic cubes of dimension D define
\[
 P_m=m^{-D}\log Z_m,\qquad Y_m=P_m-P_{2m},\qquad
 D_N=\log Z(N/2,N,\ldots,N)-\tfrac12\log Z_N .
\]
Use D=4 except in the five-dimensional control. The symbols below use natural logs unless a base is shown. Put
\[
\begin{split}
 \alpha&=11/(3\pi^2),\qquad \kappa=51/121,\quad R(b)=e^{b/\alpha}b^{-\kappa},\\
 u&=512 e^{-x},\qquad L(x)=-\log(1-e^{-u}),\qquad
 b(x)=\alpha[L(x)+\kappa\log(1+L(x))],\\
 F(x)&=1+1/\log(4+\max(x,0)).
\end{split}
\]
This b is an increasing bijection from the real line to the positive axis with derivative at most one. In fact \(L'=u/(e^u-1)\). As \(x\to\infty\), \(R(b(x))\sim \alpha^{-\kappa}e^x/512\), and \(R(b(x))\ge e^x/512\) everywhere by \(L\ge x-\log512,\ b\le1+L\).

Choose an integer \(t\ge12\). For \(k\ge t,\ N=2^k,\ m=N/2\), set
\[
 h_k=\lceil\log_2 k\rceil,\qquad
 X_k=1+(k-t)\log 2-2\log(k h_k/(t h_t)),\qquad
 A=64e(t h_t)^2/2^t .
\]
The factors satisfy \(0<X_k-X_{k-1}<\log2\) for \(k>t\) by \((13/12)^2(5/4)^2<2\), \(A\le36e<98\), and \(A N e^{-X_k}=64k^2 h_k^2\).

For each \(k>t\) set \(h=h_k,\ T=k h^2,\ P=24 h,\ \epsilon=1/(24T)\). The real input on the period \([-P/2,P/2]\) is
\[
 W(x)=e^{-2\cosh x}\,Y_m(b(X_k+x)).
\]
Extend by periodicity; endpoint values on a null set do not matter. For a period integral write \(\langle f\rangle=P^{-1}\int_{-P/2}^{P/2}f\). Define a finite kernel and its degree by
\[
\begin{split}
 J&=\lceil\log_2(1/\epsilon^2)\rceil,\quad B_0=67584\, k T^2,\quad
 p_j=\lceil B_0\,2^{-3j/2}\rceil,\quad l_j=P 2^j,\\
 K(z)&=\prod_{j=1}^J\left(\frac{\sin(\pi l_j z/P)}{l_j\sin(\pi z/P)}\right)^{2p_j}
     =\sum_{|n|\le B}a_n e^{2\pi i n z/P},\qquad B=\sum_j(l_j-1)p_j .
\end{split}
\]
Use removable values. The coefficients are nonnegative, symmetric and sum to one, since each unsquared factor is the characteristic function of a centered discrete uniform variable. We have \(B<3PB_0\) by summing the geometric series \(\sum_{j\ge1}2^{-j/2}=1+\sqrt2\), with rounding cost \(<4P/\epsilon^2\). In particular one can use the product without expanding its frequencies.

The new test at k is
\[
 \boxed{\quad
 {\cal E}_k=\left\langle\left\langle W(v)W(w)\operatorname{Re}K(v-w-i\pi)
                   \right\rangle_v\right\rangle_w
    =\sum_{|n|\le B}a_n e^{2\pi^2 n/P}
                  |\langle W(v)e^{-2\pi i n v/P}\rangle|^2\le N^2 .\quad}       \tag{1}
\]
For a fully real implementation of the weight one may pair the indices at \(n,-n\) into cosines and hyperbolic cosines. The signed kernel in the first formula is essential. All evaluated partition functions are at positive real b.

Assume (1) for successive k through K of interest. For \(t=12\), 4D SU(2) with the disk inputs of XIX, one can start the tests at 26 instead of 13. Then at every achieved k,
\[
     \boxed{\qquad D_N(b(x))\le8192^{-1}\exp(-A N e^{-x} F(x))
                      \qquad (-\infty<x\le X_k).\qquad}                       \tag{2}
\]
The first \(k\) reaching each upper endpoint is as follows. The table refers to the target range in (2); test (1) itself consults a padded real interval extending beyond this range.

| endpoint | t=12 | t=64 |
|---:|---:|---:|
|1.19652|27|77|
|2.48|32|82|
|4|39|87|
|8|55|103|
|18.5|97|145|
|1950|7609|7655|
|8500|33049|33095|

For example the 4D SU(2) case \(t=12\) takes 72 additional estimates through 18.5. Its last degree is 59990173617457132. The growth order alone should not be taken as evidence of computational practicality. For any fixed t the degree is eventually much smaller than even the side length.

In 4D, by III, (2) implies
\[
             \gamma(b(x),n)\ge2A e^{-x}F(x)
                   \quad\text{for every integer spatial side }n\ge N.
\]
The same holds in periodic thermodynamic vacuum limits. In particular \(\gamma R\ge 2A/512\), exceeding .382 when \(t=12\). For a successful infinite string, the actual cubes at \(b(X_k)\), spacing \(1/R(b(X_k))\), have periods in physical units of order \(k^2 h_k^2\). Their thermal excess at the full period tends to zero by (2). The proof of XXIII §4, using the ground-state comparison for four reflected strips, gives the same lower bound \(2A/512\) for the time gap in every reflected-double off-diagonal limit with the stated OS data along this trajectory. The result is conditional on (1) and does not supply existence, nonzero separated covariance or the other field-theoretic axioms.

## 2. Uniform starting estimate

Here is an elementary common start for the three actual measures, independent of the disk estimates used for the optional longer prefix. For \(|b|\le10^{-5}\) a single plaquette weight minus one has sup norm at most \(2\cdot10^{-5}\). Join plaquettes sharing a link; the maximum degree in D at most five is 28. Expanding the product gives a polymer model of connected sets with a product bound on activities, since disjoint link sets are independent under product Haar. For any subsystem of plaquettes, the ratio of its integral to the one with a single plaquette removed differs from 1 by at most .001. Indeed induct on subsystem size, conditioning the polymer expansion on the component covering the removed plaquette, if any. At size j the number of choices is at most \(28^{2j-2}\) by a spanning-tree walk, and deleting the closed neighborhood costs at most \(.999^{-29j}\) by the induction assumption. The resulting geometric sum is less than .001. This also proves nonvanishing and gives \(|Y_m|\le1\) on the disk by summing the logarithms of the ratios.

The Taylor series for \(Y_m\) starts at degree at least m. For detail, coefficients of the log are sums of joint cumulants, with a disconnected tuple giving zero by independence. A connected tuple of fewer than m plaquettes lifts uniquely relative to a fixed root location. Add faces along a spanning tree, sharing at least one link. The coordinate span on each axis of the lifted vertices is at most the number of faces, hence strictly below m, so there are no additional identifications. The same rooted tuples and expectations occur on the two volumes. The volume factors cancel. This proves the contact assertion including repeated faces.

For \(x\le X_t=1\) we have \(b(x)\le e^{-u}\). Schwarz with this contact order implies
\[
      D_N\le (N^D/2)Y_m\le (N^D/2)e^{-m(u-12)}
                   \le (N^D/2)e^{-230 N e^{-x}} .
\]
The first comparison is coordinate pressure monotonicity from the positive transfer spectra. Since \(AF\le196\), this proves (2) at the initial side.

For the optional 4D SU(2) prefix with \(t=12,\ 13\le k\le25\), use the radius .936 and \(|Y_m|\le12(.016345)<1\) of XIX, with contact order \(4m\) from XII. Throughout \(x\le X_{25}\), \(u>.155\) and
\[
            2\log(.936/b(x))\ge .45 u.
\]
For \(u\le1\) check intervals with endpoints .155, .2, .35 and 1 using monotonicity; for \(u\ge1\) use \(b(x)\le e^{-u}\). Schwarz now gives (2) since \((.45-196/512)(.155)N>\log(8192N^4)\) for \(N\ge8192\). This directly proves the prefix of (2) without claiming (1) at those sizes.

## 3. An analytic polynomial and the old interval

Fix \(k>t\) and write \(a=X_{k-1}-1\). Center the new problem at a. Define
\[
        G(z)=\left\langle K(a+z-X_k-v)\,W(v)\right\rangle_v .
\]
By Cauchy in the weights \(a_n\), (1) implies \(|G|\le N\) everywhere on the **closed strip** \(|\Im z|\le\pi/2\). Indeed the two endpoint bounds are the same by symmetry and intermediate exponential weights are convex combinations or smaller. No analytic continuation of W has been used.

We recall the two transfer inequalities used in XXIII §2. For \(C=8192,\ D_m\le1/C\),
\[
      Y_m\le496\,m^{-D}D_m^2,\qquad D_N\le C D_m^2 .
\]
They use only positive transfer spectra, so apply to all three measures here. Thus (2) from \(k-1\) propagates at once to \(x\le X_{k-1}\). On this old interval
\[
       Y_m(b(x))\le \exp(-A N e^{-x}F(x)).
\]
Set
\[
     M=A N e^{-a} F(a+1/2)\le704\, kT,\quad
     w=\log(1+1/\epsilon),\quad
     r=1+\log2+\tfrac12\log(1/\epsilon).
\]
Here \(M\le4e\cdot64(k-1)^2 h_{k-1}^2\) and \(B_0\ge4M/\epsilon\).

Use the rectangle \(-w\le\Re z\le r,\ |\Im z|\le\pi/2\), slit along \([-w,0]\). Take the branch with positive real part of the square root in
\[
     \tau=e^{-z},\quad v=\sqrt{1-\tau^2},\qquad
     g(z)=\frac{\tau}{(1+\epsilon v)^2}-e^{-2r}e^z .
\]
We claim that \(\Re g\le0\) on the outside boundary. Indeed
\[
 \Re\frac{\tau}{(1+\epsilon v)^2}
 =\frac{(\Re\tau)(1+\epsilon^2(1-|\tau|^2))
                           +2\epsilon\Re(\tau\bar v)}{|1+\epsilon v|^4}.
\]
If \(\tau=p+iq,\ v=c+id\), then \(cd=-pq\) and
\[
 0\le c^2-q^2=(1-|\tau|^2+|1-\tau^2|)/2\le1 .
\]
Consequently \(0\le\Re(\tau\bar v)=p(c^2-q^2)/c\le p\min(1,c)\) in the open domain. The numerator is nonpositive at \(|\tau|=1+1/\epsilon\), and is everywhere at most \(p(1+\epsilon c)^2\), since \(1-|\tau|^2\le c^2\). This proves the claim on all four sides by continuity. On the slit at real \(z=s,\ t_0=e^{-s}\ge1\) the boundary values from either side satisfy
\[
     \Re g\le \frac{t_0}{1+\epsilon^2(t_0^2-1)}
         \le t_0(1-\epsilon^2(t_0^2-1)/3).                                   \tag{3}
\]
The first inequality drops the last term and bounds the real part by the modulus. The second uses \(1+\epsilon^2(t_0^2-1)\le3\).

## 4. Positivity of the kernel on the slit

On real arguments \(0\le K\le1\). If \(2^{-j}\le |y|\le P/2\), the jth factor is at most \(4^{-p_j}\), using \(|\sin(\pi y/P)|\ge2|y|/P\). Hence
\[
 \begin{array}{ll}
 -\log K(y)\ge (M/\epsilon)|y|^{3/2}
       & (2^{-J}\le |y|\le1/2),\\
 -\log K(y)\ge (3/2)M/\epsilon &(1/2\le |y|\le P/2).
 \end{array}                                                                 \tag{4}
\]
Use \(j=\lceil\log_2(1/|y|)\rceil\) in the first line and \(j=1\) in the second, with \(4\log4/2^{3/2}>3/2\).

At a slit point s average in the real displacement \(y\in[-P/2,P/2]\) so the argument of W is \(a+s+y-X_k\) modulo P. When \(|y|\le1/2\) it needs no wrapping, since \(P/2>w+3\). Also \(a+s+y\le a+1/2<X_{k-1}\). The old bound on W is at most \(\exp(-M t_0 e^{-y})\) using monotonicity of F. Multiplying by \(\exp(M\Re g)\), (3) shows the possible loss in the exponent is at most
\[
   M t_0[|y|-\epsilon^2(t_0^2-1)/3]
       \le \frac{2M}{3\epsilon}(|y|+\epsilon^2/3)^{3/2}
       \le (M/\epsilon)|y|^{3/2}+M\epsilon^2 .
\]
The middle inequality maximizes over \(t_0\ge0\). Use (4), or for \(|y|<2^{-J}\) use \(2^{-J}\le\epsilon^2\). The net factor is at most \(\exp(2M\epsilon^2)<3\). For the remaining displacements, (4) absorbs \(M(1+1/\epsilon)\) and the input W is bounded by \(100 k\) on the full period, by \(0\le Y_m\le 10 b\) and \(b(x)\le 1+\max(x,0)\).

Thus \(|G\exp(Mg)|\le N\) on the slit too. Apply the maximum modulus principle, using either boundary value at the cut, to obtain this bound throughout the slit rectangle. At the target \(x\in[X_{k-1},X_k]\), \(\delta=x-a\in[1,1+\log2]\). The real multiplier satisfies
\[
    g(\delta)\ge e^{-\delta}[(1+\epsilon)^{-2}-\epsilon]
                   \ge e^{-\delta}(1-3\epsilon).
\]
On \([a+1/2,x]\), \(-F'\ge1/T\) since \(4+X_k\le k\) and \(\log k\le h\). Thus \((1-3\epsilon)F(a+1/2)-F(x)\ge1/(4T)\). Using \(A N e^{-x}\ge64kT\) we have
\[
          0\le G(\delta)\le N \exp[-A N e^{-x}F(x)-16k] .                       \tag{5}
\]

## 5. Recovering the point value without halving the exponent

Here use the Wilson transfer structure a second time. For \(0\le b'\!-\!b\le\eta=1/(200N^D)\), on the spatial cube of side N, let \(\lambda_i\) be the ordered unnormalized positive physical eigenvalues. Then
\[
  \lambda_i(b')\ge e^{-6N^{D-1}(b'-b)}\lambda_i(b),
  \qquad \lambda_0(b')\le e^{10N^{D-1}(b'-b)}\lambda_0(b).                      \tag{6}
\]
Indeed the transfer is a sandwich of the gauge-projected kinetic convolution by the exponential of half the spatial plaquette sum. The unnormalized kinetic multipliers are nondecreasing for \(b\ge0\). On one link they are \(I_j(b)\) in the circle case and \(2 I_{j+1}(b)/b\) for SU(2) at twice-spin j, with positive series and the limiting interpretation at zero. Tensor products and the fixed gauge projection preserve the comparison. The spatial multiplier ratio is bounded below by \(\exp(-3N^{D-1}(b'-b))\), since there are at most six spatial plaquettes per site. The min-max principle gives the first inequality after applying the invertible multiplier to the trial subspace. The second follows by pointwise comparison of the nonnegative kernels, including the at most four temporal plaquettes per site.

Consequently the sum \(X=\sum_{i>0}(\lambda_i/\lambda_0)^{N/2}\) decreases by at most a factor two. Since
\[
       \tfrac12\log(1+X)\le D_N\le\log(1+X),
\]
we get \(D_N(b')\ge D_N(b)/4\). This relative estimate is why taking a short average in (5) preserves its full leading exponent.

In fact \(6 B\eta\le P\) by the degree bound and \(2^{4k}>(18/200)67584 k^7\) for \(k\ge13\). Thus \(K(y)\ge1/2\) on \(0\le y\le\eta\) by the nonnegative Fourier weights and \(\cos(\pi/3)=1/2\). At the target the corresponding arguments of the taper have modulus at most \(\log 2+\eta<1\), so the taper is at least \(1/64\). Since \(b'\) in (6) can be taken as \(b(x+y)\), we conclude
\[
    G(\delta)\ge\frac{\eta}{P}\cdot\frac12\cdot\frac1{64}
                         \cdot\frac{2}{N^D}\cdot\frac{D_N(b(x))}{4}.
\]
Combine this with (5). The loss \(51200\,P\,N^{2D+1}e^{-16k}\) is at most \(1/8192\) for \(k\ge13,\ D\le5\). This proves (2) by induction.

## 6. Controls and verification

For the **actual Wilson circle** use the independent Ward bound at eight, in the form \(D_{2m}>.105\) at \(m\ge14\) used in XXIII. By §2 the initial (2) holds on this model too. Thus at least one of its real quadratic tests (1) fails in \(13\le k\le55\), or in \(65\le k\le103\) for the second starting option. No SU(2) extension of the starting disk is used here.

For actual 5D SU(2) the initial (2) and the implication from (1) to (2) apply, so any independent thermal lower bound violating (2) forces a failure by that rung. We have no such interacting lower bound in the stated range. As a numerical check on the massless limits, take the nonzero momentum oscillators of XXIII §5. The 12 lowest 4D photon modes give \(D_N>.208\). The 24 lowest 5D momentum-polarization modes with three colors admit 300 orthogonal singlet pairs, yielding \(D_N>.222\) after projection to global color singlets. These controls already fail the thermal target. The free calculations do not evaluate (1) for interacting 5D SU(2).

Run python3 pressureband.py. It uses rational comparisons, including the endpoint inversions, degree formula, two starts, elementary bounds in the induction, and controls. It does not evaluate the unknown moments. In particular no positivity property of a signed real kernel and no interpolation of a finite collection of Monte Carlo data is assumed to prove (1).
