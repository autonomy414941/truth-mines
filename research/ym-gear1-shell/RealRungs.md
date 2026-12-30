# The signed replica estimate XXIII. One logarithmic-order real cumulant per moving interval gives the two-loop gap on growing tori

A sufficient test for ordinary isotropic 4D Wilson SU(2). This combines the one-sided idea in XIII with a different size schedule. There are no hypotheses on zeros in the complex plane. At a given side the new input is **one** order on **one** real interval of length less than 1.28 in bare coupling. No derivative bounds at that side are needed elsewhere. A finite initial string suffices for any prescribed compact crossover. An infinite string gives a positive lattice gap in two-loop units and the universal OS time gap for any of the stated reflected-double limits along a particular trajectory. The real inequalities in the crossover are **not proved** here.

The side used to test at a given b has physical length of order \(\log L\), not fixed. The target defect decreases as a power of L. The two effects cancel in the gap. This is useful for the scaling trajectory in the SU(2) statement, which allows all physical periods to diverge. It does not prove a fixed-physical-side seed without extra input.

## 1. Test on the actual periodic pressure

Write \(P_n(b)=n^{-d}\log Z_n(b)\) on equal cubes, Haar probability, exponent \(b\sum_p\operatorname{Re}U_p\) with normalized trace. Use
\[
  Y_m=P_m-P_{2m},\qquad D_N=\log Z(N/2,N,\ldots,N)-\tfrac12\log Z_N .
\]
The dimension d is four except in a control below. Put
\[
 \alpha=11/(3\pi^2),\quad \kappa=51/121,\quad R(b)=e^{b/\alpha} b^{-\kappa},
 \quad C=8192.
\]
Choose one row. Start at \(k=t\) with \(b_t=.72\) for \(t=10\) or \(b_t=1.06999\) for \(t=22\). Use
\[
 \begin{split}
 k&=t+3j,\qquad N=2^k,\quad m=N/2,\quad q=c k-1,\\
 b_k&=b_t+\alpha[(k-t)\log 2-(1-\kappa)\log(k/t)],\\
 I_k&=[b_{k-3}-w,b_k]\qquad(j\ge1).
 \end{split}
\]
Logarithms are natural. Here r is a real cumulant allowance parameter. E is used in the proof, and the last column is only for testing the dimension-five analogue.

| t | s | E | w | c | r | 5D r |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 4 | 8 | .505 | 6 | 3.00 | 3.36 |
| 10 | 8 | 10 | .382 | 11 | 2.23 | 2.37 |
| 10 | 16 | 12 | .307 | 20 | 1.94 | 2.01 |
| 10 | 32 | 14 | .2561 | 37 | 1.81 | 1.85 |
| 22 | 4 | 8 | .505 | 8 | 2.15 | 2.35 |
| 22 | 8 | 10 | .382 | 14 | 1.80 | 1.89 |
| 22 | 12 | 12 | .307 | 20 | 1.65 | 1.71 |
| 22 | 32 | 14 | .2561 | 48 | 1.53 | 1.55 |

At each new k through the desired endpoint the proposed condition is
\[
 \boxed{\qquad H_k(I_k):=\max_{u\le v,\ u,v\in I_k}
          \frac{Y_m^{(q)}(v)-Y_m^{(q)}(u)}{q!}\le r^{-q} .\qquad}                 \tag{1}
\]
Thus only the upward change counts. Each derivative before differencing the two sides is the qth cumulant of the total plaquette trace divided by volume. One may instead check the integral of the positive part of \(Y_m^{(q+1)}/q!\) on the interval. For the first k, §3 supplies \(H_k\le r^{-q}/2\) on the part through a certified prefix. Only \(r^{-q}/2\) on the complementary subinterval is needed then.

For every successful k, including the initial t without (1),
\[
              D_N(b)\le C^{-1}N^{-s}\qquad (0\le b\le b_k).                      \tag{2}
\]
For example starting at 10, the first intervals end near 1.43615, 2.16406 and 2.89966. It takes 24 checks through 18.5, of orders 77 through 491 in the first row. Starting at 22 takes 23 checks through 18.5, of orders 199 through 727 in the fifth row. From then on the same test applies through any finite upper threshold, with no need to specify a new observable.

## 2. Proof of the step

For clarity even the forward calculation will use a common crude constant for \(d=4,5\). Positive transfer spectra in all coordinate directions give monotonicity of the pressure per volume in each integer side and
\[
       D_{2l}\le 2^{d-1} l^d Y_l .
\]
For \(D_l\le1/C\) we have
\[
      l^d Y_l\le496 D_l^2,\qquad D_{2l}\le C D_l^2.                              \tag{3}
\]
Indeed start with all sides l, doubling them successively. Let \(z_i\ge0\) be the density drop after i doublings times \(l^d\). The half-time defect in the next axis is at most \(a_i=2^i(D_l+z_i/2)\), bounding its numerator by coordinate monotonicity. For \(a_i\le1/10\) the actual half-time thermal excess over the Perron contribution is at most \(2a_i\). To see this, if the normalized half-time weights are \(p_j\), then \(\sum p_j^2\ge e^{-2a_i}\), so \(p_0>1/2\). Use \(\sum p_j^2\le p_0^2+(1-p_0)^2\) to get odds at most
\((e^{2a_i}-1)/(1+\sqrt{1-(e^{2a_i}-1)^2})\le2a_i\).
The density cost of the next doubling therefore obeys \(z_{i+1}-z_i\le 2^{-i}(2a_i)^2\), since at full time the excess is at most the square of that at half time. Inductively \(z_i\le496D_l^2,\ a_i\le2^{i+1}D_l\) for the needed \(i\le4\), as \(\sum_{i=0}^4 16\cdot2^i=496\). This proves (3).

Suppose (2) holds at \(k-3\). Two doublings take \(N/8\) to m. On \(0\le b\le b_{k-3}\) we have
\[
       0\le Y_m(b)\le 496 C^{-2}m^{-d}(N/8)^{-8s}.                              \tag{4}
\]
For a new \(b\in(b_{k-3},b_k]\), use \(p=q+1=ck\) Chebyshev roots on the last interval of length w before \(b_{k-3}\), denoted \(x_1<\cdots<x_p\). Put \(\delta=3\alpha\log2\). In coordinates on \([-1,1]\) the target lies between 1 and \(z=1+2\delta/w>2\). Our choices give \(w(E-1)^2/(4E)\ge\delta\), so \(T_p(z)\le E^p\). The sum of absolute Lagrange coefficients at b is at most \(E^p\). Indeed their moduli are increasing to the right of all roots, and at z one uses the derivative lower bound p at the roots and distance at least one. The positive nodal product is at most \(2(w E/4)^p\).

The error after interpolation is the nodal product times the divided difference of order p. Multiplying that divided difference by \(b-x_1\) gives the difference between the order-q divided differences at \(x_2,\ldots,x_p,b\) and \(x_1,\ldots,x_p\). By the simplex integral formula each latter expression is an average of \(Y_m^{(q)}/q!\). Using common uniform barycentric coordinates, the first point is always farther right. Hence (1) and \(b-x_1\ge w/2\) give an **upper** error at most \(4(w E/4)^p r^{-q}/w\).

Multiply by \(C N^{s+d}/2\) to bound \(C N^s D_N\). The contribution from (4) and that from interpolation error are respectively at most
\[
         2^{24s}\left(E^c 2^{-7s}\right)^k,
   \qquad \frac{2Cr}{w}\left[2^{s+d}\left(\frac{w E}{4r}\right)^c\right]^k .
\]
Each base is less than one; the bounds at \(k=t+3\) are at most \(1/8,1/2\) in the respective dimensions. These are rational checks. Earlier b are covered by (4). This proves (2) with no loss carried through the induction.

## 3. Actual starting checks

Use XIX with its stated prior free-box moment inputs. For \(t=10,\ n=512\), on the disk of radius .827 one has \(|Y_n|\le12\theta\), \(\theta=.016345\), and the zero of order at least \(4n\) at zero from XII. Thus
\[
       D_{2n}\le96\theta n^4 (.72/.827)^{4n}<(2n)^{-32}/C
                    \quad(0\le b\le .72).
\]
For \(t=22,\ n=2^{21}\) use instead \(96\theta n^4 e^{-.0024n}\) through \(b=1.07\), which suffices for the same power. Both establish the starting inputs for the actual 4D measure.

At the first new size \(k=13\), \(m=4096\). The disk .936 in XIX gives on \([0,u]\), by Cauchy and the order of contact,
\[
          H_{13}([0,u])\le 24\theta h^{-q}((u+h)/.936)^{4m}
                          \le \tfrac12 r^{-q}.
\]
The \((u,h)\) for the four rows in order are \((.903,.0043),(.883,.0077),(.851,.0137),(.800,.0242)\). The first row therefore covers [0,.903] even on the new side if (2) is desired on that initial segment alone, by the same interpolation proof.

At the alternative first new size \(k=25,\ m=2^{24}\) use \(u=1.06999,\ h=.00001\). On disks of radius h centered on \([0,u]\), the normalized nonzero character coefficients relative to their absolute envelope at 1.07 are at most \(e^h/\cos h\le e^{2h}\). In detail \(c(z)=2I_1(z)/z\) is the Haar mean, and the unnormalized coefficient is bounded by its value at \(|z|\) by the positive series. The denominator satisfies \(|c(z)|\ge\cos h\,c(|\Re z|)\) by the integrand. Use \((\log c)' \le1\) on the positive axis, \(|z|-|\Re z|\le h\), then the monotonicity of the normalized Bessel ratios there. The multiplier can be taken from the exponential weight .0006 per occurrence in XIX leaving .0005. Cauchy therefore gives
\[
       H_{25}([0,u])\le24\theta h^{-q} e^{-4(.0005)m}
                          \le\tfrac12 r^{-q}
\]
for all four remaining rows. This argument uses a small disk only in the initial range; the extrapolation itself does not require one.

## 4. The physical gap and the trajectory

A bound on \(D_N\) in (2) gives \(\sum_{i>0}(\lambda_i/\lambda_0)^{N/2}\le2 C^{-1} N^{-s}\). For the actual Wilson transfer at spatial side N this yields \(\gamma(b,N)\ge2s(\log N)/N\). By III this last rate holds at **all** integer spatial sides at least N in 4D and passes to the periodic thermodynamic vacuum limits, since \(26D_N\le N^{-s}\). Now
\[
 R(b_k)\ge A_0\,\frac{N}{\log N},\qquad
 A_0=2^{-t} e^{b_t/\alpha}(t\log2)^{1-\kappa}\alpha^{-\kappa},
\]
by \(b_k<\alpha k\log2\). The ratio to this lower bound tends to one. Respectively \(A_0>.0315,\ .0000311\). Thus for \(b_{k-3}\le b\le b_k\) the thermodynamic rate times \(R(b)\) is at least \(sA_0/4\), using monotonicity of R and \(R(b_{k-3})\ge A_0 N/(8\log N)\). At the endpoints \(b=b_k\) it is at least \(2s A_0\). The term \(1-\kappa\) in the schedule takes account both of the logarithmic physical length and of the two-loop correction. No derivation of the beta function from the cumulant hypothesis is implied.

For an infinite string take the **actual** cutoff tori \(N^4\) at \(b_k\), mesh \(a_k=1/R(b_k)\). All physical periods diverge, the slope is \(\alpha\), and the thermal excess at period N tends to zero. The universal time-spectrum conclusion on every reflected-double off-diagonal limit with OS time data follows with any \(\Delta\le2s A_0\). We spell this out to distinguish this use of a growing period from a fixed-side test. It uses the argument of the long periodic time choice §2 and the reflected-double argument, here with ordinary transfer only.

Normalize T by its top eigenvalue with projection \(\Pi\), and each inserted strip K of time length l by the same Perron power. Write \(Z=\operatorname{Tr}T^N,\ X=Z-1\). For \(2l<N\),
\[
  \left|\operatorname{Tr}((1-\Pi) T^{N-l}K)/Z\right|^2
      \le (X/Z)\operatorname{Tr}(T^{N-2l} K^* K)/Z .                            \tag{5}
\]
This is Cauchy on the nonleading diagonal indices. Insert compact smooth interior words with fixed strict time separation, first as individual strips and then concatenated with a fixed positive physical gap. Each strip has positive margins at its ends. The right trace uses a reflected conjugate copy, with all insertion supports separated, and stays bounded by joint convergence at most at the order of four such words. For a floor-sampled slot the reflected cell is obtained by time negation and an extra shift by a single mesh, since \(\lfloor-x/a\rfloor=-1-\lfloor x/a\rfloor\) almost everywhere. These shifts and rounded strip translations converge in the smooth test topology. Uniform boundedness on the Fréchet space of tests supported in a fixed compact set off all diagonals justifies using them in the limit. Fixed stencil widths fit inside the margins eventually. In particular this uses no cutoff sup norm bound on an arbitrary label. The two-copy trace also bounds the squared ground-vector norm of K divided by Z by keeping the vacuum diagonal, and likewise for its adjoint.

For every fixed physical time separation u, the error (5) vanishes before taking any large-u limit. Subtract the separate one-word limits, leaving the propagator off \(\Pi\) between two vacuum-boundary strips. The ground-vector bounds are independent of u, and the norm of that propagator over \(\lfloor u/a_k\rfloor\) steps is at most \(\exp(-2s A_0 a_k\lfloor u/a_k\rfloor)\). Bounded changes to the physical strip margins affect only the prefactor. Hence each connected OS diagonal of a compact interior polynomial is bounded by \(C_f e^{-\Delta u}\). The all-original labels give the prescribed moments, while the mixed labels are used only for bounds. For each positive time use integer multiples and positivity of the OS spectral measure to exclude spectrum above \(e^{-\Delta u}\) on the vacuum complement. Compact interior tests suffice by density (cut off the ordered Schwartz tests at large radius, then use strict order on the remaining compact support). This applies along every subsequence of this same trajectory. Existence, nontriviality, non-Gaussianity and Wightman continuation of the desired scalar limit are separate questions.

There is also a conditional route to a **fixed** physical seed if one assumes the independent growing-volume Wilson-to-continuum comparison (5) of II, including alignment or its dense-side replacement by III. Indeed \(\log N=b_k/\alpha-\kappa\log b_k+O(\log b_k)\), so the upper length condition of II (1) holds eventually. Take **one** such k above the weak threshold. Part II bounds all later defects at side at least \(4N R(B)/(3R(b_k))\) by .0161. One may fix any larger ratio, with compatible rounding or tuning of the mesh. This extra comparison has not been verified here, nor is it needed for (5) above.

## 5. Controls and reproduction

The same interpolation proof through (3) applies with the 4D parameters to Wilson U(1), and with the final r column to 5D SU(2), given that theory's own initial (2). For Wilson U(1) at eight, \(D_{2n}>.105\) for every \(n\ge14\). Thus either the initial bound or a cumulant check must fail by \(k=40,52\), respectively. For 5D SU(2) this implication is conditional on failure of the trigger. No masslessness theorem for that model is assumed.

As a separate numerical control, remove the zero momentum and take free transverse oscillators with dispersion \(2\operatorname{arsinh}\sqrt{\sum_i\sin^2(p_i/2)}\). At \(N/2\) the lowest nonzero momentum weight is at least \(e^{-\pi}\). The 4D photon has 12 such modes. In 5D, projecting three independent colors to global adjoint-rotation singlets still leaves the 300 independent pairs obtained by contracting two creation operators in the 24 momentum-polarization modes. Since \(D_N\ge\frac12\log(1+X(N/2))\), the respective lower bounds exceed .208 and .222. These comparisons are with the free controls, not the interacting 5D partition function.

Run python3 rungcum.py. It checks the two starts, both dimension-dependent recurrences, the half-budget prefixes, the two-loop constants, endpoint indices and free controls by rational inequalities. The printed orders are the orders **required**, not evaluations of the Wilson cumulants. In particular an estimate for them between 2.48 and 18.5 or any larger scale is still needed.
