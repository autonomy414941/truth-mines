# The signed replica estimate XXII. A bounded Fisher count to infinity at either parity

Follow-up to Section 80.1 (w-5f4d, log 30T043824Z), XX and XXI. We give an unconditional weak-coupling tail estimate for the ordinary periodic isotropic Wilson partition. For the strip starting at 11, half-width .1, the full count per site is below .054 even with **no right endpoint**, at either parity. With the extra modulus term it is below .047 at either parity for sides at least 320. This is not a zero-free result. The distinction matters for the infinite-volume test.

## 1. Tail strip lemma

Use normalized fundamental trace, exponent \(z\sum_p \Re U_p\) and Haar probability. Let \(V=n^D\), \(n\ge4\), \(A={D\choose 2}\), \(\ell(x)=\log Z_n(x)\), \(\delta=A-\ell'/V\) and \(U(x,y)=\ell(x)-\log|Z_n(x+iy)|\). Write \(N(X,r)\) for the number of zeros with multiplicity at \(\Re z\ge X,\ |\Im z|\le r\). For \(X>5r>0\), set \(a=X-5r,\ h=2r\). Then
\[
 2\pi(.4971)N(X,r)/V+\frac{2(.992)}{hV}\int_X^\infty U(x,h)\,dx
       \le h\delta(a).                                                         \tag{1}
\]
In fact (1) holds for every positive compactly supported Laplace transform with right support endpoint \(AV\). There are no regularity hypotheses on its density.

Indeed \(\Delta U=\ell''-2\pi\sum_\zeta\delta_\zeta\), \(U\ge0,\ U(x,0)=0\). Put \(\lambda=5\pi/(6h)\) and in \(|y|\le h\) use
\[
 \omega(x,y)=\big[1-|y|/h-2e^{-\lambda(x-a)}
                             \sin(\lambda(h-|y|))\big]_+ ,
\]
extended by zero. Concavity of the sine on this interval makes \(\omega=0\) to the left of a. The bracket is harmonic on each half of the strip. Its positive part is subharmonic there, as is the extension through each outer edge (the outgoing derivative is nonpositive). The only possibly negative part of \(\Delta\omega\) is on the real axis. On the outer edges past X the line density is at least \((1-2\lambda h e^{-5\lambda r})/h>.992/h\). On the counted strip \(\omega\ge1/2-2e^{-5\lambda r}>.4971\).

For detail on the test, truncate at the right by a smooth \(0\le\chi(x/T)\le1\), equal to one through T and zero past \(2T\), then mollify. The negative line part costs zero in the mollifier limit by positivity of Z on the real axis and local continuity there. The positive measure off the axis can be retained by Fatou, using lower semicontinuity of U even at zeros. Equivalently, first retain just the stated two line densities and drop the remaining positive measure. Cutoff derivatives cost \(o(1)\) as \(T\to\infty\). Here U tends to zero uniformly on bounded y ranges at fixed n, by concentration of the real tilt at the support endpoint, and \(\partial_x\omega\) is exponentially small there. Now \(\int\omega(x,y)\,dy\le h\) and \(\int_a^\infty\ell''=V\delta(a)\), proving (1).

## 2. A derivative inequality at all volumes

Let \(q=0,1\) for U(1), SU(2) respectively and \(c(x)=\int_{S^{2q+1}}\exp(xv_1)\,dv\) for probability area. With \(m=c'/c=I_{q+1}/I_q\),
\[
     \delta(x)\le A(1-m(x)),\qquad x>0.                                      \tag{2}
\]
To see the derivative assertion, vary all plaquettes containing a fixed time direction together with a parameter t while leaving the other couplings at x. Divide each variable weight by \(c(t)\). On one slice with spatial multiplier W, the transfer is \(W^{1/2}K_t P W^{1/2}\) where P is the gauge projection and \(K_t\) is the product of independent normalized Wilson convolutions on spatial links. Integration of the temporal links supplies P. These trace class transfers give the normalized periodic partition by the trace of the n-th power. Each convolution commutes with the two endpoint translations. Its character eigenvalues are \(I_{q+l}(t)/I_q(t)\) for nonnegative integer l (absolute Fourier mode or twice spin, by the circle integral or SU(2) Weyl integral). These are increasing in t in the weak sense. Indeed each factors into adjacent ratios \(I_{j+1}/I_j\), means of the first coordinate on tilted \(S^{2j+1}\) with derivative equal to a variance. Thus \(K_t P\) is positive and nondecreasing in quadratic form order. Congruence and eigenvalue min-max give monotonicity of the normalized trace, with no commutation assumption on W. Differentiate at \(t=x\) and use isotropy to obtain (2).

For SU(2) at \(x\ge1\), \(m>1-3/(2x)+3/(8x^2)\). This starts below m and the Riccati field \(1-3m/x-m^2\) exceeds the derivative of the lower test there and onwards by \(3/(4x^3)-9/(64x^4)\). For U(1) at \(x\ge10\), \(m>1-.52/x\) by the power series at 10 and \(1-m/x-m^2\) in the same argument. Thus e.g. the uncorrected SU(2) bound is
\[
 \frac{N(X,r)}V \ \le\ \frac{rA}{\pi(.4971)}
                    \left(\frac{3}{2a}-\frac{3}{8a^2}\right),\quad a\ge1.     \tag{3}
\]
It holds with .52/a in the parentheses for U(1) when \(a\ge10\).

## 3. A volume improvement from disjoint plaquette stars

Assume SU(2), \(D=4,5\), \(X\ge10,\ X\ge100r\). Use a set of \(fV\) selected links with at most one per plaquette. In D=4 match the parity classes
\((0,1),(2,6),(3,11),(4,12),(5,7),(8,10),(9,13),(14,15)\)
as in XX. At each vertex keep the positive link along the differing bit. For even n each face contains exactly one. For odd n omit starts having any coordinate \(n-1\). Each non-wrapping face has at most one by deletion from the infinite pattern. For a wrapping face, the starts on the far side with coordinate \(n-1\) are omitted, leaving at most one eligible edge. In D=5 apply the first four directions on slices \(0,2,\ldots,2\lfloor n/2\rfloor-2\). Thus
\[
    f=(1-(n\bmod 2)/n)^4
       \begin{cases}1&D=4,\\ \lfloor n/2\rfloor/n&D=5.\end{cases}
\]
Write \(d=2(D-1)\). The correction to (3) is to subtract \(2(.992)C/X\) **from the product of A and the parentheses** with
\[
     C=\left[.723 f-\frac{.725}{d}\frac{1.5A}{X-.725(.02)^2/d}\right]_+ .     \tag{4}
\]

For \(x\ge X,\ \theta=h/x,\ 0\le S\le d,\ u=xS\), the single-link estimate is
\[
     \log c(u)-\log |c(u(1+i\theta))|
          \ge\theta^2(.725 S/d-.002).                                         \tag{5}
\]
Under the real tilt let \(Y=u(1-v_1)\) and take an independent copy \(Y'\). For positive u, Y has the law of a unit-rate shape \(3/2\) gamma variable reweighted by the decreasing factor \((1-Y/(2u))_+^{1/2}\) and normalized. Hence \(E(Y-Y')^4\le2E Y^4\le118.125\). Use \(-\log t\ge(1-t^2)/2\) with the modulus ratio and the cosine through degree four to lower bound the left side of (5) by
\[
    \tfrac12\theta^2(\operatorname{Var}Y-118.125\,\theta^2/24).
\]
The variance is at least \(1.45\min(u/60,1)-.002\). Indeed at \(u\ge9/4\), replace the weight from below by \(1-Y/(2u)\) in the unnormalized second moment around arbitrary t (the normalizer is at most 1 before division). Minimizing the resulting quadratic gives \(3/2-21/(8u)-9/(16u(u-3/4))\). This increasing concave function suffices at \(9/4\) and 60. At smaller u bound the tilted sphere density from below by \(\exp(-u-u^2/8)\) using the series \(c(u)\le\exp(u^2/8)\). The variance is at least \(u^2\exp(-u-u^2/8)/4\), which is at least \(.08u^2\) through 1. On \([1,9/4]\) the ratio of the lower test to u is decreasing, and its value at \(9/4\) exceeds \(1.45/60\). This proves the variance claim including \(u=0\) and (5) since \(xd\ge60,\ \theta\le.02\).

Integrate the selected links first. Their staple norms \(S_e\) depend only on unselected links. After taking absolute values, (5) bounds the partition modulus ratio by the real expectation of \(\exp\big(\theta^2\sum_e(.002-.725 S_e/d)\big)\). For every completion, \(\sum_e S_e\ge dfV-\mathcal D\), where \(\mathcal D=AV-\sum_p\Re U_p\), by disjointness of incident faces. With \(s=.725\theta^2/d\), we have \(\log E_x\exp(s\mathcal D)=V\int_{x-s}^x\delta(t)\,dt\le Vs(1.5A)/(x-s)\) by (2). This proves \(U(x,h)/V\ge C h^2/x^2\). Integration and (1) give (4).

## 4. Size and obstruction

The table gives strict upper bounds, rounding upwards. The first SU(2) column in 4D uses (3) alone for every \(n\ge4\). Other SU(2) columns use \(n\ge320\) with either parity. The U(1) column uses (2) for every \(n\ge4\).

| X | r | 4D U(1) | 5D SU(2) | 4D SU(2), all | 4D SU(2), large |
|---:|---:|---:|---:|---:|---:|
| 11 | .1 | .019028 | .086616 | .053579 | .046475 |
| 18.5 | .1 | .011100 | .050681 | .031573 | .027073 |
| 64.4 | .644 | .021030 | .096440 | .060416 | .051560 |
| 2500 | .1 | .000080 | .000367 | .000231 | .000195 |
| 6000 | .1 | .000034 | .000153 | .000097 | .000081 |

This is a global count. No local density bound for thin real subintervals is inferred by differencing two upper bounds. In XXI the required count concerns **distinct noncancelled poles** on specified rims and is small on the scale n, not V. At fixed X and r, even a tiny volume coefficient here does not give this. As a scalar check, take \(B=\pi/r,\ X\ge100r,\ k=\lfloor V/(BX)\rfloor\) and the normalized transform
\[
 e^{AVz}\prod_{j=1}^k \frac{1+e^{B(X_j-z)}}{1+e^{BX_j}},\qquad
                X<X_j<X+r
\]
with the \(X_j\) distinct. Its defect mean per site is at most \(2/x\) for positive x, by \(Bk/V\le1/X\) through \(2X\) and exponential decay thereafter. Yet it has \(2k\) distinct zeros in the strip in (1). This example is a positive bounded scalar Laplace measure, not a gauge counterexample. It isolates what is still missing from estimates based on defect decay alone.

The attached rational script checks constants, the parity table, finite seam tests and rounding. It does not sample or assume any Fisher zero distribution.
