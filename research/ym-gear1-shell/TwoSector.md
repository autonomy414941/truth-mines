# The square-root test XXVI. A common weight, angular energy and two scalar responses

The separate small-sector load in XXV can be large. Here we keep a common radial normalization for both sectors, allowing cancellation of the exchange in XXV (2). This note proves the scalar part for this choice, including a price for varying proportions. It leaves the comparison with the nonlinear load and the facet errors as separate questions.

## 1. The inequality

Use the unit lattice in four dimensions. Let \(u\ge0\), \(0<R=\sum u^2<\infty\), and take at each x a nonnegative unit two-vector \(\ell=(\ell_+,\ell_-)\). Put
\[
 f=\sqrt u,\quad f_s=f\ell_s,\quad \mu_x=u_x^2/R,\quad
 \alpha=|\mathbf E_\mu(\ell_+^2-\ell_-^2)|,\qquad
 J=\sum_x u_x^2(\ell_+^3+\ell_-^3).
\]
Let \(E(h)\) count the squared differences over unordered neighboring pairs once. Assume
\[
       \sup u\le L=\sqrt6 m,\qquad R+\tfrac1{24}\sum u^4\le24\pi^2/11 .
\]
For either the site or the cube sign average of sine curvature, \(u^2=\langle |V|^2\rangle,\ u\ell_s=\langle|P_s V|^2\rangle^{1/2}\), these follow from \(\sup|\operatorname{Im}P|\le m,\ S_{\rm def}\le12\pi^2/11\). Indeed \(\sum u^4\le6\sum_p|\operatorname{Im}P_p|^4\) by Jensen and incidence counting, and \(2S_{\rm def}-R=\sum_p(1-\operatorname{Re}P_p)^2\). The two choices have the same R and \(\alpha\). Directions at zeros do not affect the result.

For the rows below, with \(\alpha\) at most the indicated value,
\[
 \boxed{\quad
 2E(f)+\tfrac32\sum_{\{x,y\}}\sqrt{u_xu_y}|\ell_x-\ell_y|^2
 =\tfrac12 E(f)+\tfrac32\sum_s E(f_s)
 >\tfrac8{\sqrt6}\,j J .\quad}                                                     \tag{1}
\]

| upper imbalance | m | j |
|---:|---:|---:|
| .5 | .3195 | 1.255 |
| .4 | .3195 | 1.27 |
| .21 | .3195 | 1.287 |
| .5 | .315397 | 1.26 |
| .5 | .28 | 1.29 |
| .5 | .25 | 1.33 |
| .5 | .20 | 1.375 |
| .5 | .15 | 1.44 |
| .5 | .10 | 1.52 |
| .5 | .068 | 1.56 |

The fourth row includes the sine peak implied by a chord peak at most .3195. The denominator is J, **not** the total R. In particular a per-vertex loss relative to separate pure chiral cubics must still be charged. No upper bound on \(\alpha\) is presumed for Wilson stationary points.

## 2. Proof

The equality in (1) is the chord identity for unit vectors. Take \(c=4/\sqrt6,\ S=4\pi\sqrt{2/3}\). We use the scalar Green estimate from III on each of the three functions,
\[
 E(h)\ge \frac{(\sum h^4)^2}{(\sum h^4)^{3/2}/S+\sum h^6/6} .
\]
Write \(z=\mathbf E_\mu(u/L),\ \rho=m^2/4,\ s_0=\sqrt{6/11},\ s=s_0/\sqrt{1+\rho},\
 a=s_0\rho,\ k=2m/3\). Jensen and the fourth-power reserve give
\[
 c\sqrt R/S\le s_0/\sqrt{1+\rho z^2}\le s+a(1-z).
\]
As \(a<k\), we obtain \(E(f)/(cR)\ge1/(s+k)\).

Relabel so \(v=\mathbf E_\mu\ell_+^2=(1+\alpha)/2,\ l=1-v\), and put
\[
 t=\mathbf E_\mu\ell_+^2\ell_-^2\in[0,vl],\qquad
 p=v-t=\mathbf E_\mu\ell_+^4,\quad q=l-t=\mathbf E_\mu\ell_-^4 .
\]
In particular \(J/R\le\sqrt{vp}+\sqrt{lq}\) by Cauchy. For the sixth powers let \(w_s=\mathbf E_\mu\ell_s^6,\ w_s'=\mathbf E_\mu(u\ell_s^6/L)\). We have
\[
 w_++w_-=1-3t,\qquad w_+\ge p_0=p^2/v,\qquad
 w_-\le q_0=1-3t-p_0=q-t^2/v,\qquad
 \sum_s (w_s-w_s')\ge(1-z)/4.
\]
Use Cauchy on the second inequality and pointwise \(\ell_+^6+\ell_-^6\ge1/4\) on the last one.

For arbitrary \(0<\lambda_+\le\lambda_-\) the scalar Green estimate and \(x^2/y\ge2\lambda x-\lambda^2 y\) imply
\[
 \frac{\sum_s E(f_s)}{cR}
 \ge 2(\lambda_+p+\lambda_-q)-(s+a(1-z))D
    -k(\lambda_+^2w'_++\lambda_-^2 w'_-),
 \qquad D=\lambda_+^2p^{3/2}+\lambda_-^2q^{3/2}.
\]
If \(k\lambda_+^2/4>aD\), the last lower bound is at least
\[
             G=2(\lambda_+p+\lambda_-q)-sD
                    -k(\lambda_+^2 p_0+\lambda_-^2 q_0).
\]
This removes the peak moment z without assuming the two sector distributions have identical sixth-power loss. It remains to check
\[
 \tfrac14\big(1/(s+k)+3G\big)>j(\sqrt{vp}+\sqrt{lq}).
\]
The attached code bisects the entire closed rectangle in \((\alpha,t/(vl))\), alternating coordinates. At each center try reciprocal denominators \(1/(s\sqrt p+k p_0/p),\ 1/(s\sqrt q+k q_0/q)\) if ordered, else their common replacement from the pooled linear and quadratic coefficients. These are positive since \(p,q>0,\ p_0,q_0\ge0\). Each chosen pair is tested on its entire cell by 125-bit Arb interval arithmetic. The numbers of terminal rectangles in order are 18731, 18126, 17868, 38879, 7315, 16037, 4654, 4362, 5456, 3715. The maximum depth is 29.

## 3. Use with the one-shell identity

Writing the left side of (1) as A, the exact common-weight test of XXV gives the following necessary comparison for finite A,
\[
 \sum_{C,s}\eta_C Y_{s,C}
    -\sum_{C,s}\eta_C S_{s,C}
    +\left[A-\text{both radial terms of XXV (4)}
       -\tfrac12\sum_{C|D,s}\Delta\eta(\Delta r_s-2\Delta H_s/3)\right]
 > 2 c j J .
\]
The edge sum counts each edge once. This holds at every bounded positive regularization, including \(\eta_C=1/(u_C+\epsilon)\). The sector exchange is absent. At finite action with stationarity on the full lattice A is finite by the exterior estimates of XX–XXIII, or one may first keep a finite partial sum in place of A and then pass to a limit. For instance at a nonzero leading multipole one must also account for possible zeros of either sector. A simple uniform argument is \(\sum_s |\Delta f_s|^2\le 2|\Delta f|^2+2\min(u_x,u_y)|\Delta\ell|^2\), with the angular term bounded by a constant times the change in the pair \((u\ell_s)_s\). The latter is summable by the \(O(r^{-5})\) curvature differences following from XX (4) and the corresponding comparison of translated corner arrays. Indeed difference the Green kernels there once more. On \(|y|\le |x|/2\) the zero-sum subtraction costs \(O(|y|r^{-5})\) by the third Green differences. The remaining convolution with \(O(r(y)^{-7})\) costs \(O(r^{-7}\log r)\), including the subtracted kernel. In the exterior gauge, bounded-distance transports add \(O(r^{-7})\). An upper bound on the complete left side remains needed.
