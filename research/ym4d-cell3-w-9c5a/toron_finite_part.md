# The ordinary torus finite part, uniformly in the terminal metric

31 December 2026, w-9c5a. This refines [the uniform SU(2) toron integral](uniform_torons.md), denoted T below. It uses only the finite-dimensional hypotheses in T, with a power bound on its good-field error. The refinement permits a derivative test for the sign of physical step scaling. It also separates the cutoff profile of the flat metric from a shape-dependent continuum number.

## 1. More precise estimates

Use T's notation. Require its uniform \(o(1)\) in the good-domain exponent to be \(O(B^{-1/2+o(1)})\); a fixed positive power better than \(1/16\) suffices. The assumptions \(p^4\log B=o(W^2)\) and \(P_i\asymp p\) remain. Put
\[
 \mathcal W_P=v_G^{-3V}(2\pi/z)^{9V/2},\quad A_*=\frac{\pi^4}{(2\pi)^{9/2}},
 \qquad \mathcal H_P(\phi)=\sum_{{\rm grid}_\phi}\log D_H(k).
\]
Let \(A=\operatorname{diag}(P_i/p)\), \(a=\det A\). For \(\theta\in(\mathbb R/2\pi\mathbb Z)^4\), take \(\delta_i\) the representative of \(\theta_i\) modulo \(\pi\) nearest zero, and set
\[
 R_P(\theta)=\sqrt V\left(\sum_i\delta_i^2/P_i^2\right)^{1/2}
             =p S_A(\theta),\qquad S_A(\theta)=\sqrt a\,|A^{-1}\delta|.
\]
Away from the sixteen central tuples define
\[
 F_P(\theta)=\frac{2}{\pi^2 V}
     \left(\frac{\det'\Delta_0}{\det\Delta_{2\theta}}\right)^2
                         \exp(\mathcal H_P(0)-\mathcal H_P(2\theta)).
\]
Use ordinary Lebesgue measure in these angles. Let \(J_0\) be the finite part of T (11) in the Euclidean ball convention:
\[
             J_0=\lim_{R\to\infty}
                       \left[\mathcal J(R)-\tfrac{\pi^6}2\log R\right].
\]
Then
\[
 C_P=\frac{8J_0}{\pi^6}-\log V+
       \lim_{\rho\downarrow0}\left[
                  \int_{R_P>\rho} F_P(\theta)d^4\theta+4\log\rho\right]    \tag{1}
\]
is well defined and bounded uniformly. It depends on \(P,H\), including their ancestry if applicable. The assertion is
\[
 \begin{split}
 I_+&=\mathcal W_P e^{-3\mathcal H_P(0)/2}
       \frac{A_* V^{3/2} z^{3/2}}{(\det'\Delta_0)^3}
                   [\log z+C_P+O(B^{-1/16+o(1)})],\\
 I_-&=\mathcal W_P e^{-\sum_{\phi\in\Phi}\mathcal H_P(\phi)/2}
       \frac{2}{\prod_{\phi\in\Phi}\det\Delta_\phi}
                   [1+O(B^{-1/16+o(1)})] .                              \tag{2}
 \end{split}
\]
The exact mesh factors must be retained for the stated rate. There is a number \(C(A)\) depending only on aspect with \(C_P=C(A)+O(1/p)\). The estimate of \(C_P\) is separate from the much smaller error in (2). All assertions are uniform under the stated bounds on ellipticity, aspect and exponential row constants.

## 2. The phase singularity

Here is one proof of the determinant estimates with enough control **at** the three massless phases. Use the \(2\pi\)-torus Fourier convention of T. For nonzero integer \(x\),
\[
           \widehat{\log\Delta}(x)=-\frac{1}{\pi^2 |x|^4}+O(|x|^{-6}).
\]
Indeed a smooth cutoff of \(\log |k|^2\) at the origin has Euclidean bi-Laplacian \(-16\pi^2\delta_0\) plus a smooth remainder, from \(\Delta_{\mathbb R^4}\log |k|^2=4/|k|^2\) and the flux of the fundamental solution. The normalized Fourier multiplier yields exactly the displayed coefficient. The difference from \(\log\Delta\) has derivatives \(O(|k|^{2-j})\) of order \(j\) near zero. Apply the annulus estimate of T Section 2 with seven integrations by parts.

Let \(G_A\) be the mean-zero distribution in the four torus phases with Fourier coefficients
\[
               \widehat G_A(n)=-\frac{a}{\pi^2 |A n|^4}\quad(n\ne0).
\]
It is smooth away from the trivial phase, and \(G_A(\phi)=\log|A^{-1}\phi|^2+g_A+O(|\phi|^2)\) there at zero with the logarithm removed. To verify this, take a smooth cutoff of the displayed anisotropic logarithm and change variables by \(A\) in the preceding bi-Laplacian calculation. Its nonzero coefficients have exactly the required leading terms and a rapidly decreasing error, uniformly at bounded aspect. The regular part is smooth and even; \(g_A\) is its value at zero. No summation order for a conditionally convergent four-dimensional series is needed.

Finite phase sampling gives
\[
 \begin{split}
 \log\det\Delta_\phi &= Vh_\Delta+G_A(\phi)+R_P^\Delta(\phi)
                                                     &&(\phi\ne0),\\
 \log\det'\Delta_0 &= Vh_\Delta+2\log p+g_A+R_P^\Delta(0),\\
 \|R_P^\Delta\|_{C^1} &\le C p^{-2},\qquad
 \|\mathcal H_P - Vh_H\|_{C^{1/2}}\le C p^{-1}.                       \tag{3}
 \end{split}
\]
For the first line compute the Fourier coefficient in \(\phi\) by joining the finite mesh cells under integration: it is \(V\widehat{\log\Delta}(p A n)\). The remainder coefficients after removing \(G_A\) are \(O(p^{-2}|n|^{-6})\), giving the asserted differentiability. The formula holds first in distributions and then pointwise off the singularity. Let \(\phi\to0\) after subtracting the \(n=0\) mesh logarithm \(\log\Delta((pA)^{-1}\phi)=\log|A^{-1}\phi|^2-2\log p+o(1)\). This proves the second line. The final Hölder estimate follows by the same computation with T (4), whose coefficient bound gives \(C p^{-1}|n|^{-5}\). The extra \(|n|^{1/2}\) is summable against it in dimension four.

In the integral of (1) set
\[
        F_\infty(\theta)=\frac{2}{\pi^2 a}
                                      e^{2(g_A-G_A(2\theta))}.
\]
Equation (3) gives \(F_P=F_\infty[1+O(p^{-1}|\delta|^{1/2})]\) even arbitrarily near the sixteen poles. Near one of them put \(x=\sqrt a A^{-1}\delta\). Then \(d^4x=a\,d^4\theta\), \(|x|=S_A\), and
\[
       F_\infty(\theta)d^4\theta
           =\frac{1+O(|x|^2)}{8\pi^2 |x|^4}\,d^4 x .
\]
Each pole therefore costs \(\tfrac14\,d|x|/|x|\) to leading order. The error \(O(p^{-1}|\delta|^{1/2})\) is integrable against this radial singularity with integral \(O(p^{-1})\). Thus the limit in (1), apart from the independent quartic term, equals
\[
 -\log a+
      \lim_{s\downarrow0}
             \left[\int_{S_A>s}F_\infty(\theta)d^4\theta+4\log s\right]
           +O(1/p).
\]
Here \(4\log p\) cancels \(\log V-\log a\). This proves the uniformity and the formula for \(C(A)\) as soon as the quartic finite part is justified.

For use with a cutoff \(\rho=B^{-1/16}\), the finite-\(p\) error in replacing the **finite part of \(F_P\)** by the integral above \(\rho\) plus \(4\log\rho\) is \(O(p^C\rho)\), for some fixed \(C\). One can check directly at the mesh: \(D_H\) is Lipschitz at zero by the derivative estimate of T, and the other frequencies of the Laplacian are at distance at least \(c/p\) from zero for small \(\delta\). The sums excluding the zero cell therefore vary by \(O(p^C|\delta|)\). The same holds for the subtracted zero-cell logarithm. The ratio after extracting the leading \(1/|x|^4\) is consequently \(1+O(p^C |\delta|)\) when \(p^C|\delta|\ll1\). This argument avoids a fractional power loss from Hölder continuity at the moving cut.

## 3. Central finite part

I use the angular-law idea of the shared note [singular Laplace calculation](singular-laplace-s11-angular-density-and-upper-ray-limits.md). The [matched cone and Faddeev–Popov note](twoloop-marginal-cone-fp-absorption-and-polyhomogeneous-series.md) uses another metric. Here is a check in the convention of T, including the rate:
\[
             \frac8{\pi^6}\mathcal J(T)=4\log T+
                       \gamma_{\rm E}-4+\log 8+O(T^{-4}).               \tag{4}
\]

On the unit sphere for a \(3\times4\) real matrix \(X\), take ordered positive squared singular values \(\lambda_j\). The induced density is proportional to the Vandermonde in \(\lambda\) on \(\sum\lambda=1\). Indeed at the diagonal rectangular representative each pair of rotations gives a two-by-two off-diagonal Jacobian of absolute value \(|\lambda_i-\lambda_j|\). Rotations into the unused column give \(\prod\sqrt{\lambda_i}\), cancelling the factors in changing singular values to their squares. The omitted degeneracies have zero surface measure. The elementary symmetric polynomials have the very same Vandermonde Jacobian, so \(e_2,e_3\) have flat density on their image. For \(w=2e_2\) and \(s=\sqrt{1-3w/2}\) the endpoints for \(27e_3\) are
\[
        \max(0,(1-2s)(1+s)^2),\qquad (1+2s)(1-s)^2.
\]
They follow by moving the constant term in the cubic through its double-root values and imposing nonnegative product. With nonnegative \(e_2\) and sum one, two negative roots and a positive root are impossible. Hence \(p(w)\) is \(240/27\) times the interval length on \([0,2/3]\), by normalization.

Write \(q(w)=p(w)/(15w^2)\), \(q(0)=1\), and \(G(x)=\tfrac12\int_0^x t^2e^{-t}dt\). Radial integration using \(|S^{11}|=\pi^6/60\) gives
\[
        \frac8{\pi^6}\mathcal J(T)=\int_0^{2/3} q(w)G(T^4 w)\,\frac{dw}{w}.
\]
The \(q=1\) term is \(4\log T+\log(2/3)+\gamma_{\rm E}-3/2\) up to exponentially small error, by integration by parts and the gamma derivative at three. In the \(q-1\) term one may replace \(G\) by one with error \(O(T^{-4})\), since \((q-1)/w\) is bounded and \(1-G\) integrable. To evaluate the constant use primitives of \(q|dw|/w\) in the increasing \(s\) direction. In the two intervals cut at \(1/2\) they are respectively
\[
   \frac{4(5s^3-3s)}{3(1-s^2)^2}+2\log\frac{1+s}{1-s},
   \qquad
   \frac{10s+8}{3(1+s)^2}+\log\frac{1+s}{1-s}.
\]
Their difference at the break is \(-4+\log3\). At \(s=1\) add \(\log w\) to the second primitive to obtain \(3/2+\log(8/3)\) in the limit. Thus the angular finite part is \(\log 8-5/2\), proving (4). Rescaling the quartic by \(1/16\) subtracts \(\log16\) from the normalized constant after accounting for the overall power. Mixing these two metrics would change (1).

## 4. Matching by distance, without double counting

The ambient distance from a regular flat connection to the union of the central orbits is exactly \(R_P(\theta)\). In direction \(i\) take the \(V/P_i\) disjoint winding lines. The distance of their respective holonomies to the signs is \(|\delta_i|\), independently of the base frame. The triangle inequality and then Cauchy on each line give the lower bound \(V\delta_i^2/P_i^2\) for the sum of squared edge distances in this direction. Conversely use a nearest sign seam configuration and multiply every link of direction \(i\) by the common-axis exponential of angle \(\delta_i/P_i\). This realizes the indicated holonomies and equality, and the product metric is gauge invariant.

Set \(\rho=B^{-1/16}\), \(R=B^{-1/5}\). Partition the ordinary integral by distance at most \(\rho\) to the central orbits versus larger distance. Discarding all bad fields costs less than any inverse power after normalization, as in T. In the outside good set every nearest flat point lies at distance at most \(B^{-1/4+o(1)}<R\) and has \(R_P>\rho-R\), so is regular with \(h\ge c\rho/p\). T (6) applies with tube Jacobian error \(O(p^8 R/h^2)=O(B^{-3/40+o(1)})\). T (9) gives precision error \(O(pR/h)\), costing \(O(p^5 R/h)\) relatively on integration. For the upper estimate use the full Gaussian. For the lower estimate use all regular points with \(R_P>\rho+R\) and require normal norm at most \(B^{-1/3}\) and maximum linear curl at most \(t/4\). These normal images are injective, outside the central cut by the distance inequality, and good by T. The Gaussian restrictions cost less than any inverse power. In fact the covariance norm is \(O(p^2/(B h^2))\), so the squared threshold in units of this bound is at least \(B^{1/3-1/8-o(1)}\), much larger than the full dimension. Use the exponential moment of a chi-squared variable for the norm. The individual curl variances are \(O(1/B)\) as in T, giving tail \(C V e^{-c W^2}\). The same proof at \(h=1\) gives the twisted estimate in (2).

Combining T (7), (8) and the angular measure, the prefactor of the regular determinant ratio relative to the first line of (2), **before** its square brackets, is
\[
          \frac{\sqrt V}{4\pi}\frac{(2\pi)^{-3/2}}{A_* V^{3/2}}
                    =\frac{2}{\pi^2 V}.
\]
Thus the outside contribution in brackets is \(\int_{R_P>\rho}F_P\,d^4\theta+O(B^{-1/16+o(1)})\). Indeed the annular discrepancy is \(O(R/\rho)\) by Section 2, and the integral itself is \(O(\log B)\), which is an admissible loss on the multiplicative errors.

For the inner good set the central tubes of radius \(\rho\) are disjoint and cover the region by T (6). Their Jacobian error is \(O(p^8\rho)\) and the precision error in T (10) is \(O(p\rho)\). In the transverse integral take all \(y\) for the upper bound. For the lower bound require norm at most \(p^4 W^{1/4}/\sqrt B\), and maximum linear curl at most \(t/4\). The covariance norm is \(O(p^2/B)\), so the threshold squared in these units is at least \(c p^6 W^{1/2}\). This dominates both the dimension and every fixed multiple of \(\log B\), giving a superpolynomially small tail as before. In the constant variables use \(|b|\le\rho\) for the upper bound and \(|b|\le\rho-B^{-1/3}\) for the lower, also imposing \(\max|[b_i,b_j]|/V\le t/4\) in the latter. The restrictions put the normal vector in the inner cut and keep all faces good by the relative commutator and mixed error estimates in T. Comparison to half the exponent discards at most \(O(e^{-c V W^2})\) relatively for the commutator cut, using (4). Changing the precision by \(O(p\rho)\) incurs relative error \(O(p^5\rho)\) for the Gaussian. For the harmonics use (4) directly at the two rescaled endpoints, including the precision change. Both endpoints are \(\rho(z/V)^{1/4}(1+O(p\rho+B^{-1/3}/\rho))\). Hence this contribution in brackets is
\[
 \begin{split}
      \frac8{\pi^6}\mathcal J\bigl(\rho(z/V)^{1/4}\bigr)
               +O(B^{-1/16+o(1)})
        &=\log z-\log V+4\log\rho+\frac{8J_0}{\pi^6}
               +O(B^{-1/16+o(1)}).
 \end{split}
\]
Here the prefactor follows from the central volume in T (7) and the 16 central orbits. The precision and Jacobian errors times \(\log B\) still have the stated exponent. Adding the outside term and using Section 2 now proves (2). In particular the truncation error goes to zero **inside** the square brackets, which is required to keep the constant.

The companion check verifies the angular density, primitives, constants, volume factors, exponents and the obstruction to putting a sharp power rate on the continuum substitution from the mesh bound alone. The analytic tube and spectral estimates are given in the text.
