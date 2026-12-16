# An asymmetric splitting of the 4+2 count transition

**Draft local count refinement.** Fix a light fraction \(a\in(0,1)\setminus\{1/2\}\) and a nonzero constant \(\kappa\) with \(|\kappa|/2<T(a)\), where \(T(a)\) is the leading two-pair threshold in the contrast addendum. Put \(S=\mu+\nu,\ \delta=S^{1/3}\), and take the four primary masses
\[
 (1+p+u,\,1+p-u,\,1-p,\,1-p),\qquad u=\kappa\delta^2 .
\]
Near the two-pair threshold \(p_*(S,a)\) of the previous addendum, there is a displaced transition
\[
 p_{\rm fold}(S,a,\kappa)=p_*(S,a)+S^{8/9}\bigl(\tau_0+O(S^{1/9})\bigr),\qquad \tau_0<0 .
\]
In a fixed sufficiently small neighbourhood of \(\tau_0\) for the rescaled difference \((p-p_*)/S^{8/9}\), the counts just below, at, and just above this transition are **4968, 4964, and 4960**, respectively. The count at the fold is of distinct labelled direct-similarity classes. This is a local asymmetric perturbation of the known transition, not a classification of all nearby masses. No Lean proof or independent review is claimed.

## Odd coefficient from the four-primary response

Use an opposite-pair label arrangement with the unequal pair horizontal. At \(p=u=0\) take unit-radius square vertices and normalize \(\lambda_0=1/4+1/\sqrt2\). For the variation in \(u\), reflection across the horizontal axis and the half-turn taking \(u\) to \(-u\) show that the horizontal positions have common first horizontal displacement \(A\), the vertical positions common displacement \(B\), and the vertical displacement derivatives vanish. The centre-of-mass constraint gives \(A+B=-1\). Differentiating the horizontal force at the right primary gives
\[
 \lambda_0 A=-1/4-(A-B)/(2\sqrt2),
 \qquad A=-\frac{1+\sqrt2}{1+4\sqrt2}.
\]
The continued restricted centre has first derivative \(c=6A/h_0\) in the horizontal direction, where \(h_0=\lambda_0+2\): at the reference origin the derivative of its force is \(2-4A+2B=-6A\).

Expand the primary potential about that continued test centre. For a unit vector \(P\), its cubic coefficient is \((5/2)(P\cdot x)^3-(3/2)(P\cdot x)|x|^2\). A radial change multiplies this homogeneous coefficient by the inverse fourth power of the radius. In the derivative with respect to \(u\), the horizontal mass split contributes \(-3\) to the coefficient of \(xy^2\); the horizontal radial shifts add \(12(A-c)\), and the shared shifts of the vertical primaries add \(12(B-c)\). Thus the \(xy^2\) coefficient in the differentiated cubic is
\[
 b_3=-15-24c=\frac{7488\sqrt2-4569}{2263}>0 .
\]
In the normalized angular force at \(\theta=\pi/2\) this gives the nonzero bias \(\delta E\), with
\[
 E=-\kappa(2a-1)r_0^2 b_3,\qquad r_0=h_0^{-1/3}.
\]
Indeed the tangential derivative of the differentiated cubic at the upper vertical axis is \(-b_3\), and the pair difference contributes \(\delta(a-b)\) times its cubic-potential gradient. The primary Hessian is even in \(u\) by the half-turn, so its change at \(u=\kappa\delta^2\) is \(O(\delta^4)\) and is too small to add another order-\(\delta\) term in the normalized angular force. The horizontal reflection remains exact and pairs the upper and lower axis neighbourhoods.

## Scaled fold and its count

Put \(W=a^3+(1-a)^3,\ A_2=12\sqrt2\,r_0,\ C_4=(35/4)r_0^3W\). At the symmetric transition the limiting normalized angular force is \(-A_2(p/\delta^2)\sin2\theta-C_4\sin4\theta\), with threshold \(p/\delta^2=2C_4/A_2\). The cubic coefficient about \(\theta=\pi/2\) there is \(g=8C_4>0\). Let \(\eta=\delta^{1/3}\) and put
\[
 \theta=\pi/2+\eta y,\qquad p=p_*(S,a)+\eta^8 T .
\]
The exact normalized angular equation further divided by \(\eta^3\) has analytic central equation
\[
 g y^3+2A_2 T y+E=0.
\]
The symmetric critical force has exactly zero constant, linear and quadratic terms at the upper axis before adding the detuning; the detuning in \(p/\delta^2\) is \(\eta^2T\), and the odd perturbation contributes \(\eta^3E\). All divisions therefore extend by the same analytic centre and radial charts and Taylor subtraction. For bounded \(T\), any root converging to the upper axis has \(\theta-\pi/2=O(\eta)\): the cubic coefficient stays away from zero, and the detuning and bias give bounds \(O(\eta^2|\theta-\pi/2|+\eta^3)\), with the higher-order terms absorbed in a fixed small angle interval. So the scaled equation includes all nearby roots.

The central cubic has a double root \(y_0=(E/(2g))^{1/3}\ne0\) at
\[
 \tau_0=-\frac{3g}{2A_2}\,y_0^2 .
\]
At that pair \((y_0,\tau_0)\), the derivative in \(T\) is \(2A_2 y_0\ne0\), and the second derivative in \(y\) is \(6g y_0\ne0\). Thus the equation and its \(y\) derivative have a unique analytic fold continuation in \(\eta\), while the third root stays simple. In a sufficiently small fixed \(T\) interval containing \(\tau_0\), there are three, two, and one distinct roots per affected axis, respectively below, at, and above the fold. This follows by the local quadratic fold normal form and the simple third root; the scaled bound just proved excludes any additional roots from the same axis neighbourhood. Reflection puts the other affected axis at exactly the same fold, and swapping the identical vertical pair gives the same fold in the other opposite-pair labelling. The two remaining axis roots in each such chart stay simple.

The other two opposite-pair contrast values are \(\pm u/2\). Their normalized absolute value \(|\kappa|/2\) is strictly below threshold, so their four corresponding square labellings retain eight angular roots by the contrast addendum. No other light allocation changes. Across the asymmetric fold the four affected local clusters each lose two roots; at equality each loses one because two coalesce. This gives the stated intermediate boundary count. The scale \(p-p_*=\eta^8 T=S^{8/9}T\) and analytic fold continuation give the claimed error. The exact symbolic check verifies the primary response and the local cubic constants, not the analytic reduction or its global count.
