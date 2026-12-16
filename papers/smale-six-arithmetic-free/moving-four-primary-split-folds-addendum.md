# Splitting the two asymmetric folds

**Draft local count refinement.** Fix \(a\in(0,1)\setminus\{\tfrac12\}\), let \(S=\mu+\nu,\ \delta=S^{1/3}\), and take
\[
 (1+p+u,\ 1+p-u,\ 1-p+v,\ 1-p-v),\qquad
 u=\kappa_x\delta^2,\quad v=\kappa_y\delta^2
\]
with both constants nonzero and \(|\kappa_x\pm\kappa_y|/2<T(a)\), where \(T(a)\) is the contrast threshold. In the same \(S^{8/9}\)-scale window as the asymmetric-fold addendum, the two folds are now distinct. Their separation is \(c_*S+O(S^{10/9})\) with \(c_*>0\) given below. Across this window the labelled configuration counts are
\[
 4968,\qquad 4966,\qquad 4964,\qquad 4962,\qquad 4960 ,
\]
where the second and fourth numbers are on the first and second fold surfaces, not open regions. This counts distinct labelled direct-similarity classes and is not a theorem about arbitrary primary perturbations. No independent review or Lean proof is claimed.

## The second odd coefficient

Retain the square axes in which the higher mean-mass pair is horizontal. With the notation of the asymmetric-fold addendum, the derivative of the primary cubic potential under the horizontal odd mass split is
\[
 A_3 x^3+B_3xy^2,\qquad
 A_3=2-8(A-c)-3(B-c),\quad B_3=-15-24c.
\]
Here \(A=-(1+\sqrt2)/(1+4\sqrt2)\), \(B=-1-A\), and \(c=6A/h_0\). The formula for \(A_3\) follows by the same unit-primary expansion as \(B_3\): the horizontal pair differences give \(2-8(A-c)\) times the reference horizontal cubic, while the vertical shift contributes \(-3(B-c)x^3+12(B-c)xy^2\). By a quarter-turn, the vertical odd mass split gives \(A_3y^3+B_3yx^2\). Its angular derivative near the upper vertical axis, at angle \(\pi/2+x_{\rm ang}\), has linear coefficient
\[
 L_3=2B_3-3A_3=-45+15A-81c>0.
\]
An exact enclosing check using rational bounds for \(\sqrt2\) gives \(9<L_3<10\). The horizontal odd cubic has derivative \(-B_3+O(x_{\rm ang}^2)\) on that same axis, whereas the vertical odd cubic has derivative \(L_3x_{\rm ang}+O(x_{\rm ang}^3)\).

## Two distinct folds

Use \(r_0=h_0^{-1/3},\ A_2=12\sqrt2\,r_0,\ g=70r_0^3(a^3+(1-a)^3)\), and put \(\eta=\delta^{1/3}\), \(p=p_*(S,a)+\eta^8T\). At the upper axis write \(\theta=\pi/2+\eta y\). For the lower axis use the reflection of this coordinate across the horizontal axis. Reflection conjugates the actual mass pattern to the one with \(\kappa_y\) negated, since the two vertical labels exchange, and leaves \(\kappa_x\) unchanged. Thus the normalized upper and lower angular equations have respective expansions
\[
 g y^3+2A_2 T y+E\ \pm\ \eta F y+O(\eta^2),\qquad
 E=-\kappa_x(2a-1)r_0^2B_3,\qquad
 F=\kappa_y(2a-1)r_0^2L_3 .
\]
The expansion is analytic with the same centre and radial elimination and rescaling as in the preceding asymmetric-fold argument. To check the order needed here, the symmetric force is odd about the axis; at its exact threshold the linear term is zero. The detuning gives the displayed linear term and its higher odd terms contribute \(O(\eta^2)\) after normalization. The horizontal odd cubic gives the constant bias and no term linear in the local angle; the vertical odd cubic gives the displayed linear perturbation and no bias. The primary trace-free Hessian has no first derivative in either odd direction at the symmetric primary vector: the simultaneous half-turn reverses both odd splits and conjugates the Hessian by \(-I\). Its remaining change is therefore \(O(\delta^4)\), too small at this order. Higher potential terms and the solved heavy and centre corrections are analytic; their odd-variation terms have the same or higher order as in the resolved asymmetric calculation. In particular neither produces a second order-\(\eta\) term: the first odd term before division by \(\delta^2\) has factor \(\delta\) times the odd mass deviation, and the remaining odd terms have at least one additional factor of \(\delta\), \(p\), or an odd deviation. This leaves precisely the angular-linear expression above.

The reference double zero is \(y_0=(E/(2g))^{1/3}\ne0,\ T_0=-3g y_0^2/(2A_2)\). The two equations consisting of the angular residual and its \(y\)-derivative solve analytically for the double root and its parameter. Differentiating the residual in \(\eta\), its \(y\)-derivative vanishes at the fold, so
\[
 T_\pm(\eta)=T_0\mp\eta F/(2A_2)+O(\eta^2).
\]
Since \(F\ne0\), the two folds are distinct, and in the original primary contrast coordinate their separation is
\[
 |p_+-p_-|=(|F|/A_2)S+O(S^{10/9}).
\]
The previous localization bound \(|\theta-\theta_{\rm axis}|=O(\eta)\) applies unchanged, ruling out additional solutions on larger angular scales. Each fold has the ordinary local count three, two, one including the persisting simple root.

Reflection of the whole physical configuration, **without relabelling**, gives a bijection between the two opposite-pair square charts even though the vertical masses now differ. Thus each of the two fold thresholds changes the count by four across it and by two at it. The four other square labellings have contrasts \((u+v)/2\) or \((u-v)/2\) up to sign, strictly subcritical by hypothesis, and make no additional transitions. The resulting totals are the five stated numbers.
