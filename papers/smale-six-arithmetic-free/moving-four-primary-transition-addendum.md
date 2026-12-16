# The small two-pair count transition

**Draft count refinement.** Put \(S=\mu+\nu>0,\ \delta=S^{1/3},\ a=\mu/S,\ b=1-a\), and take primary masses \((1+s,1+s,1-s,1-s)\) with \(0\le s\le\sqrt S\). There is a positive function \(s_*(S,a)\), analytic in \((\delta,a)\) in the sense \(s_*=\delta^2\tau_*(\delta,a)\), such that for sufficiently small \(S\), uniformly over positive light fractions,
\[
\#\mathcal C =
\begin{cases}
4968 & 0\le s<s_*(S,a),\\
4960 & s_*(S,a)\le s\le\sqrt S .
\end{cases}
\qquad
s_*(S,a)=S^{2/3}\left[\frac{35}{24\sqrt2}\,h_0^{-2/3}(a^3+b^3)+O(S^{1/3})\right].
\]
Here \(h_0\) is the square-centre restricted Hessian eigenvalue. Counts are labelled classes modulo direct similarities. This is a continuation of the four-primary chamber candidate, not a general classification of primary perturbations or a Lean proof.

## Factorization at the opposite-vertex square labellings

The two opposite-vertex labellings have the same count and threshold, as swapping labels within either equal mass pair identifies their equations bijectively without identifying their labelled solutions. In axes through the primary vertices, both axis reflections preserve each primary mass class. The full equations respect these reflections, composed as needed with primary label swaps. The centre, heavy and radial implicit solutions are unique and equivariant. For the heavy reduction one may use the reference-square slice \(\sum_i(q_i-P_i)\cdot JP_i=0\), preserved by rotations and by the reflection-label operations (the displayed expression changes sign under reflection, preserving its zero set). The reduced tangential function is therefore odd under \(\theta\mapsto-\theta\) and periodic under \(\theta\mapsto\theta+\pi\), with no assumption that the two light masses are equal.

Write \(s=\delta^2\tau\) and initially keep \(\tau\) bounded. Divide the angular equation by \(\delta^2\); its Taylor expansion extends analytically at \(\delta=0\), since the anisotropy has factor \(s\) and the symmetric square has no cubic on-site term. The analytic tangential function factors as
\[
 \sin(2\theta)G(\cos(2\theta);\delta,a,\tau).
\]
For completeness, the quotient by \(\sin(2\theta)\) is analytic at its simple zeros since the numerator vanishes there by the two reflections. The quotient is invariant under the reflections and half-turn, so it defines an analytic function of \(\cos(2\theta)\) in the interior. At either endpoint the quotient is even in the local angle about the corresponding axis; its analytic power series is a function of the squared local angle, which is an analytic function of the deviation of \(\cos(2\theta)\) from that endpoint. These local representations patch on the closed interval, with the mass parameters retained. In particular the limiting expansion for \(G\) and its first spatial derivative is uniform on that interval and on compact \(\tau\) sets, including endpoint light fractions.

The rhombus first-order coefficient \(24\sqrt2\) for the Hessian diagonal difference and the square quartic \(35/16\) from the preceding addenda give, with \(r_0=h_0^{-1/3}\),
\[
 G(u;0,a,\tau)=-12\sqrt2\,r_0\tau-\frac{35}{2}r_0^3(a^3+b^3)u .
\]
Hence \(G\) is strictly decreasing in \(u\) for all sufficiently small parameters in this chart, uniformly since \(a^3+b^3\ge1/4\). \(G(1)\) is strictly negative for \(\tau\ge0\), while \(G(-1)\) decreases strictly in \(\tau\) on any fixed bounded interval containing all limiting thresholds. The implicit function theorem at the unique zero of \(G(-1)\) gives a unique \(\tau_*(\delta,a)>0\), analytic also at \(a=0,1\) as a parameterization of the limiting charts, with the displayed leading term. For \(\tau<\tau_*\) exactly one root of \(G\) is interior and yields four distinct extra angles in a full turn, besides the four axis angles. At equality its angles coincide with already counted axis angles; above it no interior root remains. The two merged axes have angular multiplicity three, by the simple spatial derivative of \(G\) and the quadratic contact of the cosine with the endpoint. These multiplicities do not increase the count.

## Uniformity and total count

For sequences with \(s/\delta^2\to\infty\) and \(s\le\delta^{3/2}\), the second harmonic dominates in the opposite-vertex charts, with four simple zeros by the preceding moving-primary expansion. For bounded \(s/\delta^2\) the factorization just proved handles every subsequence; compactness of the closed light fraction interval makes the count uniform for sufficiently small \(S\). In the four adjacent-vertex labellings the even mass parity gives \(A=O(s^2)\) and \(B=O(s)\); both lower-harmonic terms are \(o(\delta^2)\) throughout \(0\le s\le\delta^{3/2}\). These charts retain eight simple roots. The non-square and nonscalar charts do not change counts. This gives the two stated totals, including equality at the transition. The exact replay checks the leading coefficients and the threshold identity, not the analytic continuation.
