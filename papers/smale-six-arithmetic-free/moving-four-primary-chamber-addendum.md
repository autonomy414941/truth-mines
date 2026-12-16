# Moving four-primary masses: a uniform chamber and a count transition

**Separate Draft continuation result.** There are a neighbourhood \(U\) of \((1,1,1,1)\) and an \(\varepsilon>0\) such that for every fixed primary vector in \(U\), the planar six-body configurations with two positive light masses of total mass \(S<\varepsilon\) form a finite labelled direct-similarity fibre. This is uniform in the light ratio and in the primary vector, but does not assert a constant count on \(U\). In fact on
\[
 (1+s,1+s,1-s,1-s,\mu,\nu),\qquad s=\sqrt{S},\quad S=\mu+\nu,
\]
the count is **4960** for all sufficiently small positive \(S\), rather than the **4968** of the four-equal-primary family. Reflections and label exchanges are not quotient operations. This argument uses the exact four-equal-primary certificate in the preceding addendum. It has not been Lean-verified or independently reviewed.

## The one moving scalar site

The primary slice and each massless restricted site continue analytically from the finitely many four-equal-primary limiting sites. The two-site and simple-Hessian pair charts of the preceding addendum remain regular, including either vanishing light fraction. Any sequence of additional or nonisolated points with primaries tending to equality and light masses tending to zero must use one of the reference configurations and its restricted sites, by the same compactness argument. Thus only the continuation of the scalar square-centre site requires a new argument.

Use Cartesian coordinates based at this continued primary restricted site. Write the reduced primary field there
\[
 F_\sigma(x)= (h I+A)x+\tfrac12 B[x,x]+\tfrac16 C[x,x,x]+O(|x|^4),
\]
where \(h\to h_0=\lambda_{\rm sq}+2>0\), \(A\) is real symmetric trace-free, and \(B,C\) are symmetric derivatives of the potential, with \(A,B\to0\). The primary mass displacement is \(\sigma\). Let \(\delta=S^{1/3}\) and \(a=\mu/S,\ b=1-a\); put the light positions at \(c-b\delta Y,c+a\delta Y\). All physical pairs tending to this site have \(|Y|\) bounded above and below: the relative difference forces the limiting inverse-cube coefficient to be the strictly positive \(h_0\). After solving the heavy slice, its motion caused by light masses contributes an analytic common-field correction \(O(\delta^3)\), also in the observation derivative, uniformly for both endpoint weights.

The weighted mean solves analytically for \(c=O(\delta^2\|B\|+\delta^3)\): the weighted linear displacement is exactly zero, and the first remaining Taylor terms have those factors. Divide the relative equation by \(\delta\). Its mutual part is \(-Y/|Y|^3\). The exterior part up to the relevant order is
\[
 (h I+A)Y+\tfrac12\delta(a-b)B[Y,Y]+
 \tfrac16\delta^2(a^3+b^3)C_0[Y,Y,Y]+o(\delta^2).
\]
Indeed the off-centre correction begins with \(B[c,Y]\), which is \(O(\delta^2\|B\|^2+\delta^3\|B\|)\). The heavy-field correction in the divided difference remains \(O(\delta^3)\). The cubic tensor tends to \(C_0\) as \(\sigma\to0\). All estimates can be differentiated in the angle on a fixed annular neighbourhood of \(|Y|=h_0^{-1/3}\): the analytic Taylor remainders and centre solve are uniform on the compact circle and the closed mass-fraction interval.

Set \(Y=r e_\theta\), with \(e_\theta=(\cos\theta,\sin\theta)\), and solve the radial equation analytically over the entire circle, locally patching the unique solutions from the nonzero radial derivative \(3h_0\). Then \(r=h^{-1/3}+O(D)\), with
\[
 D=\|A\|+\delta|a-b|\|B\|+\delta^2.
\]
To leading order, the tangential equation is the sum of these three terms, with \(r=h^{-1/3}\) in their coefficients:
\[
 r\,e_\theta^\perp\cdot A e_\theta,\qquad
 \tfrac12\delta(a-b)r^2 e_\theta^\perp\cdot B[e_\theta,e_\theta],\qquad
 -\tfrac{35}{4}\delta^2(a^3+b^3)r^3\sin4\theta .
\]
The remainder is \(o(D)\), also in the first angular derivative. The first term lies in the second-harmonic space, and its norm controls \(\|A\|\). The second lies in the first and third harmonics. Its norm controls \(\delta|a-b|\|B\|\), since a symmetric homogeneous cubic whose angular derivative vanishes on the circle is identically zero (it is odd, whereas a constant on the circle is even). The last term is strictly in the fourth harmonic and its amplitude controls \(\delta^2\), since \(a^3+b^3\ge1/4\). The three spaces are orthogonal. Thus the analytic full angular function cannot be identically zero for all sufficiently small \(\sigma,\delta\), without any comparison of their rates. Its real zeros on the compact circle are finite. Together with the other charts and the subsequence exclusion this proves the uniform finite-fibre candidate.

## A chamber with 4960 configurations

Along the stated two-pair mass pattern the six reference square labellings split as two with equal masses on opposite vertices, and four with equal masses on adjacent vertices. For an opposite-vertex labelling the primary continuation is the rhombus of masses \(1+s\) on the horizontal pair \((\pm u,0)\) and \(1-s\) on the vertical pair \((0,\pm1)\). Equating the two primary accelerations per unit radius gives
\[
 0=\frac{1+s}{4u^3}-\frac{1-s}{4}
       -\frac{4s}{(1+u^2)^{3/2}} .
\]
It follows that \(u'(0)=\tfrac43(\tfrac12-\sqrt2)\). At its centre the restricted Hessian diagonal difference equals \(6((1+s)/u^3-(1-s))\), so its first derivative is \(24\sqrt2\ne0\). Rescaling to the fixed reference acceleration only multiplies the Hessian by a factor tending to one and does not change this first trace-free coefficient. Hence the second harmonic dominates when \(\delta^2\ll s\ll\delta\), in particular when \(s=\delta^{3/2}\). There are exactly four simple angular zeros after perturbation, by \(C^1\)-convergence of the normalized angular equation to a nonzero second harmonic.

In an adjacent-vertex labelling the half-turn sends the heavy sign pattern \(s\) to \(-s\). Choose the primary slice via \(\sum_i(q_i-P_i)\cdot JP_i=0\) with \(P_i\) the reference square. It is invariant under the simultaneous half-turn and corresponding primary permutation. The primary and restricted-site continuations are unique in that slice; their Hessians therefore satisfy \(H(-s)=(-I)H(s)(-I)=H(s)\). Thus \(A=O(s^2)\), while \(B=O(s)\). Both perturbative harmonics are \(o(\delta^2)\) if \(s\ll\delta\). The fourth harmonic dominates, giving exactly eight simple angular zeros including either endpoint of the light ratio. All other counts from the four-equal-primary addendum persist by their regular implicit charts. Exactly two of the labelled square branches lose four local configurations, so the total is \(4968-2\cdot4=4960\). The same argument works uniformly for \(s/\sqrt S\) in any fixed compact subinterval of \((0,\infty)\).

In particular this local count cannot be constant over the entire moving-primary chamber. The boundary where the second and fourth harmonics compete is not classified here; the finite-fibre argument does not require a simple crossing there.
