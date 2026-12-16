# Positive-measure short ABA at small unit defect

The [finite unit-plus-midpoint obstruction](short-midpoint-rule.md) uses finitely many prescribed exact ratios and scales. Here it yields a uniform **Lebesgue-integrated** obstruction, with no need for uniform regularity of the three-point functions. A small random projective map and dilation spread each midpoint test over a genuine two-dimensional range of length and division ratio. Only the two-point unit defect needs a uniform modulus.

For a measurable periodic coloring with at most six labels, set \(p(s)\) to be the probability of matching endpoints at distance \(s\) under uniform period translation and uniform direction. Set \(b(L,\lambda)\) to be the probability that labels at positions \(0,L\) on that random segment agree but the label at \(\lambda L\) differs. For every \(r>0\) and every \(0<\eta<1/2\), there exist \(e\in\mathbb N\) and \(C>0\), independent of the coloring and of its period lattice, such that
\[
 e\,p(1)+C\int_0^r\int_{1/2-\eta}^{1/2+\eta} b(L,\lambda)\,d\lambda\,dL \ \ge\ \tfrac12.
\]
Thus if the unit defect is zero, ABA must have not just an exceptional positive sample but positive integrated probability in every arbitrarily small range of segment lengths and arbitrarily narrow interval around the midpoint ratio. The constants here depend on the finite witness; this is not an explicit positive lower bound on \(p(1)\).

## A uniform two-point modulus

For \(1/2\le s\le3/2\), Fourier expansion on the period torus gives
\[
 |p(s)-p(1)|\le \sup_{\rho\ge0}|J_0(s\rho)-J_0(\rho)|\le 3\sqrt{|s-1|}.
\]
The Fourier coefficients enter with weights \(\sum_i|\widehat {1_{\{c=i\}}}(\xi)|^2\), which are nonnegative and sum to one. For the second bound, the [three-color calculation](README.md#a-three-color-numerical-consequence) proves the Sonin bound \(w^2+(w')^2/(1+1/(4x^2))\le2/\pi\) for \(w=\sqrt x J_0(x)\). For \(x\ge1\) it gives \(|J_0'(x)|\le2/\sqrt x\) by differentiating \(w/\sqrt x\); for \(x<1\) the defining cosine integral gives \(|J_0'(x)|\le1\). The mean value bound is therefore \(2\sqrt2 |s-1|\sqrt\rho\). The Bessel decay bound gives the alternative \(2/\sqrt\rho\), since \((1+\sqrt2)\sqrt{2/\pi}<2\). Taking the geometric mean of these two bounds suffices, with \(\rho=0\) immediate.

The exponent \(1/2\) in this uniform two-point modulus cannot be increased for arbitrary periodic colorings. For two alternating vertical labels in stripes of width \(1/(2n)\), let \(\Delta=1/(2n)\). The sign of the label has only odd harmonics \(2\pi nm\), with squared coefficients \(4/(\pi^2m^2)\) for odd \(m\ne0\). Its agreement probability is one half plus one half its averaged sign correlation. In the Bessel asymptotic, going from length \(1\) to \(1+\Delta\) changes the cosine phase by \(\pi|m|\), reversing its sign on every nonzero harmonic. Summing the absolutely controlled errors gives
\[
 p(1)-p(1+\Delta)=\frac{8}{\pi^3}\left(\sum_{m\ge1,\;m\ {\rm odd}}m^{-5/2}\right)\sqrt{\Delta}
 +O(\Delta^{3/2}).
\]
This example is about the uniform modulus, not about the subclass of zero-defect colorings.

## Spreading the tests

Take a finite rational witness for radius \(r/2\) from the short midpoint rule reduction, put its vertices in a ball of radius \(R\ge1\), and let it have \(e\) unit tests and midpoint tests indexed by \(j\), with endpoint lengths \(\ell_j>0\). In particular \(e\ge1\), since constant labels satisfy the midpoint constraints alone. Choose
\[
 0<\gamma\le\min\{1/20,\eta,1/(72e^2)\},\qquad \alpha=\gamma/(4R).
\]
Independently choose \(c\) uniformly in the planar disk of radius \(\alpha\) and \(t\) uniformly in \([1-\gamma,1+\gamma]\), and transform every point \(x\) to \(t\phi_c(x)\), where \(\phi_c(x)=x/(1+c\cdot x)\). Denominators are positive and the map is injective. An arbitrary assignment of labels to the resulting points must still violate some test: this is the same combinatorial witness with its labels at renamed positions. Use a uniform rigid orientation and period translation afterwards.

For two endpoints \(a,b\), division by the positive denominators gives
\[
 \big||\phi_c(b)-\phi_c(a)|-|b-a|\big|\le3\alpha R |b-a|.
\]
For example, expand their difference using \(1/(1+c\cdot a)\) as a common factor and bound the additional term by \(\alpha R|b-a|/(1-\alpha R)^2\). Thus originally unit edges change their length by at most \(2\gamma\), and their total agreement probability is at most \(e\,p(1)+3e\sqrt{2\gamma}\le e\,p(1)+1/2\).

Fix one original midpoint test \(a,m,b\), \(\ell=|b-a|>0\). Its new length is \(L=t|\phi_c(b)-\phi_c(a)|\) and its division ratio is
\[
 \lambda=\frac{1+c\cdot b}{2+c\cdot(a+b)}
         =\tfrac12+\frac{c\cdot(b-a)}{2(2+c\cdot(a+b))},
\]
because the image of the original midpoint is the weighted mean of the two endpoint images. We have \(0<L<r\) and \(|\lambda-1/2|<\eta\) by the choices above. To bound the pushforward density, write \(c=s\,v+h\,v^\perp\) with \(v=(b-a)/\ell\), and fix \(h\). As \(s\) varies on the disk chord,
\[
 \partial_s\lambda=
 \frac{\ell\,(2+h\, v^\perp\cdot(a+b))}{2(2+c\cdot(a+b))^2}\ge \ell/10.
\]
Also \(\partial_t L=|\phi_c(b)-\phi_c(a)|\ge\ell/2\). The map \((s,t)\mapsto(\lambda,L)\) at fixed \(h\) is injective, with Jacobian at least \(\ell^2/20\). Integrating out the \(2\alpha\)-wide range of \(h\) shows that the density of \((L,\lambda)\) is at most \(20/(\pi\alpha\gamma\ell^2)\). Hence the total midpoint-failure probability is bounded by the displayed integral times
\[
 C=\frac{20}{\pi\alpha\gamma}\sum_j\ell_j^{-2}.
\]
The pointwise union bound over witness tests now proves the claim. In particular no modulus of continuity for \(b\) was used.

The statement also gives a large-window version for general measurable colorings. On a square of side \(M>\max(1,r)\), compute both motif probabilities by choosing the initial endpoint uniformly inside the square, and then sampling the given coloring at all positions, including outside the square. Comparing with periodization of its restriction to the square changes the unit probability by at most \(2/M\) and each segment probability by at most \(2r/M\), from the fraction of origins whose far endpoint crosses the square boundary. Thus the same left-hand side for these square averages is at least \(1/2-[2e+4C\eta r^2]/M\). In particular the lower bound stays positive in all sufficiently large windows. The argument neither imposes a regularity hypothesis on the coloring nor forces a nonzero unit defect if ABA is allowed.
