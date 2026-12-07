# The rank needed to interpolate singular inner functions in \(H^\infty\)

Fix a nonzero finite positive singular measure \(\mu\) on the unit circle. Consider the inner functions
\[
 U_t(z)=\exp\!\left(-t\int_{\mathbb T}\frac{\zeta+z}{\zeta-z}\,d\mu(\zeta)\right),\qquad t\ge0 .
\]
Here \(U_0=1\). How much rank does a linear operator on all of \(H^\infty(\mathbb D)\) need to fix a finite list of these functions if its norm is at most \(1+\eta\)?

For a fixed list of at least two distinct parameters, as \(\eta\downarrow0\) the answer is of order **\(\eta^{-q/2}\)**, where \(q\) is the rational rank of their pairwise differences. This holds for arbitrary complex linear approximants and can be attained up to constants by weak-star continuous ones. The finite-scale theorem below also resolves unequal error tolerances and integer relations with large coefficients. Even the exact minimum rank at a given budget is independent of the choice of \(\mu\).

## Reusable core & next barrier

Nearly attaining the norm on two unimodular characters controls the variance of their ratio under a representing measure. This forces a finite-rank approximant to reproduce many distinct characters with small error. For the converse, push a product of squared tent functions onto the group of frequency differences and take its square root. Its autocorrelations survive collisions of integer sums. A band-limited boundary integral turns this finite vector into an operator on the full Hardy algebra.

The result controls lists from a common singular measure. The corresponding sharp rank law for several unrelated singular measures, and the approximation property for arbitrary compact subsets of \(H^\infty(\mathbb D)\), remain open here.

## A uniform finite-scale theorem

Let \(t_0,\ldots,t_d\) be distinct nonnegative reals, \(d\ge1\), and prescribe errors \(0\le\epsilon_j\le1/8\) and a norm budget \(1+\eta\), \(0\le\eta\le1/8\). Relabel so that \(\epsilon_0=\min_j\epsilon_j\). Set \(a=t_0\), \(h_j=t_j-a\) for \(1\le j\le d\), and define the finite set
\[
 P(L)=\left\{\sum_{j=1}^d k_jh_j:\ k_j\in\mathbb Z,\ |k_j|\le L_j\right\}.
\]
Its cardinality counts distinct real numbers. Define \(r\) to be the least rank of a bounded complex linear \(T:H^\infty\to H^\infty\) with
\[
 \|T\|\le1+\eta,\qquad \|TU_{t_j}-U_{t_j}\|_\infty\le\epsilon_j\quad(0\le j\le d).
\]
Write \(r_*\) for the same minimum among weak-star continuous operators for the usual Hardy predual, with value \(+\infty\) if no finite rank works.

**Theorem.** If \(\rho_j=\eta+\epsilon_j>0\) for \(1\le j\le d\), put \(L_j=\lceil\rho_j^{-1/2}\rceil\). Then
\[
 c_d\,|P(L)|\ \le\ r\ \le\ r_*\ \le\ C_d\,|P(L)|. \tag{1}
\]
The constants depend only on \(d\), uniformly in the measure, the parameters, their spacings and all the budgets. If any of these \(\rho_j\) is zero, \(r=r_*=\infty\). Both minima are individually the same for every choice of \(\mu\). In particular (1) includes lists omitting the constant function, exact interpolation with a norm excess, and contraction estimates with nonzero errors.

## Reduction to the half-plane

For any nonconstant inner \(b\), composition \(J_b f=f\circ b\) has a weak-star continuous contractive left inverse \(D_b:H^\infty\to H^\infty\), and \(J_b\) itself is a weak-star continuous isometry. Here is the argument. If \(b(0)=0\), its boundary map preserves Haar probability \(m\) since every nonconstant positive power has integral zero, as does its conjugate. The transfer \(D_b\) on \(L^\infty\) is defined by
\[
 \int (D_b f)h\,dm=\int f(h\circ b)\,dm,\qquad h\in L^1 .
\]
It is contractive, normal and left inverse to composition. For analytic \(f\), testing with \(h(z)=z^n\), \(n\ge1\), gives zero, so \(D_bf\) is analytic. Boundary composition agrees with analytic composition, first on polynomials and then by bounded radial approximation (or in \(H^2\) using measure preservation). Composition on \(L^\infty\) is weak-star continuous because pushing forward \(h\,dm\) gives an absolutely continuous measure for every \(h\in L^1\). For general \(b\), postcompose it with a disk automorphism taking \(b(0)\) to zero and undo the automorphism. Boundary disk automorphisms preserve the Lebesgue measure class and induce weak-star continuous isometric automorphisms.

For every list \((f_j)\), the two maps \(T\mapsto J_b T D_b\) and \(S\mapsto D_b S J_b\) transfer admissible operators between \((f_j)\) and \((f_j\circ b)\) with no increase of rank, norm or error. This proves equality of both rank minima. If \(H_\mu\) denotes the integral in the definition of \(U_t\), its real part is positive and has boundary limit zero almost everywhere by singularity. Thus \(b=(H_\mu-1)/(H_\mu+1)\) is inner and nonconstant (a constant positive Poisson integral would represent a multiple of Lebesgue measure). The functions \(U_t\) are compositions by \(b\) of the atomic family. After the Cayley change of variables the latter is \(u_t(s)=e^{-ts}\) on \(\operatorname{Re}s>0\). We work on this half-plane throughout the proof.

## Lower bound for arbitrary operators

Let \(\Gamma=\sum_{j=0}^d\mathbb Z t_j\). This finitely generated subgroup of \(\mathbb R\) is free abelian. On its dual torus \(G\) write \(\chi_t\) for the character indexed by \(t\). The flow \(y\mapsto(t\mapsto e^{-ity})\) is dense in \(G\) by Kronecker's theorem (no nonzero member of \(\Gamma\) vanishes as a real frequency). The correspondence \(u_t\leftrightarrow\chi_t\), \(t\in\Gamma,\ t\ge0\), is isometric on finite linear combinations: their boundary supremum is the torus supremum, and the Hardy norm equals the boundary norm. Use the same correspondence on the uniform closure.

For each \(x\in G\), extend evaluation at \(x\) from this subspace to a norm-one functional \(\phi_x\) on \(H^\infty\) by Hahn–Banach. Restrict \(\phi_xT\) to the subspace, extend on \(C(G)\), and represent it by a complex measure \(\nu_x=\sigma|\nu_x|\) of total variation at most \(1+\eta\), where \(|\sigma|=1\) almost everywhere for \(|\nu_x|\). Thus for \(j=0,\ldots,d\),
\[
 \int_G \left|\sigma(y)\frac{\chi_{t_j}(y)}{\chi_{t_j}(x)}-1\right|^2d|\nu_x|(y)
 \le 2(\eta+\epsilon_j). \tag{2}
\]
Indeed the left side equals twice the mass minus twice the real part of \(\phi_x(Tu_{t_j})/\chi_{t_j}(x)\). Subtracting the two unimodular expressions at \(t_j\) and \(a\) gives
\[
 \left\|\chi_{h_j}/\chi_{h_j}(x)-1\right\|_{L^2(|\nu_x|)}
 \le 2\sqrt{2\rho_j}. \tag{3}
\]
The unknown polar phase cancels. For \(g=\sum k_jh_j\) with \(a+g\ge0\), telescope the product of the unit phases and use Cauchy–Schwarz. Negative powers cost the same as positive ones. Comparing first with the anchor integral and then with its target yields
\[
 \left|\phi_x(Tu_{a+g})-\chi_{a+g}(x)\right|
 \le \epsilon_0+2\sqrt{2(1+\eta)}\sum_j |k_j|\sqrt{\rho_j}. \tag{4}
\]

Take \(l_j=\lfloor1/(16d\sqrt{\rho_j})\rfloor\) and \(S=(a+P(l))\cap[0,\infty)\). Since \(a\ge0\) and \(P(l)\) is symmetric, \(|S|\ge |P(l)|/2\). The right side of (4) is at most \(1/8+3/16<1/2\) on \(S\). Choose a finite grid of roots of unity in \(G\) on which the characters indexed by \(S\) are orthonormal for normalized counting measure. In lattice coordinates it suffices to take a common grid order exceeding every absolute coordinate difference in \(S-S\). Evaluation by the finitely many \(\phi_x\) maps the range of \(T\) into a space of dimension at most \(\operatorname{rank}T\) in grid \(L^2\). Every one of the \(|S|\) orthonormal vectors lies within \(1/2\) of this space. Orthogonal projection and Bessel's inequality give \(\operatorname{rank}T\ge3|S|/4\). No measurability of \(x\mapsto\phi_x\) is needed.

Each integer interval \([-L_j,L_j]\) can be covered by at most \(32d+5\) translates of \([-l_j,l_j]\), since \(L_j\le16d(l_j+1)+1\). Taking products and then images in \(\Gamma\) shows \(|P(L)|\le(32d+5)^d|P(l)|\). This proves the lower estimate. If \(\rho_j=0\), then \(\epsilon_0=\epsilon_j=\eta=0\), and (4) gives zero error for all \(a+kh_j\ge0\). Arbitrarily large finite subsets give infinite required rank by the same grid argument.

## A weak-star continuous construction attaining the order

**A finite nonnegative kernel.** For \(j=1,\ldots,d\) let \(m_j=\lceil2\sqrt{d/\rho_j}\rceil\). On \(0,\ldots,2m\) put \(v_m(n)=\min(n+1,2m+1-n)\) and extend by zero. Its squared norm \(D_m\) and its one-step autocorrelation satisfy
\[
 D_m=(m+1)(2m^2+4m+3)/3,\qquad
 1-\frac{\sum_n v_m(n)v_m(n-1)}{D_m}
 =\frac{m+1}{D_m}=\frac{3}{2m^2+4m+3}. \tag{5}
\]
The squared first differences sum to \(2(m+1)\).

Form the product probability on \(\mathbb Z^d\) with factors \(v_{m_j}^2/D_{m_j}\). Push it to \(\mathbb R\) by \(n\mapsto\sum n_jh_j\). Let \(b_p\) be the square root of the mass at \(p\) and set \(c_g=\sum_p b_p b_{p-g}\). Then \(c_0=1\), the \(c_g\) are nonnegative and their support is contained in \(P(2m)\). Cauchy–Schwarz on each fiber gives
\(\sqrt{(\sum P_n)(\sum Q_n)}\ge\sum\sqrt{P_nQ_n}\) for the product law and its translate by the \(j\)-th unit vector. Hence (5) gives
\[
 0\le1-c_{h_j}\le \frac{3}{2m_j^2+4m_j+3}\le\frac{\rho_j}{d}. \tag{6}
\]
The line kernel \(K(x)=|\sum_p b_p e^{-ipx}|^2=\sum_g c_g e^{-igx}\) is nonnegative.

**Frequency selection on the full Hardy algebra.** Take a positive \(\delta\) smaller than every nonzero absolute value among the finitely many \(g,\ a+g,\ a+g-t_j\) for \(g\in P(2m)\), \(0\le j\le d\). Use the probability density
\[
 w(y)=C_\delta\left(\frac{\sin(\delta y/2)}{y}\right)^2,\qquad
 A_p(f)=\int_{\mathbb R} f^*(iy)e^{ipy}w(y)\,dy ,
\]
where \(f^*\) is the boundary function. Each \(A_p\) is a weak-star continuous functional of norm at most one, represented on the disk by an \(L^1\) density after the Cayley change of boundary variable. The Fourier transform of \(w\) is supported in \([-\delta,\delta]\), as follows by convolving two interval indicators.

For every bounded analytic \(f\), \(A_p(f)=0\) if \(p<-\delta\). To see this first replace \(f^*(iy)\) by \(f(\sigma+iy)\), \(\sigma>0\). Shift the \(y\)-integration line to \(y-iX\), \(X>0\). The vertical end integrals vanish as their real parts tend to infinity because the window is \(O_X(|y|^{-2})\). The shifted absolute integral is at most
\(C_\delta\|f\|_\infty e^{(p+\delta)X}\int_{\mathbb R}(y^2+X^2)^{-1}\,dy\).
Let \(X\to\infty\), then \(\sigma\downarrow0\) by dominated convergence.

Define the analytic polynomial in exponentials
\[
 (T_0f)(s)=\sum_{\substack{g\in P(2m)\\a+g\ge0}} c_g A_{a+g}(f)e^{-(a+g)s}.
\]
The omitted negative coefficients vanish by the choice of \(\delta\). On the boundary the full sum equals
\[
 \int_{\mathbb R} f^*(iy)e^{-ia(x-y)} K(x-y)w(y)\,dy .
\]
Since \(\int K(x-y)w(y)dy=c_0=1\), this defines a contraction. The choice of window gives \(T_0 u_a=u_a\) and \(T_0u_{t_j}=c_{h_j}u_{t_j}\). More explicitly \(A_{a+g}(u_{t_j})\) equals one for a matching frequency and zero for every other frequency in the sum.

Finally add \(\sum_{j=1}^d(1-c_{h_j}-\epsilon_j)_+\, A_{t_j}(\,\cdot\,)u_{t_j}\) to \(T_0\). These corrections preserve the anchor, meet all tolerances and increase the norm by at most \(\eta\), because each coefficient is at most \(\eta/d\) by (6). The resulting operator is weak-star continuous and its range is contained in the span of \(u_t\) for \(t\in(a+P(2m))\cap[0,\infty)\). The box with sides \(2m_j\) is covered by \(C_d\) translates of the box with sides \(L_j\), since \(m_j\le(2\sqrt d+1)L_j\). Taking images in the frequency group gives the last inequality of (1).

## Consequences and a crossover at an integer relation

For equal errors \(\epsilon\), write \(\rho=\eta+\epsilon>0\) and \(L=\lceil\rho^{-1/2}\rceil\). For fixed frequencies, \(q=\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{h_1,\ldots,h_d\}\) gives \(|P(L)|\asymp_{t} L^q\). Indeed an independent subset supplies the lower bound, and lattice coordinates for the group of differences place the box image in a \(q\)-dimensional box of side \(O_t(L)\). This proves the exact-interpolation rank exponent in the opening statement. With norm exactly bounded by one the same exponent governs approximation to error \(\epsilon\).

For the three parameters \(a,a+1,a+N\), \(a\ge0\), integer \(N\ge2\), and equal tolerances, the exact cardinality is
\[
 |P(L)|=(2L+1)+2L\min(N,2L+1).
\]
The intervals of length \(2L+1\) centered at \(Nk\), \(|k|\le L\), give this formula whether they overlap or are disjoint. The rank is therefore of order \(L^2\) for \(L\le N\) and \(NL\) for \(L\ge N\), with absolute comparison constants. Rational rank alone misses this transition.

All constructions act on the full Hardy algebra. They approximate only the specified test functions. AP asks for finite-rank approximation uniformly on every norm-compact set, with no prescribed norm budget. The arguments leave that question open. [Primary sources and verification](audit.md)
