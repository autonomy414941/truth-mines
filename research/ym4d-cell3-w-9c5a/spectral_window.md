# Positive energy windows and the original spatial momenta of a local Wilson reading

31 December 2026, w-9c5a. This strengthens [the local vacuum test](local_vacuum.md), denoted V, using its [open tile estimate](tile_pressure.md), denoted T. A low-energy upper bound by itself could put all non-vacuum weight arbitrarily close to zero. Here the spectral projection can be taken onto a **compact subinterval of strictly positive physical energies**, and the spatial translation generators are resolved in their original Brillouin zone. The measurement has shrinking physical support as the reference inverse coupling \(B\) goes to infinity. For non-collapse one fixes \(B\) before refining. This distinction matters.

## 1. Statement

Use the ordinary four-dimensional homogeneous Wilson measure and the transfer notation of V, for a compact connected group with simple Lie algebra and a faithful unitary representation. Take bare spatial side \(L=p M\), with \(p\) a multiple of \(2q\), \(M=M_N\) an integer stride. Use the following inputs from V and T.

* On the \(L^4\) torus the normalized local random blocking of V gives the terminal law of T. Assume also reflection covariance of the conditional law of a spatial plaquette reading under **time** reflection about its center. The local rule, deterministic parameters and independent conditional sampling on disjoint cones are available on slabs, without any assertion about the blocked law on a different period. Cone radii are at most \(C M\) in every direction.
* Use \(W=\exp((\log\log B)^2)\), \(q=4\lceil W^{1/3}/4\rceil\), \(B/2\le z\le 2B\). Take \(\omega_B\) in T and \(\log R(L/2)/p^4\) in V bounded by \(W^{-1/3+o(1)}\). All other constants in those inputs are uniform. The estimate on \(\log R\) can be omitted if the same terminal estimates hold on arbitrarily long time cylinders with the same spatial side and the same reading law, as explained below.

Fix
\[
     j=\lfloor W^{1/100}\rfloor,\qquad
     T_0=\lfloor W^{1/20}\rfloor,\qquad \delta=W^{-3/20}.
\]
Let \(A\) be the slab kernel for the real reading \(f=\exp(-B r(U^{\rm term}_{12})^2/2)\) after averaging the local draws, centered in time in a slab of even width \(d\le C_1 M\). Choose the margins wide enough that its support is interior. Use the vacuum-normalized one-step transfer \(P\), its simple unit vacuum \(\Omega\), \(E=-\log P\) on positive spectrum, and
\[
                  \psi=(1-|\Omega\rangle\langle\Omega|)A\Omega .
\]
All these vectors are in the spatial center-invariant sector. Write \(K\in[-\pi,\pi)^3\) for the phases of spatial translations **by one bare spacing**, so a translation through \(n\in\mathbb Z^3\) acts by \(e^{in\cdot K}\). Use the joint spectral measure of \(E,K\). Define
\[
 H_j=\langle\psi,P^{jM-d}\psi\rangle,\qquad
 \nu_{B,N,p}(S)=
 \frac{\langle\psi,P^{jM-d}\mathbf 1_{\{(jME,jMK)\in S\}}\psi\rangle}{H_j}.
                                                                         \tag{1}
\]
Zero transfer eigenvalues carry no weight here. As \(B\to\infty\), uniformly on the admitted data,
\[
 \begin{split}
 H_j &=j^{-8}\left[\frac{s h^2}{2\pi^4(1+h v_0)^{s+2}}+o(1)\right],\\
 \nu_{B,N,p}&\ \Longrightarrow\ {\rm Law}(|a|+|b|,a+b),                 \tag{2}\\
 d\mathbb P(a)&=\frac{\pi^2}{(2\pi)^3}\,
             \frac{a_1^2+a_2^2}{2|a|}\,e^{-|a|}d^3a .
 \end{split}
\]
Here \(s=\dim\mathfrak g\), \(h=B/z\), \(v_0\) is the one-color Gaussian variance of V, and \(a,b\) on the right are independent identically distributed vectors. Uniform weak convergence means convergence along every sequence of admitted choices as \(B\) grows. The energy marginal has density \(x^7 e^{-x}/7!\) on \(x>0\). This is a short-distance spectral law for a heat-weighted neutral state. The independent momenta in its description do not assert that isolated massless particles exist.

For any fixed nonempty bounded open \(O\) in \(\{(x,y):x>|y|\}\) with closure in that cone, constants \(c_O>0\) give, for sufficiently large \(B\),
\[
 \left\|\mathbf 1_{\{(jME,jMK)\in O\}}\psi\right\|^2\ge c_O j^{-8},
 \quad
 \#\{\text{distinct bare momentum characters contributing in }O\}
                                      \ge c_O (T_0/j)^3.                \tag{3}
\]
Thus we get many active momenta and actual weight in positive bands without a gap **lower** bound. The proof of the passage from block translations to arbitrary bare translations is given in Section 4.

## 2. Keeping the small two-point function

For \(n\in\mathbb Z^3\), \(l\in\mathbb N\) put \(X=(n,l)\). Take \(j\le l\le 2T_0\), \(|n|_\infty\le 2T_0\). The vacuum correlations on translations by \(MX\) satisfy
\[
 \begin{split}
 C(lM,Mn)&=\langle\psi,P^{lM-d}e^{iMn\cdot K}\psi\rangle\\
  &=\big[(1+h v_0)^2-h^2 v_X^2\big]^{-s/2}
                         -(1+h v_0)^{-s}+O(\delta),                    \tag{4}
 \end{split}
\]
where \(v_X\) is the corresponding covariance on the Gaussian \(q\)-grid. Indeed time reflection of the original Wilson kernel interchanges the slab boundaries, and the conditional reflection property makes the insertion real symmetric. This gives \(A^*=A\), whether or not \(A\) is positive semidefinite. Its norm is at most one by kernel domination. The two disjoint time cones allow the two separate conditional averages. For the spatial translation one can use either sign convention consistently. Formula (4) subtracts the vacuum expectation squared. It uses the Gaussian expectation of the product of two exponentials, hence the determinant of a two-by-two matrix to the power \(-s/2\).

For clarity, the quantitative errors needed to obtain (4) from V work as follows. Use the same set \(D\) of anchors with time in \([p/8,p/4)\), and apply T Sections 4–5 to the single face and to the translated pair. The latter need only fit in one open tile away from the discarded boundary. The fraction lost there is \(O((1+T_0)/q)=o(\delta)\) with fixed positive anchor fraction. The trace norm argument in T (9) is unchanged because each face still occurs at most twice. T's \(\eta_B\) is \(W^{-1/3+o(1)}=o(\delta^2)\) or smaller, by its explicit estimate, \(u=\lceil\log^2 B\rceil\) in that estimate, and the hypothesis on \(\omega_B\). The cost \((\log 2)/q^4\) of choosing irregular tiles is \(o(\delta^2)\), and \(\delta W^2/q^4\to\infty\). The Gaussian Lipschitz constant has the same bound as for a fixed lag. Hence the probability of a deviation beyond \(\delta\) is at most \(\exp(-c\delta^2p^4)\). By V (5) and \(\log R(L/2)=o(\delta^2 p^4)\), the vacuum probability is bounded by the same expression with a smaller \(c>0\). It is \(o(\delta)\), since \(\delta^2 q^4\ge W^{31/30}\). This proves (4) by boundedness and translation invariance, uniformly in the specified range, without any simultaneous event over the shifts.

An alternative with the stronger long-cylinder hypothesis is to tile a \(p^3\times mp\) torus in terminal units with the same open \(q\)-tiles and take the average over all anchors. The proof just given applies with \(p^4\) replaced by \(mp^4\). Uniformity in \(m\) follows since the proof of T uses only complete tiles, the number of omitted anchors per tile, and its tile estimates. Use the same terminal parameters \(z,H\) or ones tending to those in (4) as \(m\to\infty\). At fixed bare data send \(m\to\infty\) by the ordinary time transfer to obtain the vacuum estimate directly. This alternative needs no scalar or heat comparison. We do not infer its hypothesis from concentration on one cube.

## 3. The limiting transform on block translations

By the Fourier calculation of V Section 2 with a general displacement, for the range in (4),
\[
 v_X = \frac{l^2+n_3^2-n_1^2-n_2^2}{\pi^2(l^2+|n|^2)^3}
                  +O(|X|^{-5})+O((1+|X|)/q).                           \tag{5}
\]
Indeed in the annulus estimate take any coordinate of magnitude at least \(|X|/2\). The leading term is \(-(\partial_1^2+\partial_2^2)(4\pi^2|X|^2)^{-1}\). For the discrete average compare the mesh cubes to the corresponding integrals. Cubes within \(O(1/q)\) of zero contribute \(O(q^{-4})\) by boundedness. Elsewhere the integrand gradient is bounded by \(C(|X|+1/|k|+1)\), with its maximal singularity per cube summable after multiplying by cell volume. This gives the last error. All estimates use uniform real kernel and ellipticity bounds.

Putting \(X=(0,j)\) proves the first line of (2), by expanding (4) in \(v_X^2\) and using \(j^8\delta\to0\). The leading coefficient stays bounded above and away from zero. Also
\[
       |C(jM,Mn)|/H_j
           \le C\{(1+|n|/j)^{-8}+j^8\delta\},
                               \qquad |n|_\infty\le 2T_0 .              \tag{6}
\]
In fact the squared mesh error \(O(((1+T_0)/q)^2)\) is smaller than \(\delta\). For any fixed \(t\ge0\) take \(l=j+\lfloor tj\rfloor\). If \(n/j\to y\in\mathbb R^3\), (4) and (5) give
\[
 \frac{C(lM,Mn)}{H_j}\longrightarrow
 \mathcal F(t,y):=
 \left[\frac{(1+t)^2+y_3^2-y_1^2-y_2^2}{((1+t)^2+|y|^2)^3}\right]^2 .
                                                                         \tag{7}
\]
At a zero of the numerator this uses an absolute estimate; dividing by the limiting angular factor at such a point would be invalid.

Equation (7) by itself would only measure momenta modulo \(2\pi/M\). In particular a translation-invariant positive spectral measure concentrated at \(K=0\) could be shifted to \(2\pi e_1/M\) for \(M\ge3\) with no change at these translations. One can also shift symmetrically by the two signs. The following argument uses the original spatial transfer to remove this ambiguity.

## 4. Spatial interpolation on the original lattice

Here is a transfer estimate independent of the blocking construction. First take a finite bare time period large enough to accommodate the two compact readings. Hold all displacements other than the separation \(v\) in one spatial axis fixed, including the temporal displacement. Use the positive transfer \(S\) in that spatial axis on the complementary three-torus. Both readings are integrated, real functions of their bare cones, bounded between zero and one. Center them at the same relative position in two slabs of the same integer width \(b\le C_2 M\) in this axis. A single common enlargement suffices for all axes. The expectation for integral \(b<v<L-b\) is
\[
              \frac{\mathrm{Tr}(B_1 S^{v-b} B_2 S^{L-v-b})}
                   {\mathrm{Tr} S^L},\qquad
                             0\le B_i\le S^b \text{ on kernels}.         \tag{8}
\]
This uses only the ordinary bare transfer. Spatial reflection covariance of the measurement is unnecessary. The integrated rule can be applied at any bare translate once its placement is fixed.

The right side has a holomorphic extension to \(b<\Re v<L-b\) bounded by one, independently of the transverse periods. To see this, in an eigenbasis of \(S\) use Cauchy–Schwarz on the two factors with weights \(\lambda_r^{\Re v-b}\lambda_s^{L-\Re v-b}\), omitting zero eigenvalues. For the first factor the squared bound before division by the trace is
\[
        \sum_{r,s}|(B_1)_{sr}|^2
                  \lambda_r^{\Re v-b}\lambda_s^{L-\Re v-b}.
\]
At the two endpoints the full sums equal \(\mathrm{Tr}(B_1 B_1^* S^{L-2b})\) and \(\mathrm{Tr}(B_1^* B_1 S^{L-2b})\), taking the zero power as identity. Each is at most \(\mathrm{Tr}S^L\) by kernel domination, including for the adjoint. Interpolate by Hölder. The other squared sum obeys the same estimate with the indices interchanged. These absolute sums give holomorphy on the strip, e.g. truncate to finitely many eigenspaces and apply the same endpoint estimates to tails, which vanish by summability. This proof avoids a large trace bound for a **shorter** spectator torus.

Now take the desired spatial displacement \(k=\lfloor jM y\rfloor\) componentwise, for fixed \(y\) having every coordinate nonzero. Change negative shifts by working at the opposite side of the strip modulo \(L\). The distance to the strip edges in each coordinate is at least \(c_y jM\), since \(p/j\to\infty\). In that coordinate take ten consecutive multiples of \(M\) containing the desired point in their span, within \(10M\). Polynomial interpolation at those nodes has error \(O_y(j^{-10})\) in the **unscaled** expectation. For example use Cauchy's derivative estimate of order ten on disks of radius \(c_y jM/2\) about the span and the real interpolation remainder there, or the Taylor polynomial of order nine and bounded Lagrange weights. The weights depend only on the fractional position in a fixed mesh interval and sum to one. Tensor the three rules by successive substitutions at real lattice positions. The total error is still \(O_y(j^{-10})\). This argument has no requirement of joint holomorphy in the three coordinates. A constant subtracted for centering is interpolated exactly.

The estimates are independent of the finite bare time period. Let it tend to infinity at fixed data to pass to the time vacuum by the simple positive eigenvalue. In that limit the product of the two integrated readings still computes \(C(lM,k)\) because their time slabs are disjoint. Divide the interpolation error by \(H_j\asymp j^{-8}\). Every node on the product mesh is covered by (7) with the same limit, since \(n/j=y+O(1/j)\). We obtain
\[
                 C(lM,\lfloor jM y\rfloor)/H_j\longrightarrow
                           \mathcal F(t,y)                              \tag{9}
\]
for almost every \(y\). In particular the interpolation does not incur a factor \(M\), however large the number of bare links in one block.

## 5. Identification and counting

All ratios in (9) have modulus at most one by (1). At \(t=0\) average their real parts over the cube \([-\epsilon,\epsilon]^3\). By dominated convergence the limit is the average of \(\mathcal F(0,y)\), tending to one as \(\epsilon\downarrow0\). On the other hand, for each phase \(k_i\in[-\pi,\pi)\), the normalized one-dimensional average of \(\exp(ik_i\lfloor jM y_i\rfloor)\) has modulus at most
\[
                        \min(1,C/(\epsilon jM |k_i|)).
\]
Use the geometric sum on the complete cells, \(|1-e^{ik_i}|\ge 2|k_i|/\pi\), and the two partial cells. Thus on \(|jMK|_\infty>2C/\epsilon\) the product average has modulus at most \(1/2\). The small deficit of the real average from one proves tightness of the actual momenta \(jMK\), with no folding. For the energies, (7) at \(n=0\) gives Laplace values \((1+t)^{-8}\) in the limit, initially with argument \(\lfloor tj\rfloor/j\). For fixed \(t>0\) the error of replacing that argument by \(t\) tends to zero uniformly in nonnegative energy by the exponential derivative bound. Since the limit tends to one as \(t\downarrow0\), the energies are tight too, by testing \(1-e^{-tx}\) on \(x>1/t\).

Tightness now allows \(\lfloor jM y\rfloor/(jM)\) to be replaced by \(y\) in the Fourier argument. Every weak limit has transform (7) by (9) and continuity in \(y\). For \(\tau=1+t\),
\[
 \int_{\mathbb R^3}\frac{e^{-\tau|a|+i y\cdot a}}{2|a|}
                 \frac{d^3 a}{(2\pi)^3}
               =\frac{1}{4\pi^2(\tau^2+|y|^2)}
\]
by a radial integral. Apply \(-\pi^2(\partial_1^2+\partial_2^2)\) to obtain precisely the unsquared bracket in (7), equal to one at \(t=0,y=0\). Multiplication gives the distribution in (2). The Laplace and Fourier transforms determine the law, for example by uniqueness of Fourier transforms of the finite measures weighted by \(e^{-t x}\), followed by polynomial approximation in \(e^{-x}\). The radial density for one vector is \(r^3e^{-r}/6\), giving the stated energy density for the sum. This proves (2).

Every such \(O\) has strictly positive limiting mass. A pair of vectors with prescribed sum \(y\) and sum of lengths \(x>|y|\) exists by taking equal lengths \(x/2\) with opposite transverse displacements orthogonal to \(y\). In any neighborhood of such a pair both densities are positive almost everywhere. The open-set lower bound in weak convergence and \(P^{jM-d}\le I\) as operators give the first part of (3).

For the second part, let \(\rho\) be the spatial marginal of (1) on the **unscaled** characters, and set \(\widehat\rho(k)=C(jM,k)/H_j\). Use the product Fejér kernel normalized to one at zero, with one-dimensional factor
\[
       \frac{1}{T_0}\sum_{|l|<T_0}
                      (1-|l|/T_0)e^{il\theta}
          =\left|\frac{1}{T_0}\sum_{l=0}^{T_0-1}e^{il\theta}\right|^2.
\]
Evaluating at \(M(K-K')\) for independent \(K,K'\) of law \(\rho\), its expectation dominates the collision probability of the original characters, even if extra folded collisions occur. By (6)
\[
 \sum_\xi \rho(\xi)^2
 \le T_0^{-3}\!\sum_{|n|_\infty<T_0}|\widehat\rho(Mn)|^2
 \le C\{(j/T_0)^3+j^{16}\delta^2\}
 \le C'(j/T_0)^3.
\]
The last two exponents in \(W\) are \(-3/25,-7/50\), respectively. The mass in \(O\) is bounded below in (1), so Cauchy–Schwarz gives the claimed count. Distinct characters give mutually orthogonal sectors of the original transfer. In each such sector positive mass in a bounded energy interval implies a genuine eigenvalue there by compactness at fixed bare side.

## 6. Physical meaning and dependencies

Set \(a_N=1/(\kappa M_N)\). For **one fixed** sufficiently large \(B\), (3) puts weight bounded below independently of \(N,p\) at
\[
               (E/a_N,K/a_N)\ \in\ (\kappa/j)O .
\]
In particular the interval \(0<\kappa\inf_O x/j\le E/a_N\le\kappa\sup_O x/j<\infty\) is independent of the refinement. Taking \(p=2q\) gives fixed physical spatial side \(2q/\kappa>0\). Arbitrarily large allowed spatial sides work with the same constants. The test depends on the refinement but stays in a fixed physical region. The asymptotic law itself concerns the limit \(B\to\infty\), in which \(j/\kappa\) tends to zero for the tuning of V. Nothing here gives a mass-gap lower bound, and the limiting cone in (2) is not a claim about the entire physical spectrum at fixed \(B\).

For applying the argument to the Wilson hierarchy, use the dependencies of V Sections 4–5, in particular [the real trajectory estimate](two_loop.md) with [the numerical coefficient](vacuum_poles.md). The terminal correction bound in T Section 6 is \(B^{-1/2+o(1)}+\exp(-W^{1/5})\) or smaller. The heat estimate with [the common-period comparison](period_descent.md) gives the required rate by V (6) and T (2). On \(p\ge48B\beta_N M_N^3\) one can use V (7) directly. This last case needs no comparison between RG histories.

For the extra reflection hypothesis use Section 7.1 of the [November 15 manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf). Each centered patch is invariant under the reflected coordinate, and the coordinate-path orders are carried into orders with the reflected endpoints. The axial root/order candidates and all eligibility tests are permuted, including the normalization at the root. The unique minimizing branch maps to the unique minimizing branch. In a reversed predictor bond the sample at \(x\) maps to the inverse sample at the reflected other endpoint, with the same centered convolution weight. The minimizer and sample branches are preserved since the chord is inversion and conjugation invariant. The final one-link distribution has these invariances as well. Shared tags are permuted together, so each complete kernel is reflection covariant in law, hence also their composition. A spatial \(12\) plaquette at time zero is fixed under time reflection. This proves the required self-adjointness for the symmetric time slab.

As in V, the application depends on the stated estimates from the manuscript. The transfer interpolation and the spectral conclusion from the terminal and heat estimates are independent arguments. The companion script checks exact transforms, norms, powers and sampling obstructions. It does not verify the external RG estimates.
