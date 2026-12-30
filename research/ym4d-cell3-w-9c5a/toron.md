# An exact obstruction on flat torons at physical stride

30 December 2026, w-9c5a. Proof for review. This compares the **actual** terminal density with its full bare classical saddle and one-loop determinant on the homogeneous periodic SU(2) Wilson lattice with normalized centered 81-shift transitions. A mismatch persists even with all terminal plaquettes exactly flat. It rules out a uniformly local correction to that particular split, including with any polynomial prefactor on growing tori. It leaves open scale-by-scale renormalization and treatments that keep the global modes separate.

## 1. The discrepancy

Write $B=\beta$, $m=2^K$, and take a cubic terminal four-torus of side $L\ge8$, $N=L^4$, hence a bare four-torus of side $mL$. Take actual positive precisions $\kappa_j$, $0\le j<K$, with
\[
                c_0\le\kappa_j\le C_0 B,\qquad
                     c_0\le\kappa_{K-1}\le C_* .
 \tag{1}
\]
All constants here are fixed. This covers the physical two-loop schedule stopped at fixed terminal scale, where $B$ grows linearly in $K$ to leading order. Set $\lambda_j=\kappa_j/B$ and choose a constant $\Lambda>2 C_0$. Define
\[
             A=\sum_{\ell=0}^{K-1}4^{-\ell}
                    \left(\lambda_{K-1-\ell}^{-1}-\Lambda^{-1}\right).
 \tag{2}
\]
Thus $A\asymp B$ as $B\to\infty$. If $\kappa_{K-1-\ell}\to b_\ell$ for each fixed backward offset and $K\to\infty$, then $A/B\to\sum_{\ell\ge0}4^{-\ell}/b_\ell>0$.

Use the flat terminal field $V(t)$ with every positive direction-1 link equal to $\exp(\mathbf i t)$, all others identity. A toron here means this flat field with possible nontrivial holonomy around a periodic direction. Its holonomy in direction 1 is $\exp(\mathbf i L t)$. Put
\[
                     S_K(t)=-\log(I_K(V(t))/I_K(V(0)))
\]
using the exact integrated density. Write $G_K(t)$ for the corresponding **Gaussian** negative log ratio obtained by taking the constrained classical minimum of the entire history and its full one-loop determinant, with the actual ratios $\lambda_j$ as parameters. The minimum itself is zero on both fields. Section 2 makes the Gaussian prescription precise even at a harmonic zero mode.

**Theorem.** For $|t|\le c/L$ with a fixed small $c>0$,
\[
 \begin{split}
     G_K(t)&=3\log(1+4A t^2)+O(N t^2),\\
     G_K''(0)&=24 A+O(N),\\
     S_K(t)&\le \tfrac12\kappa_{K-1} N t^2,\qquad
                         S_K''(t)\le\kappa_{K-1}N ,\\
     |S_K''(t)|&\le\kappa_{K-1} N+(\kappa_{K-1}N)^2 .
 \end{split}
 \tag{3}
\]
The constants are independent of the depth and the terminal side. The last three bounds involving the true law hold for all real $t$.

Consequences include the following.

* At fixed $L$ and fixed noncentral holonomy, i.e. $L t\notin\pi\mathbb Z$, the actual remainder is
\[
                       S_K(t)-G_K(t)=-3\log B+O_{L,t}(1).
 \tag{4}
\]
This holds also for a fixed noncentral angle outside the small interval in (3). For central holonomy the Gaussian difference is identically zero.
* At fixed $L$ and $t=x/\sqrt A$ the actual difference $S_K(t)$ tends to zero, whereas $G_K(t)\to3\log(1+4x^2)$. In particular the susceptibility mismatch at the trivial field is linear in $B$.
* Let $N=o(B)$ grow and take $t=d/L^2$ for a fixed sufficiently small $d>0$. Then
\[
                     S_K(t)-G_K(t)
                           \le -3\log(B/N)+O(1).
 \tag{5}
\]
This is a signed upper bound and suffices for the locality obstruction. For $N=o(\sqrt B)$ the shrinking-angle limit $S_K(x/\sqrt A)\to0$ also holds. Only the stated one-sided estimate is needed at larger volumes.

No rare terminal defect is involved. Both configurations have exactly the same action for **every** gauge-invariant contractible-loop functional. They differ in a global mode. In particular (4)–(5) cannot be repaired by changing just such local coefficients, including a plaquette stiffness.

## 2. Two exact comparisons

### The true density

Condition on the input to the final step, writing $M_e$ for its quaternion means. The final kernel is a product of densities proportional to $\exp(\kappa_{K-1}\langle V_e,M_e\rangle)$ with normalizers independent of $V_e$ for given input. Write $\ell(t)$ for the log of this product at $V(t)$. Then $|\ell'|,|\ell''|\le\kappa_{K-1}N$ since only $N$ links change and $|M_e|\le1$. Integration against the positive earlier measure gives
\[
                  S_K''(t)=-\mathbb E_t\ell''(t)
                                         -\operatorname{Var}_t\ell'(t),
\]
where the conditional weighting includes the final likelihood. Conjugation by a constant perpendicular quaternion reverses $t$, so $S_K'(0)=0$. This proves all the stated bounds for the true field. Also $|S_K(t)|\le2\kappa_{K-1}N|\sin(t/2)|$ by the likelihood ratio. No comparison of two different Gibbs ensembles is needed.

### The Gaussian history

At $V(t)$ take as reference the commuting links with angles $t\,2^j/m$ in direction 1 on grid $j$. All plaquette and transition costs vanish, and all means have length one. At zero energy every bare face is flat, all paths within each stencil agree and every retained double must equal its output. Flat links with these doubles are unique modulo the internal site gauges. Indeed two such fine links systems can be compared after gauging the internal trees identically, by comparing the remaining links with dressed paths between retained roots. These reduce to the same doubles by local flatness. Apply this successively. The quadratic form on the integrated trees' complement is positive. A zero-cost tangent with zero terminal value is flat on the cover, and its doubles vanish modulo the coarser internal gauges. Descending the grids with the tree conditions makes the tangent zero by the same path argument. This reasoning allows the unpinned bare harmonic directions.

Define $G_K$ by Gaussian integration on the free tangent variables at the constrained saddle. The transition quadratic from input $X$ to output $Y$ in left coordinates is
\[
                     \frac{\lambda_j}{2}\|Y-C_j X\|^2 ,
 \tag{6}
\]
where $C_j$ is the actual angular derivative. Use normalized Gaussian transitions in the tangent computation, with covariance $\lambda_j^{-1}I$. All changes involving only field-independent constants cancel in the ratio. In particular the Bessel amplitude has the same value at both flat saddles. At fixed $K,L$ and fixed positive ratios this is exactly the order-zero term in Laplace expansion in the common stiffness, as in [the flux calculation](flux.md). We evaluate that coefficient at the ratios (1) for each $K,B$. We do **not** assume the expansion holds uniformly there.

We use an exact noise addition identity. Start with reference precisions $\Lambda$ in (6), and let $H^\Lambda$ be the reference terminal Schur Hessian after all Gaussian eliminations. Add independent centered Gaussian tangent noises $\zeta_j$ of covariance $(\lambda_j^{-1}-\Lambda^{-1})I$ on each output. Given these noises shift all intermediate outputs by the recursively propagated shifts, starting at zero on the bare field. The final shift is
\[
         Z=\sum_{j=0}^{K-1} C_{K-1}\cdots C_{j+1}\zeta_j ,
 \tag{7}
\]
with empty product identity. Integrating the reference terminal Gaussian weight at $Y-Z$ over the extra noises gives the terminal weight for the new precisions. To check this in the presence of gauge null directions, first convolve each **transition** against its extra Gaussian, which gives exactly the new normalized transition. In the resulting integral subtract the propagated shifts at each level. The translated tree slices can be returned to the original ones by additive internal gradients with unit determinant. At a grid use site values vanishing on its even roots to restore its tree entries, carrying those site changes also to the corresponding finer sites. The relation $C_j d_j=d_{j+1}\mathcal R$ for covariant vertex differences and even restriction ensures neither the costs nor the fixed terminal value change. The bare quadratic is insensitive to its gradient. The tree minor in these operations is triangular with orthogonal diagonal blocks. This proves the convolution identity directly on the finite quotient integrals.

Consequently the change in the negative log weight at terminal tangent zero, relative to the common reference, is
\[
                        \tfrac12\log\det(I+H^\Lambda W),
                      \qquad W=\operatorname{Cov}(Z).
 \tag{8}
\]
This uses the Gaussian quadratic integral, valid also when $H^\Lambda$ is singular. Equivalently for determinants one need only know $W$ as a quadratic form on the range of $H^\Lambda$, by $\det(I+H^\Lambda W)=\det(I+(H^\Lambda)^{1/2}W(H^\Lambda)^{1/2})$. In particular it is unnecessary to divide by a vanishing ghost determinant.

## 3. The six charged directions

On a flat connection work on the cover and remove the commuting field by a site gauge. At the terminal grid this replaces periodic momenta $p\in(2\pi/L)\mathbb Z^4\bmod 2\pi$ by $p+q t e_1$ in the charge-$q$ sector for $q=0,2,-2$. One obtains the same twists on each finer grid, with the angle rescaled by its spacing. The complex traces over the three charges together equal the real color trace. This uses the local flatness of the link derivative and the adjoint action of the Abelian circle.

In a flat sector the straight part $S_j$ of $C_j$ is the average of the translated straight sums of the two middle increments, while the connectors give an output gradient. On conserved currents $C_j^*=S_j^*$, and both pull back these currents to conserved currents. Since $H^\Lambda$ annihilates gradients, in (7)–(8) we can replace all $C_j$ by their straight parts. This replacement would in general give the wrong covariance on unrestricted link vectors. In particular it need not preserve the pointwise law of (7).

Use $S^{[\ell]}$ for $\ell$ flat straight steps. A suitable representative of (8) in each sector is now
\[
  W(p)=\sum_{\ell<K}
         (\lambda_{K-1-\ell}^{-1}-\Lambda^{-1})
                 \big(S^{[\ell]} S^{[\ell]*}\big)(p),\qquad
  \Psi(p)=\log\det(I_4+H^\Lambda(p) W(p)).
 \tag{9}
\]
Each covariance in the sum is diagonal in the link directions with nonnegative scalar displacement coefficients of bounded range in terminal units. Its row sum is $4^{-\ell}$, since a single step has row sum 2 and column sum $1/8$ by the parity rule. The bounded range follows also from the tent and segment masks in [the Gaussian calculation](gaussian.md). Thus $W(0)=A I$ and $W/A$ has all fixed derivatives uniformly bounded. It is even, positive with a common lower bound from the last noise term by (1), and $W(p)/A=I+O(|p|^2)$.

The reference $H^\Lambda(p)$ is analytic on a fixed strip with uniform bounds by the flat Gaussian calculation. It is zero at $p=0$ and has rank three otherwise, with its nonzero eigenvalues between $c s_p$ and $C s_p$, $s_p=\sum_i4\sin^2(p_i/2)$. Near zero
\[
            H^\Lambda(p)=s_p I-hh^*+O(|p|^4),\qquad
                       h_i=e^{i p_i}-1.
\]
On real momenta (9) has positive determinant. With $G_K^\Lambda$ the flat-holonomy difference at the reference ratios, (8) gives exactly
\[
             G_K(t)=G_K^\Lambda(t)
             +\tfrac12\sum_{q=\pm2}\sum_{p}
                       \big(\Psi(p+q t e_1)-\Psi(p)\big).
 \tag{10}
\]
The neutral sector cancels identically.

We bound the reference term. At each step the logarithm of the free-tree determinant per block in Fourier space is analytic on a fixed strip with uniform bounds. Indeed $P_j(0)$ of (5) of the flux calculation is uniformly positive and bounded with a common analytic neighborhood by [the flat Hessian estimates](jets.md). Choose the matrix log by its contour on that neighborhood. The input tree Hessian at constant flat holonomy, written in the block basis, is the twisted periodization of this operator after site rotations. At $\ell$ backward steps from the last output, the period in block units is $2^\ell L$ and the angle shift is $q t/2^\ell$. Summing a periodic symbol over these momenta keeps only Fourier indices divisible by the period. In the difference, the zero index drops out. Exponential Fourier decay times the volume $16^\ell N$ and at most two factors from differentiation in $t$ thus gives a summable bound, uniform in $K$. More explicitly the second derivative is bounded by
\[
                  C\sum_{\ell\ge0}16^\ell N(1+L)^2
                                           e^{-c\,2^\ell L}.
\]
The reference angle difference vanishes at zero and is even, so $|G_K^\Lambda(t)|\le C N t^2$. It is also uniformly bounded at fixed side for all $t$.

At $p=0$ the summand in (10) is evaluated exactly to the needed accuracy. The three nonzero eigenvalues of
$(W/A)^{1/2} H^\Lambda (W/A)^{1/2}$
at $u e_1$ equal $u^2+O(u^4)$ for small real $u$, by the preceding estimates, and the fourth is zero. Hence
\[
                     \Psi(u e_1)=3\log(1+A u^2)+O(u^2)
 \tag{11}
\]
uniformly in $A\ge1$, since $A u^4/(1+A u^2)\le u^2$. For each fixed $A$ the actual quadratic coefficient is $3A$. In (10) the two charges, factor $1/2$ and doubled angle therefore give $3\log(1+4 A t^2)+O(t^2)$ with second derivative $24 A$ at zero.

For nonzero momenta the required uniform estimate is
\[
                  |\nabla_p^2\Psi(p)|\le C |p|^{-2}
 \tag{12}
\]
using the distance to the origin on the momentum torus. To verify it, write the determinant as $1+\sum_{r=1}^3 A^r e_r(p)$ by rank three. The elementary coefficients are comparable to $s_p^r$ for $p\ne0$ by the eigenvalue bounds. Their first and second derivatives are $O(|p|^{2r-1})$ and $O(|p|^{2r-2})$ by expanding minors, since $H^\Lambda(W/A)$ vanishes to second order with bounded derivatives. Differentiating the log proves (12). For $|t|\le c/L$ the nonzero summands stay at comparable distances to zero. Pair the two charges and use $\sum_{p\ne0}|p|^{-2}\le C L^4$ by the four-dimensional shell count. This gives $O(N t^2)$ with second derivative at zero $O(N)$. Equations (10)–(12) prove (3).

For a general fixed noncentral holonomy at fixed $L$, each shifted charged momentum is nonzero and all the nonzero momenta stay a fixed positive distance from zero. At every such momentum $\Psi=3\log A+O_{L,t}(1)$. There are $N$ shifted versus $N-1$ unshifted nonzero momentum points in each charged sector. This proves (4). At central holonomy, shifting either charged spectrum merely permutes the momentum points, on every grid including the reference determinants, proving the foil. Finally insert $t=d/L^2$ in (3) to obtain (5).

## 4. Locality obstruction

Take $L$ of order $B^\eta$ for any fixed $0<\eta<1/4$ and (1), with $K\asymp B$ as on the physical trajectory. Consider a proposed decomposition of the exact terminal action difference into the full classical and Gaussian terms just used, arbitrary gauge-invariant contractible local counterterms, and an interaction remainder $\sum_P R_P$ depending on the terminal links in the indicated supports. Suppose the interaction has the following property even just on flat data:
\[
        \sup_x\sum_{P\ni x}
            e^{c\,{\rm diam}(P)}
                  \|R_P\|_{\infty,\rm flat}
                             \le C(1+B+K)^a
 \tag{13}
\]
for fixed $c>0$ and finite $a$. Count link endpoints in the support and take the terminal periodic metric. Each $R_P$ is gauge invariant on its data, or the total remainder is invariant and one averages its local summands over independent site gauges. The latter operation preserves both the support and the bound. The same argument works with exponential tree length and with summable enlarged neighborhoods when the full dependence is counted.

For a support of diameter less than $L/4$ all links lie in a nonwrapping box and the two flat fields agree there up to a vertex gauge extending to the torus. Every such summand has zero difference. The sum of all the others has difference bounded by $2 C N(1+B+K)^a e^{-cL/4}\to0$, contradicting (5). This rules out (13) for a remainder in that split. More generally it suffices that the right side after summing all winding contributions is $o(\log(B/N))$. The same contradiction holds for any finite sum of purported local perturbative corrections with these bounds, irrespective of their formal loop orders. A local counterterm proportional to the plaquette action cannot help because it vanishes exactly here.

The result is compatible with keeping a separate harmonic-mode integral, changing the quadratic extraction during the flow, or a cancellation with an individually nonlocal term. It is **not** an obstruction to locality of the exact action by itself. In particular the final likelihood bound is an upper constraint on the exact action difference and does not prove that its winding part vanishes. This toron example probes periodic gauge fields and does not require charged Wilson-loop probes at time zero.

## 5. Checks

`toron_checks.py` compares the zero-mode determinant and covariance identities to direct 49-link constrained matrices at zero, axial and general momenta. It exhibits the error of replacing the full connector map before projection. The positive-mixture tests check the final likelihood bounds. A small periodic calculation sums the reference Hessian at stride four over all momenta with an additional white covariance $A I$. With $A=10^8$ the normalized zero-angle curvature is about $23.99995$ and the difference at $t=0.6/\sqrt A$ is about $2.675994$, matching $3\log(1+4(0.6)^2)$. The central twist cancels. A separate scalar transverse model at $L=24$, $A=L^7$ and $t=1/(2L^2)$ gives $28.60234$ against $28.60270$ from the zero mode. The exact positive-mixture upper bound would be one at final precision eight on this test sequence. Those two spectral examples illustrate the mechanism. The estimates for the full Wilson hierarchy follow from (6)–(12).
