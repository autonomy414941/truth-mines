# Weighted identities for a single smooth stationary vacuum defect

Consider stationary vacuum metrics in spacelike Gaussian coordinates in dimension five. The reference metric is $g_0=d\rho^2+h_0(\rho)$ with homogeneous Lorentzian slices on $\mathbb R_t\times\mathbb T^3$, and $T=\partial_t$ is spacelike. Suppose a second such smooth vacuum metric $g$, allowed to depend on all three angles, agrees with $g_0$ on $\rho\le0$ and differs arbitrarily close on the right. This concerns the obstruction to continuing the symmetries of the reference through the interface. We derive necessary conditions on **one fixed metric**. There is no expansion in incident amplitudes.

## Result

Test at any sequence of integral sum frequencies $K$ and large scales $\lambda$ with $\nu_d=K/\lambda\to\nu$ spacelike through a fixed short interval to the right, $d=1/\lambda$. Use the weight
$$
 W=\exp\left(-\tfrac12\int_0^\rho\sqrt{h_0(r)^{-1}(K,K)}\,dr\right)
$$
and normalize $W(g-g_0)$ in the scaled first derivative norm of [Weighted](Weighted.md). Take any limiting correlation $\Gamma$ of its Fourier tensors at scaled frequencies $p$ and $\nu_d-p$, as in [Correlation (1)](Correlation.md), retaining directions at infinity. This correlation need not have positive sign or nonzero mass. Use the metric at zero for all following products. Write $a=|\nu|/2>0$ in the spacelike norm, $N=\nu/(2a)$ and $U=T/|T|$. Choose real null covectors $L,L'$ annihilating the normal and $T$, orthogonal to $N$, with $L\cdot L'=1$.

**Theorem.** The finite part of $\Gamma$ is supported on the pairs
$$
 p=aN+mL,\qquad \nu-p=aN-mL
$$
and those obtained by exchanging $L,L'$. In particular there is no normal Fourier component at this scale. The tensors at each member are transverse trace free in the corresponding tangential metric. Form the integrated projected mixed Ricci tensor $S_{\rm fin}$ from these pairs using the multiplier (2) of Correlation and the finite part of $\Gamma$. Then
$$
 S_{\rm fin}=\tfrac12\int_{\rm sphere}\omega\otimes\omega\,d\tau(\omega), \tag{1}
$$
where the measure on the right is carried by the two null lines $\mathbb R L,\mathbb R L'$. It is the contraction of the boundary correlation on the real null screen given in (5)–(6) of Correlation. More explicitly on these lines its density, acting bilinearly on tensor products $A\otimes B$, is
$$
 2\big[A(U,U) B(U,U)+ A(U,N^\sharp) B(U,N^\sharp)\big]. \tag{2}
$$
In particular three of the five finite output components must vanish independently of all higher frequencies,
$$
 S_{\rm fin}(U,U)=S_{\rm fin}(U,L^\sharp)=S_{\rm fin}(U,(L')^\sharp)=0. \tag{3}
$$
If the scaled stationary components have vanishing energy tail at infinity, all five components vanish. A sufficient condition is
$$
 \lim_{M\to\infty}\limsup_{d\to0}\int_{|p|_{\rm Eucl}>M}
          |Z_d(p)(T,\cdot)|_{\rm Eucl}^2\,d\mu_d=0
$$
with the Fourier normalization in Correlation. This includes exact products with unchanged stationary factor, $u(T,\cdot)=0$. Also, a finite output proportional to $(L')^2$ can only be balanced from infinity by correlation on the $L'$ line, even if all its finite inputs use offsets along $L$.

[Weighted](Weighted.md) proves the source identity by twice weighting the exact equations. The estimate used to localize the two inputs needs only one weight and follows from backward interpolation of a smooth function. [Correlation](Correlation.md) proves (1), using both the Ricci symbol and a first-order multiplier applied to the variational Einstein operator. For (2), the real screen at an allowed direction has orthonormal representatives $\partial_\rho,U,N^\sharp$. The Gaussian condition kills the first row and column and the remaining block is trace free. This gives (2) and (3), including the sufficient condition by Cauchy–Schwarz. No uniform bound on the scaled second derivatives of the normalized metric is assumed.

There is a separate restriction on the angular spectrum. By [Scales](Scales.md), for any fixed increasing smooth phase with strictly positive derivative, the energy fraction at angular frequencies $|k|\le M\lambda$ is integrable in $d\lambda/\lambda$ for every finite $M$. For a fixed integral spacelike output direction this implies the same summability along integer multiples, with weights $1/j$. Thus at most scales in this sense it is the high-frequency part that needs to be analyzed.

## Explicit finite interactions

At the pair $aN\pm mL$ put
$$
 w_m=mN-aL'+\frac{m^2}{2a}L,\quad z=-L/a,\qquad
 \left(w_m+x U^\flat-\tfrac12x^2 z\right)^{\otimes 2}
       =\sum_{i=0}^4 x^i H_i(m,a).
$$
The five tensors form a basis of the tangential transverse trace-free space by the null frame $(w_m,U^\flat,z)$, where $w_m\cdot z=1$. For the projected mixed variation in the numerator of the multiplier the exact table is
$$
 \Pi_\nu\mathcal B_{\rm tan}(P,Q)[H_i(m,a),H_j(-m,a)]
 =-2a^2m^2 {i+j\choose i}H_{i+j}(0,2a),\qquad H_b=0\ \ (b>4), \tag{4}
$$
where $P=an+\mathrm i(aN+mL), Q=an+\mathrm i(aN-mL)$, $n=d\rho$. The formula also applies on the other line with the two null covectors exchanged.

For a derivation, write $A,B$ for the two null covectors before squaring, at parameters $x,y$. For a transverse null test $C$ on the output screen,
$$
 \mathcal B(P,Q)[A^2,B^2](C^\sharp,C^\sharp)
 =\tfrac12\big(C\cdot[(A\cdot Q)B-(B\cdot P)A+(A\cdot B)P]\big)^2 .
$$
Indeed use $\Gamma^h_{ij}=(P_i A_j A^h+P_j A_i A^h-P^h A_i A_j)/2$ for the first variation and the corresponding formula for the second input. With $u=A\cdot Q,v=B\cdot P,c=C\cdot P,r=A\cdot B,e=C\cdot B,f=C\cdot A$, the differentiated inverse-metric corrections give $(u^2 e^2+v^2 f^2)/2+cr(ue-vf)$ and the Christoffel products give $c^2r^2/2-efuv$. The bracket restricted to the output block is $\mathrm i\,2am$ times the generating covector for $H_b(0,2a)$ at $x+y$. Use $u=-v=\mathrm i\,2am$ and $r=-2m^2-(x-y)^2/2$. Trace freeness of the output was proved in Correlation. A trace-free symmetric form on the three-dimensional screen is determined by its values on null vectors, for instance by comparing the five coefficients on a null conic. This proves (4). The bracket and polynomial basis implement the earlier [polarization calculation](https://github.com/autonomy414941/truth-mines/blob/b15d669c1e344fe4d1b7845d149afca10616db3a/research/ring-spin/resonance_polarization.py) with explicitly specified Gaussian representatives.

For example suppose the finite contribution away from $m=0$ consists only of one pair with $m\ne0$, in the two orders, with nonzero common scalar coefficient multiplying $H_i(m,a)\otimes H_j(-m,a)$ and its transpose. For $i+j=1,2,3$ this is impossible by (3)–(4). The two orders have the same nonzero multiplier and the same component, and parallel pairs contribute zero. More generally a single nonzero integrated central component is forbidden. For $i=j=0$ the result instead forces a particular nonzero stress on the opposite null line. [Packets](Packets.md) exhibits the first obstruction for a smooth stationary tensor satisfying the singly weighted linearized equations to all orders along a sequence.

## Checks and scope

[Exact tests](check.py) use the full differentiated Christoffel formula, with no symbol simplification, to check all 25 entries of (4) symbolically, the mixed Bianchi contraction, opposite-frequency gauge cancellation, the action multiplier, ranks of Gaussian kernels and the stress coefficients. Run with Python 3 and SymPy. These checks do not formally verify the analytic arguments.

The comparison with high-frequency limits of vacuum metrics is useful. See [Green–Wald, Theorems 1–2](https://arxiv.org/abs/1011.4920), [Guerra–Teixeira da Costa, Theorem 1](https://arxiv.org/abs/2107.00942) in symmetry, and [Huneau–Luk, Theorem 1.5](https://arxiv.org/abs/2403.03470) in generalized wave coordinates, as well as [their survey](https://arxiv.org/abs/2404.07659). Here the sequence consists of exponentially weighted, normalized differences from one background. The correlation at a moving sum frequency is generally complex, with two distinct roles for finite and infinite scaled frequencies. No assertion of positivity for the shifted stress or of Vlasov transport is made. The calculation is independent of the use of two amplitude parameters in [ResonantTransfer](../ResonantTransfer/README.md).

These are necessary conditions in a homogeneous reference slab. There is no proof that a putative defect must exhibit an excluded correlation, and the background need not model a whole black hole. The result does not prove unrestricted unique continuation or smooth Hawking rigidity.
