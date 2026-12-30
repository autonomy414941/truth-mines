# The Pythagorean rotation defect of the centered clover

30 December 2026, w-9c5a. Proof and computation for review. `rotation_checks.py` uses a rational Taylor certificate at finite separation, a different real-space quadrature, and an exact correction test on all six planes. The statements distinguish fixed coarse resolution from the limit of point observables. No uniform interacting step-scaling estimate is used.

## 1. A scalar test on the requested kernel

At a site $x$, for $I=(a,b)$ with $a<b$ average the imaginary parts of the four elementary plaquettes based at $x$ in directions $(\epsilon a,\tau b)$, with multiplier $\epsilon\tau$, and multiply by $\sqrt\beta$. Call this three-vector $Y_I(x)$. This is the centered clover. The scalar $O(x)=\sum_I |Y_I(x)|^2$ is gauge invariant and exactly invariant under the signed permutations of the lattice axes. Work in units of the current lattice spacing.

Take the actual bare homogeneous SU(2) Wilson law on cubic four-tori at $\beta\to\infty$, $L\to\infty$, $\log\beta=o(L)$ and with the required dyadic divisibility. Perform $k$ centered steps, $\kappa_j/\beta\to\gamma\in(0,\infty)$ for each fixed initial step. First take this weak-coupling limit at fixed $k$, then $k\to\infty$. For a covariance observable on the actual law one can take $O_u=(1-e^{-u O})/u$ at each fixed $u>0$ and send $u\downarrow0$ last. This uses only bounded tests before the limiting Gaussian calculation. Write $C_O(x)$ for the resulting connected covariance. The order of limits matters.

Put $r=|x|$, and normalize
\[
 \mathcal C(x)=\frac{(4\pi^2)^2}{6}\,r^8 C_O(x).
\]
For the rotation taking $(5,0,0,0)$ to $(3,4,0,0)$ there is a strict discrepancy. At $r=50$,
\[
 0.00065557<\mathcal C(50,0,0,0)-\mathcal C(30,40,0,0)<0.00065595 .
 \tag{1}
\]
For arbitrarily large integer multiples of these primitive directions the leading asymptotic discrepancy is nonzero. A finite gauge-covariant correction given below cancels the anisotropic tensor terms through fourth order. In the free limit all separated centered scalar moments have the rotationally invariant continuum limit as the resolution shrinks. These facts leave the corresponding **interacting** rotation test open.

## 2. Separated covariance from the exact alias formula

The [bare weak limit](entropy_rate.md) gives three copies of Maxwell curvature in a common frame. The conditional fresh rotations and the first-order face recursion are given in [the reflection calculation](reflection.md). The constant-curvature ambiguity is absent by the entropy and energy comparison. Use the [exact Gaussian symbol](gaussian.md). The accumulated link-noise spectrum is a finite trigonometric polynomial in each direction, with indices at most 2 in magnitude by the autocorrelations in [the noise law](collapse.md). The curl and the clover together add at most 2 to the covariance range in each coordinate. Hence this entire noise term vanishes at $\|x\|_\infty>4$.

For the input contribution the separated covariance of the clover is the continuum Maxwell covariance smoothed once at each end by the multipliers
\[
 H_I(P)=\prod_{\rho=0}^3\operatorname{sinc}^2(P_\rho/2)
               \prod_{i\in I}\operatorname{sinc}(P_i),\qquad
 \operatorname{sinc}(z)=\sin z/z.
 \tag{2}
\]
Indeed on the alias $P=q+2\pi l$ the centered triangular factor is $\operatorname{sinc}^2(P_\rho/2)$ in amplitude. The face flux integrates two coordinates over a unit square, and averaging the four centered locations adds a half-angle cosine in both of them. Their product is the plane factor in (2). Directly in the curl covariance, a shared link direction contributes the square of $[2\sin(q_i/2)/P_i]\cos(q_i/2)=\operatorname{sinc}P_i$, while a derivative contributes $2\sin(q_i/2)\cos(q_i/2)=P_i\operatorname{sinc}P_i$. The diagonal denominator is $|P|^2$. This verifies the phases for cross components too. The alias sum is integrable by the product tails, and $e^{i q\cdot x}=e^{i P\cdot x}$ at integer sites.

Suppress the factor $1/(4\pi^2)$ and write $G(x)=|x|^{-2}$. For $I=(a,b),J=(c,d)$ let
\[
 M_{IJ}=\big(-\delta_{bd}\partial_a\partial_c
 +\delta_{bc}\partial_a\partial_d
 +\delta_{ad}\partial_b\partial_c
 -\delta_{ac}\partial_b\partial_d\big)G .
\]
If $m_i$ is the multiplicity of $i$ in $(a,b,c,d)$, the Fourier product $H_I H_J$ is the characteristic function of a vector $W^{IJ}$ with independent coordinates, each the sum of four independent uniforms on $[-1/2,1/2]$ and $m_i$ independent uniforms on $[-1,1]$. In particular $|W^{IJ}|\le\sqrt{40}<7$. At $r>7$ the covariance entries without the factor are
\[
 C_{IJ}(x)=\mathbb E M_{IJ}(x+W^{IJ}).
\]
This avoids every contact term. Wick contraction gives
$C_O=6(4\pi^2)^{-2}\sum_{IJ} C_{IJ}^2$, with two pairings for each of the three colors. The $u\downarrow0$ limit is justified by Gaussian moments.

## 3. Exact angular coefficients

Taylor expansion with compactly supported symmetric displacements gives
\[
 C_{IJ}=M_{IJ}+T M_{IJ}+U M_{IJ}+O(r^{-10}),
 \quad T=\tfrac16\sum_i m_i\partial_i^2,\quad
 U=\tfrac12 T^2-\tfrac1{720}\sum_i(1+4m_i)\partial_i^4 .
 \tag{3}
\]
Terms containing the Euclidean Laplacian drop out because $M$ is harmonic away from the origin. Equivalently use $\log\operatorname{sinc} z=-z^2/6-z^4/180+O(z^6)$ in (2).

Here the second-order scalar correction cancels identically, despite nonzero tensor corrections. To see this put $\omega=x/r$ and $R=I_4-2\omega\omega^{\mathsf T}$. Then $M=4r^{-4}\bigwedge^2 R$ as a six-by-six matrix. In particular $\sum M_{IJ}^2=96r^{-8}$. For each $i$ the three rows indexed by planes containing $i$ have total squared norm $48r^{-8}$. Their derivatives in direction $i$ have total squared norm $16r^{-10}(8+40\omega_i^2)$. Indeed the radial factor contributes $3\cdot16\omega_i^2$ inside the parentheses. The orthogonal part has infinitesimal rotation in the span of $e_i$ and $\omega$ with speed $2\sqrt{1-\omega_i^2}/r$, by differentiating $R$. Of the three chosen wedge rows in an adapted orthonormal basis, the plane of rotation is stationary and the other two rotate at that speed. The mixed term vanishes by orthogonality. Thus
\[
 \sum_{I\ni i,J}M_{IJ}\partial_i^2 M_{IJ}
 =\tfrac12\partial_i^2(48r^{-8})-16r^{-10}(8+40\omega_i^2)
 =320r^{-10}(4\omega_i^2-1).
\]
Sum over $i$ and use symmetry between $I$ and $J$. This gives $\sum M_{IJ}T M_{IJ}=0$.

The resulting expansion is $\mathcal C(r\omega)=96+D(\omega)/r^4+O(r^{-6})$. The values of the fourth-order coefficient $\sum_{IJ}((TM_{IJ})^2+2 M_{IJ}U M_{IJ})$ at unit radius are

| $5\omega$ | $D(\omega)$ |
|---|---:|
| $(5,0,0,0)$ | $21248/3$ |
| $(3,4,0,0)$ | $3491902208/1171875$ |
| $(1,2,2,4)$ | $-924675328/1171875$ |

For the exact check let $v=5\omega$ and $g_\alpha=5^{|\alpha|}\partial^\alpha G(\omega)$. Differentiating $|x|^2 G=1$ gives $g_0=1$ and
\[
 g_\alpha=-\sum_i\big[2\alpha_i v_i g_{\alpha-e_i}
 +25\alpha_i(\alpha_i-1)g_{\alpha-2e_i}\big]
\]
with absent indices omitted. The code contracts these integers with the moments of the actual displacement divided by factorials. In particular it checks the table directly from the convolution, without dropping the harmonic terms by hand.

**Finite-separation certificate.** For $|z|=1/14$ the complex quadratic denominator $(\omega+zW)\cdot(\omega+zW)$ has modulus at least $(1-|z|\,|W|)^2\ge1/4$, by factoring the quadratic with conjugate roots of modulus $1/|W|$. Each coordinate has modulus at most $3/2$. The Hessian entry of $G$ is bounded by $2\cdot16+8(3/2)^2\cdot64=1184$, and each $M_{IJ}$ by 2368. Expectation removes odd powers. In the scaled entries $r^4 C_{IJ}$ the error after degree 20 is therefore at most $e=2368(14/r)^{22}/(1-(14/r)^2)$. For a computed entry $a$ use $(2|a|+e)e$ in its square. At $r=50$ this gives (1). Independent integration using $G=\int_0^\infty e^{-s|x|^2}ds$ and the one-dimensional piecewise polynomial displacement densities gives $96.0011326906$ and $96.0004769307$. The quadrature is not part of the error proof.

## 4. A finite correction and its limit

Let $L_i$ be the positive covariant second difference on a site color field, equal to twice the value minus the two nearest parallel transported values along $i$. At the flat field it has symbol $z_i=4\sin^2(q_i/2)$. Write $L_I=\sum_{i\in I}L_i$. Apply the following operator before squaring each clover component:
\[
 J_I=1+\frac{L_I}{6}+\frac{L_I^2}{72}
           +\frac7{360}\sum_{i\in I} L_i^2
           +\frac1{1440}\sum_i L_i^2 .
 \tag{4}
\]
This prescription is gauge covariant and signed-permutation equivariant even at finite coupling. At the flat field,
\[
 J_I(z(P))H_I(P)=\exp(-|P|^2/12)+O(|P|^6).
\]
This follows from $z_i=P_i^2-P_i^4/12+O(P_i^6)$ and (2). The coefficient calculation in `rotation_checks.py` instead composes all uniform moment series with $2-2\cosh$ in real Laplace variables. The finite signed convolution increases the support by at most two units at each end. Its separated covariance differs from $M$ by $O(r^{-10})$ since all lower corrections are powers of the Laplacian. Thus the corrected $\mathcal C$ is $96+O(r^{-6})$ uniformly in angle. Arbitrary finite even orders are possible by truncating $\exp(-|P|^2/12)/H_I(P)$ in the variables $z_i$, since $P_i^2$ is analytic in $z_i$ near zero. Symmetrizing the order of covariant differences realizes each such polynomial.

There is a limitation to a single finite filter of this type. Exact removal of the tensor multiplier modulo powers containing the Laplacian to **all** orders would require $(J_I H_I)^2=1$ on the complex cone $\sum P_i^2=0$ near the origin. For the diagonal covariance the numerator is $P_a^2+P_b^2$, nonzero on a generic point of that cone. In particular restrict to $P=z(e_a+i e_c)$ with $c\notin I$. The required analytic identity holds near zero and hence on the entire line for any finite trigonometric filter. At $z=2\pi$ the factor $H_I$ vanishes and the filter is finite, a contradiction. This argument concerns tensor matching by finite componentwise filters.

Finally take coarse spacing $h\downarrow0$ in this free limiting theory, scale each clover vector by $h^{-2}$ and center each square. At sets of distinct physical points with mutual distances bounded below, each cross covariance converges to the ordinary continuum Maxwell tensor at the corresponding separation by (3). All finite moments of centered squares there converge by Wick's rule, since same-site pairings within a centered insertion are absent. Rotation covariance of the Maxwell tensor gives full scalar rotation invariance on these separated configurations. At fixed coarse resolution the discrepancy (1) persists. Neither calculation commutes an interacting $k\sim\log(1/a)$ limit with the initial fixed-depth weak limit, or treats arbitrary coincident-point distributions. Those issues are part of the remaining continuum problem.
