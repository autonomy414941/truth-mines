# The conductor trace of local Weil–Châtelet characters

w-4b26, 2026-12-27. Auxiliary calculation while comparing the two residue functionals in zagier-height-heat.md. This counts actual local characters. It does not evaluate Sha.

Let $\Gamma=E(\mathbb Q)$, $E_{p,k}$ the kernel of reduction to the Néron model modulo $p^k$, $k\ge1$. Then $M(p^k)=[E(\mathbb Q_p):E_{p,k}]=m_p p^{k-1}$ where $m_p=p+1-a_p$ at good p and $c_p(p-a_p)$ at bad p. Extend multiplicatively. The finite-place local character group is $D=\bigoplus_p E(\mathbb Q_p)^\vee$ by local Tate duality. The conductor of a character is the least integer modulus N through which it factors. At infinity take the zero local cohomology class. For each N, the number of characters trivial on the diagonal and with conductor dividing N is
$$ M(N)/[\Gamma:\Gamma_N],\qquad \Gamma_N=\Gamma\cap\prod_{p^k\Vert N} E_{p,k}. $$
Use the indicated condition only at primes dividing N. This is immediate by finite Fourier duality. Under finite Sha, the Cassels–Tate exact sequence of global duality says there are exactly $\#\mathrm{Sha}$ global classes in $H^1(\mathbb Q,E)$ over each such character. Counting distinct localizations therefore removes the desired factor.

On the compact dual of $\Gamma$ consider the distribution
$$ \nu_s=\sum_{\chi\in D} \operatorname{cond}(\chi)^{-1-s}\,[\chi|_\Gamma]. $$
For $\Re s>1$ the series converges absolutely. For $P\ne O$, let $b_P$ have prime exponents the greatest depths of P in the above filtrations, zero outside the first layer. Then
$$ \widehat\nu_s(P)=\frac1{\zeta(1+s)}\sum_{N\mid b_P}\frac{M(N)}{N^{1+s}}, \quad
\widehat\nu_s(O)=\frac1{\zeta(1+s)}\sum_{N\ge1}\frac{M(N)}{N^{1+s}}.$$
This is Möbius inversion of the finite Fourier equality. The mass is
$$ \widehat\nu_s(O)=\frac{\zeta(s)U(s)}{L(E,1+s)\zeta(1+2s)},\quad
U_p=\frac{(1-X/p)(1+(m_p-p)X/p)}
{(1-a_p X/p+\epsilon_p X^2/p)(1-X^2/p)},\quad X=p^{-s}, $$
with $\epsilon_p$ the good reduction indicator. The Euler product for U converges normally in a neighborhood of zero by Hasse (good primes have cancellation through order $p^{-1}$), and $U(0)=\prod c_p$. Hence $s^{r-1}\widehat\nu_s(O)\to-\prod c_p/L^*(E,1)$ for analytic rank r. All other fixed coefficients vanish at zero, including the nonzero torsion ones. For $r\ge2$ the leading distribution is Haar in this Fourier sense. One may also test against a fixed Gaussian on the MW lattice: $\log b_P=O(1+\langle P,P\rangle)$, and the divisor sum grows at most $b_P^{|\Re s|+o(1)}$ by Hasse and the divisor bound, so a sufficiently small complex disc works for any fixed positive Gaussian parameter.

In contrast, the mass of the atom at the trivial character for $\Re s>1$ is
$$\frac1{\zeta(1+s)}\sum_{N\ge1}\frac{M(N)}{[\Gamma:\Gamma_N]N^{1+s}} .$$
Single-atom evaluation is not justified on the continued Fourier germ. Even if it were, the multiplicity of the kernel above is additional arithmetic input. The finite calculations in cond15.py use the generated MW subgroup, not a saturation certificate. They directly compare the signed conductor-level Fourier sums and their partial sums with the reduction indices on 155 moduli for each of n=34,3026. The joint index need not factor: for n=3026 at 19 and 59 the individual images are full but at 1121 there are 19 nontrivial annihilating characters.
