# Which frequencies enter the identity?

Use [the setup and equations (1)–(4)](Weighted.md). All algebra here is complex bilinear, including the dot product of covectors using $F^{-1}$. Write $n$ for the unit normal covector $d\rho$, $p=(\sigma,\xi)$ for a real covector $\sigma n+\xi$ with zero $t$ component, and $\langle p\rangle=\sqrt{1+|p|_{\rm Eucl}^2}$. Identify $p$ with $p/\langle p\rangle$ in the open unit ball, adjoining the unit sphere of directions $\omega$ at infinity.

Define
$$
 P=an+\mathrm i p,\qquad Q=an+\mathrm i(\nu-p),\qquad
 Z_d(p)=\langle p\rangle\,\widehat Y(p/d).
$$
Use the Fourier transform unitary in $\rho$ with exponential $e^{-\mathrm i\sigma\rho/d}$ at frequency $\sigma/d$ and normalized coefficients on the torus. Use measure $d\mu_d$ given by Lebesgue measure $d\sigma/d$ in the normal frequency and counting measure on $\xi\in d\mathbb Z^3$. Pass to any subsequence giving a weak star limit on the closed ball
$$
 d\Gamma=\lim Z_d(p)\otimes Z_d(\nu_d-p)\,d\mu_d(p). \tag{1}
$$
Such subsequences always exist by Cauchy–Schwarz and the $H^1_d$ bound. The factors in (1) are covariant symmetric tensors. There is **no conjugate** in this correlation at a possibly nonzero sum frequency. It can vanish even for normalized $Y$.

For forms $A,B$ write $\mathcal B(P,Q)[A,B]$ for the coefficient of $yz$ in $\operatorname{Ric}(F+y A e^{P\cdot X}+z B e^{Q\cdot X})$ at the coordinate origin $X=0$. The exponents here denote evaluation of covectors on coordinates. Extend bilinearly to act on tensor products by linear contraction. Equation (4) of Weighted becomes
$$
  \int \mathcal C(p)\,d\Gamma=0,\qquad
  \mathcal C(p)=\frac{\Pi_\nu\mathcal B_{\rm tan}(P,Q)}{\langle p\rangle\langle\nu-p\rangle},
 \qquad
  \mathcal C(\infty\omega)=\Pi_\nu\mathcal B_{\rm tan}(\mathrm i\omega,-\mathrm i\omega). \tag{2}
$$
Indeed the angular coefficient and radial integral of a product use the reflected second frequency $\nu_d-p$. The symbol is homogeneous of total degree two in the two exponents together. Divide the entire expression by the product of brackets, since both derivatives may hit one input. This quotient is continuous up to the sphere, and replacing $\nu_d$ by $\nu$ gives uniform convergence there and on the interior. These facts also justify (2) for the second angular derivatives by the integration by parts in Weighted.

## 1. Localization on both factors

The principal Ricci symbol in derivative rather than frequency notation is
$$
 2\mathcal R(U)H
  = U\odot H(U^\sharp,\cdot)-(U\cdot U)H-U\otimes U\operatorname{tr}_F H, \tag{3}
$$
where $\odot$ is the **sum** of the two products. The density of $\Gamma$ with respect to its total variation takes values in
$$
  \ker\mathcal R(P)\otimes\ker\mathcal R(Q)
$$
in the interior, and in the tensor product of two kernels at $\omega$ on the sphere. Both factors are also Gaussian tensors, i.e. they vanish upon insertion of $\partial_\rho$.

To see this, freeze the coefficients of the weighted linearization in (3) of Weighted, including the shift by $\psi'_d n$. This gives
$$
 \|\mathcal R(dD+a n)Y\|_{H^{-1}_d}=o(1).
$$
In fact for a second-order term integrate once by parts against a bounded $H^1_d$ test. The difference in the principal coefficient multiplies a concentrating $dDY$, and differentiation of the coefficient costs $O(d)$. The first and zeroth order terms obey the same conclusion directly. Here the conjugation shift is included even in terms with no remaining derivatives. Fourier transformation now gives $\mathcal R(P)Z_d/\langle p\rangle^2=o_{L^2(d\mu_d)}(1)$. Its matrix multiplier is continuous on the closed ball. The same holds on the second factor after reflection, with $\nu_d\to\nu$. Cauchy–Schwarz proves the two kernel restrictions on the vector measure.

For nonnull $U$ every kernel element has the form $U\odot v$ by (3). For null nonzero $U$, the condition is $H(U^\sharp,\cdot)=U\operatorname{tr}_F H/2$. If $U_\rho\ne0$, Gaussian form excludes nonzero pure gauges and requires trace zero and transversality in the null case. Consequently, at finite $p$ a contribution requires $P^2=Q^2=0$ and both tensors tangential transverse trace free. Equivalently,
$$
 \sigma=0,\qquad \xi=\nu/2+\ell,\qquad
 \ell(T)=\ell(\partial_\rho)=0,\qquad
 \ell\cdot\ell=\ell\cdot\nu=0. \tag{4}
$$
The space of tangential covectors orthogonal to $\nu$ annihilating $T$ is a Lorentzian plane. Thus $\ell$ lies on either of two real null lines, including their intersection at zero.

For such a finite pair, the mixed contracted Bianchi identity gives
$$
 S((P+Q)^\sharp,\cdot)=\tfrac12(P+Q)\operatorname{tr}_F S,\qquad
 S=\mathcal B(P,Q)[A,B].
$$
The two linear Ricci tensors are zero, so no first variations of the connection or inverse metric contribute. Since $P+Q=2an+\mathrm i\nu$ is null, use a dual null vector in the complexified plane of $n,\nu$ with pairing one. The trace contributed by this plane already equals the whole trace. The transverse block is therefore trace free and $\Pi_\nu S_{\rm tan}$ is exactly this block. For $\ell=0$ it vanishes by the parallel-wave formula below.

## 2. The limit at infinity

For any nonzero real null $\omega$ write $E_\omega=\ker\omega/\mathbb R\omega^\sharp$, using the spacetime metric. This is a Euclidean three-space. Kernel tensors in (3) restrict to well-defined trace-free forms on $E_\omega$, denoted $A_s,B_s$. The trace statement follows by the same null-pair calculation as above. After choosing a dual null vector they split into these screen forms extended by zero on the null pair and pure gauges $\omega\odot v$. Indeed their difference vanishes on $\ker\omega\times\ker\omega$.

For opposite frequencies the mixed Ricci symbol at infinity vanishes on a gauge in either factor as long as the other lies in the linear kernel. This holds also for nonnull $\omega$. Differentiate covariance of Ricci under the flow of a vector proportional to $e^{\mathrm i\omega\cdot X}$, acting on $F+z B e^{-\mathrm i\omega\cdot X}$. The right hand side is the Lie derivative of the zero linearized Ricci tensor. The mixed variation of the metric on the left is constant, so its linearized Ricci tensor vanishes too. The calculation extends to complex vector fields by linearity.

It remains to take the two screen forms. In coordinates adapted to a null pair and the screen the Ricci tensor of a varying screen metric $G(v)$, $v=\omega\cdot X$, is
$$
 \left(-\tfrac12\operatorname{tr}(G^{-1}G'')
 +\tfrac14\operatorname{tr}(G^{-1}G'G^{-1}G')\right)\omega\otimes\omega .
$$
See [the Christoffel computation](../ResonantTransfer/Propagation.md#3-frozen-parallel-waves), valid also for a complex null covector. Thus at opposite imaginary exponents
$$
 \mathcal B(\mathrm i\omega,-\mathrm i\omega)[A,B]
    =-\tfrac12\operatorname{tr}(A_s B_s)\,\omega\otimes\omega \tag{5}
$$
on the null cone, with indices raised by the screen metric. For two parallel finite inputs in (4), use instead the common null covector $an+\mathrm i\nu/2$ and the tangential transverse block. The output is longitudinal and its projection vanishes.

Write $d\tau$ for the contraction of the boundary part of $d\Gamma$ with $\operatorname{tr}(A_s B_s)$ on the null cone, zero elsewhere. It is a finite complex measure. The contraction is independent of the dual null vector, and smooth choices are available locally on the compact set of null directions. In particular (5) contributes zero to (2) when tested on $(T,V)$ for any $V$. The vector $T$ is orthogonal to $\nu$ and annihilated by every $\omega$ here. This observation does not require a propagation theorem for the measure.

## 3. Additional localization of the stress

In fact the measure in (5) satisfies
$$
 \operatorname{supp}\tau\subset
 \{\omega:\omega^2=0,\ \omega_\rho=0,\ \omega\cdot\nu=0\}. \tag{6}
$$
To prove this use the density form of the linearized Einstein operator in (3) of Weighted. The unweighted operator $L$ is formally symmetric for the bilinear integral pairing of variations with densities, by equality of the mixed variations of the Einstein–Hilbert integral. In detail the first variation in a covariant direction $H$ is $-\sqrt{|\det g|}G^{ij}H_{ij}$ up to a divergence, by varying the determinant and inverse metric and using $\delta\operatorname{Ric}_{ij}=\nabla_k\delta\Gamma^k_{ij}-\nabla_j\delta\Gamma^k_{ik}$. Use compactly supported variations in $\rho$ and integrate per period in $t$ for $t$-independent fields. To work on the whole line put fixed compactly supported cutoffs on both sides of $L$, equal to one on a neighborhood of the support of $\chi$. Extend the phase smoothly outside. Thus $L_\psi^t=L_{-\psi}$, with transpose for the bilinear pairing.

Let $\mathcal E(U)$ be the frozen principal symbol of $L$ in derivative notation. It is (3) with trace reversal, both indices raised, and the density factor. It is symmetric, has the same kernel as $\mathcal R(U)$, and kills every $U\odot v$ for all $U$. For a smooth scalar function $\beta$ on the closed ball set
$$
 b(p)=\langle p\rangle\beta(p/\langle p\rangle),\quad
 A_d=e^{-\mathrm iK\cdot x}b(dD/\mathrm i).
$$
The multiplier and its transpose, with or without the frequency shift, map $H^1_d$ boundedly to $L^2$. Testing (3) of Weighted from the two sides therefore gives
$$
 \int Y\cdot (L_{-\psi} A_d-A_d L_\psi)Y=o(1). \tag{7}
$$
Here the scalar multiplier acts componentwise on both tensors and tensor densities. No bound on unscaled higher derivatives of $Y$ is used.

For precision, after factoring out $e^{-\mathrm iK\cdot x}$ the operator in (7) is
$$
 \big(L_{-\psi}(dD-\mathrm i\nu_d)-L_\psi(dD)\big)b(dD/\mathrm i)
        +[L_\psi,b(dD/\mathrm i)] .
$$
The notation means translation of every scaled derivative, leaving coefficients unchanged. The commutator is $O(d)$ from $H^1_d$ to $H^{-1}_d$. To verify this, write the second-order part in divergence form using scaled derivatives. They commute with the multiplier. Each coefficient commutator is $O(d)$ on $L^2$ because $b$ is uniformly Lipschitz and the unscaled Fourier transform of the smooth compactly supported coefficient in $\rho$ has uniformly integrable first moment. This gives the bound by convolution, including all lower terms. The outside frequency shift is bounded on $H^{\pm1}_d$.

The difference inside the parentheses has order at most one in scaled derivatives, since the second-order parts cancel. Move one derivative by parts onto the first $Y$ and the exponential when present, at a cost $O(d)$ for derivatives of coefficients. Concentration of the first factor permits freezing all coefficients at zero, using only boundedness of $b(dD/\mathrm i)Y$ in $L^2$. The shifted terms from the principal symbol survive, while differences from scaled lower terms are $O(d)$. Hence (7) gives the integral against (1) of the bilinear symbol
$$
 \frac{b(p)}{\langle p\rangle\langle\nu-p\rangle}
 B\cdot\big(\mathcal E(-Q)-\mathcal E(P)\big)A . \tag{8}
$$
This integral is zero. As before the symbol extends continuously to the sphere, uniformly as the parameters converge. The difference is affine in $p$. At finite frequencies the integrand vanishes on the two kernels, using symmetry and evenness. On the sphere it is
$$
 \beta(\omega)\, B\cdot D\mathcal E(\mathrm i\omega)[-2an-\mathrm i\nu]A .
$$
The derivative pairs to zero with any gauge in either slot on the kernel, by differentiating $\mathcal E(U)(U\odot v)=0$ and using symmetry. For screen representatives at a null covector only the derivative of $-U^2 A/2$ in (3) contributes, since both inputs are transverse and trace free. Up to the nonzero common density and sign this gives
$$
 \beta(\omega)(\omega\cdot\nu-2\mathrm i a\omega_\rho)\,\operatorname{tr}(A_s B_s).
$$
Arbitrary $\beta$ and $a>0$ prove (6). In particular the effective stress at infinity is carried by the same two null lines as the offsets $\ell$ in (4). Raw gauge correlations need not have this support.

The same argument with **only the test shift** set to zero, retaining $\psi_d$, applies to the unshifted energy measure built from $Z_d(p)\otimes\overline{Z_d(p)}$. The finite kernel condition then requires just $\sigma=0$ and $\xi^2=a^2$. The stress of the boundary part is nonnegative and supported on $\omega^2=\omega_\rho=0$. This last support does not by itself restrict $\omega\cdot\nu$.
