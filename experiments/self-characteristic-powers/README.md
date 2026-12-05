# Positive-definite powers and generators of self-characteristic densities

Nosratinia conjectured that the positive square root of \(p/2\) is positive definite for every probability density \(p\) equal to its Fourier transform. The strictly positive density
\[
p(x)=e^{-y^2/2}(1-y^2+y^4/3),\qquad y=\sqrt{2\pi}\,x ,
\]
is a counterexample. It also rules out the alternative proposed in the same paper: no real positive-definite function \(g\) generates this density as a positive multiple of \(g^2+\widehat{g^2}\). Allowing complex positive-definite \(g\) and using \(|g|^2\) gives the same obstruction. [Nosratinia, *Self-characteristic distributions*, J. Franklin Inst. 336 (1999), 1219–1224, Propositions 1 and 2 and the question immediately following](https://personal.utdallas.edu/~aria/papers/jfi98.pdf#page=3)

Use the Fourier kernel \(e^{-2\pi i x\xi}\) of Nosratinia’s equation (1). Positive definiteness means that every matrix \([h(x_j-x_k)]\) is positive semidefinite. A self-characteristic density satisfies \(p=\widehat p\) and has integral one. We take its continuous representative. Given a nonzero continuous positive-definite \(g\in L^2(\mathbb R)\), write \(f=|g|^2\). We call \(g\) a generator for \(p\) if \(p\) is a positive multiple of \(f+\widehat f\). The real case is exactly the construction in Nosratinia's Proposition 1, whose proof uses the evenness of real positive-definite functions. Proposition 2 permits an unrestricted \(g\): the identity holds with \(g=\sqrt{p/2}\) because \(g^2=\widehat{g^2}=p/2\).

## Classification in the quartic family

The self-characteristic densities of the form \(e^{-y^2/2}P(y)\), with \(P\) a polynomial of degree at most four, are
\[
 p_c(x)=e^{-y^2/2}\big[1+c(y^4-3y^2)\big],\qquad 0\le c\le4/9 .
\]

**Theorem.** The following statements hold for each member of this family.

1. The following are equivalent: \(p_c\) has a real positive-definite generator, \(p_c\) has a complex positive-definite generator, and \(0\le c\le2/7\). All such complex generators are described below.
2. For \(0<c\le4/9\) and \(\alpha>0\), the nonnegative pointwise power \(p_c^\alpha\) is positive definite exactly when \(\alpha\) is an integer. For \(c=0\) every positive power is positive definite.

Consequently the positive exponents preserving positive definiteness for *every* self-characteristic density on the line are precisely the positive integers. The single strictly positive density \(p_{1/3}\) excludes all other exponents. The cutoff \(2/7\) concerns the existence of *some* generator. Even at \(c=2/7\), the canonical square root fails.

**The fixed sector.** Fourier inversion gives \(p(-x)=p(x)\). With dual coordinate \(v=\sqrt{2\pi}\,\xi\), the Gaussian transforms to \(e^{-v^2/2}\). Differentiation sends its polynomial factors \(1,y^2,y^4\) to \(1,1-v^2,v^4-6v^2+3\). Comparing coefficients and setting \(p(0)=\widehat p(0)=1\) gives the displayed polynomial. Its leading coefficient must be nonnegative. For \(c\ge0\) its minimum is \(1-9c/4\), by completing the square in \(y^2\). Hermite expansions and the larger cone of nonnegative quartic Gaussians with nonnegative transform have been studied previously. [Giraud and Peschanski](https://arxiv.org/abs/math-ph/0504015) · [Jaming, Matolcsi and Révész, Proposition 4.3](https://arxiv.org/pdf/0801.0941#page=13)

## A negative quadratic form for the square root

For \(h=\sqrt{p_{1/3}}\) and \(u=\pi t^2\), the analytic germ at zero satisfies
\[
 h(it)=e^{u/2}\sqrt{1+2u+4u^2/3},\qquad [u^5]h(it)=-727/11520 .
\]
The coefficient follows by squaring the series and comparing coefficients through degree five. Put \(b_j=(-1)^j\binom5j\), \(0\le j\le5\). The generating function for the sums \(\sum_{j,k}b_jb_k(j-k)^m\) is \((1-e^z)^5(1-e^{-z})^5=-z^{10}+O(z^{12})\), with coefficients taken in the exponential generating convention. Thus
\[
 \sum_{j,k}b_jb_k h((j-k)v)=-h^{(10)}(0)v^{10}+O(v^{12}).
\]
Here \(-h^{(10)}(0)=10!\,\pi^5(-727/11520)<0\). This violates positive definiteness. The constant factor \(1/\sqrt2\) in the conjecture preserves the sign. The polynomial in \(p_{1/3}\) has minimum \(1/4\).

For a fixed test, use \(v=1/(8\sqrt\pi)\). The same quadratic form lies strictly between \(-304/10^6\) and \(-303/10^6\). At lag \(d\) the entry is \(h_d=e^{-d^2/128}\sqrt{1-d^2/32+d^4/3072}\), and the form equals \(252+2(-210h_1+120h_2-45h_3+10h_4-h_5)\). For \(d=1,\ldots,5\), the integer parts of \(10^{12}h_d\) are respectively
\[
976755546413,\quad 909328986852,\quad 804592462791,\quad
674018142776,\quad 534485885934 .
\]
These five unit-width bounds give the stated interval by integer arithmetic. The rational verifier obtains the entries from the degree 16 and 17 alternating Taylor sums for the exponential and 72-bit dyadic square-root enclosures.

There is also a sixth-order test. In the \(y\) coordinate the putative spectral probability measure of \(\sqrt{p_{1/3}}\) would have moments \(m_2=3/2,\ m_4=19/4,\ m_6=45/8\), by differentiating the analytic germ at zero. The characteristic-function theorem below ensures these moments exist under the positivity assumption. Cauchy–Schwarz would require \(m_4^2\le m_2m_6\), whereas \(361/16>135/16\). The same moments give \(\int (19v-6v^3)^2\,d\mu(v)=-339\).

## All positive powers

Integer powers work for every self-characteristic density by Bochner's theorem and convolution, or by the Schur product theorem. For \(0<c<4/9\), the quadratic \(1+c(s^2-3s)\) has two distinct nonreal roots. Hence \(p_c\) is entire with four simple zeros off both axes. An analytic characteristic function near zero has a strip of convergence for its Fourier integral. Each finite boundary of this strip has a singularity on the imaginary axis. [Lukacs and Szász, *On analytic characteristic functions*, Theorem 2 and Corollary 2, pp. 620–622](https://msp.org/pjm/1952/2-4/pjm-v2-n4-p08-p.pdf#page=7)

Suppose \(p_c^\alpha\) is positive definite. Its value at zero is one, so it is a characteristic function after rescaling the Fourier variable. Its germ at zero continues along the entire imaginary axis: \(p_c(it)>0\) there and each point has a zero-free neighborhood. Uniqueness of continuation along that axis excludes every finite strip boundary. The characteristic function therefore extends to an entire function \(H\). On a neighborhood of zero it satisfies \(p_c H'=\alpha p_c'H\), so the same identity holds throughout the plane. Comparison of the leading terms at a simple zero of \(p_c\) makes the order of \(H\) there equal to \(\alpha\). This order is a nonnegative integer.

At \(c=4/9\), the polynomial is \((1-2y^2/3)^2\). At either real root, \(p_c^\alpha\) is a nonvanishing real-analytic factor times \(|y-y_0|^{2\alpha}\). It is real analytic there only if \(2\alpha\) is an even integer. Analyticity at zero already forces analyticity on the full real axis for characteristic functions by the same theorem. Finally \(p_0^\alpha\) is a Gaussian.

## The generator image

Absorb the positive normalization into \(g\) so that \(p_c=f+\widehat f\). By Bochner's theorem \(g(x)=\int e^{2\pi i x\xi}\,d\mu(\xi)\) for a finite positive measure \(\mu\). Write \(\check\mu(E)=\mu(-E)\). Then \(\mu*\check\mu=\widehat f(\xi)\,d\xi\), by uniqueness of the Fourier transform and \(f=|g|^2\in L^1\). Both \(f\) and \(\widehat f\) lie between zero and \(p_c\). The paper's alternative \(L^2\) formulation with \(G=\widehat g\ge0\) almost everywhere gives the same continuous representative: by Plancherel the autocorrelation \(G*G(-\cdot)\) equals \(\widehat f\); by Tonelli its integral is \((\int G)^2\le1\). Thus \(G\in L^1\) and Fourier inversion applies.

Both summands satisfy the bound \(C(1+|x|)^4 e^{-\pi x^2}\). The critical case of Hardy's theorem (Jaming and Powell, Theorem 1.1 with \(a=b=1\) and \(N=4\)) therefore gives \(f(x)=R(y)e^{-y^2/2}\) for an even real polynomial \(R\) of degree at most four. Equivalently, this is the Hermite summand result of Jaming, Matolcsi and Révész applied to \(p_c\). [Jaming and Powell, Theorem 1.1](https://arxiv.org/pdf/math/0606395#page=2) · [Jaming, Matolcsi and Révész, Proposition 4.1](https://arxiv.org/pdf/0801.0941#page=12)

**Normal form of the generator.** Let \(M(t)=\int e^{t\xi}\,d\mu(\xi)\). Tonelli and the bound on \(\widehat f\) give
\[
 M(t)M(-t)=\int e^{t\xi}\widehat f(\xi)\,d\xi
 \le C(1+|t|)^4e^{t^2/(4\pi)}
\]
by completing the square. Choose \(L\) so that \(\mu([-L,L])=m>0\). Since \(M(-t)\ge m e^{-L|t|}\), every \(M(t)\) is finite and grows at most as \(e^{C'(1+t^2)}\). The Fourier integral for \(g\) extends to an entire function of order at most two, by domination on each bounded strip. In the real case, the entire function \(e^{y^2/4}g(y/\sqrt{2\pi})\) has square \(R(y)\). Polynomial growth makes it an even polynomial of degree at most two.

For the complex case set \(G_0(z)=g(z/\sqrt{2\pi})/g(0)\), where \(g(0)=\mu(\mathbb R)>0\). Hermitian symmetry gives \(G_0(-\bar z)=\overline{G_0(z)}\). The identity theorem gives
\[
 G_0(z)G_0(-z)=R(z)e^{-z^2/2}/g(0)^2 .
\]
Thus \(G_0\) has finitely many zeros, at most two counted with multiplicity, since the two factors have the same number. Form the polynomial \(Q\) with these zeros and \(Q(0)=1\). Their symmetry gives \(Q(-\bar z)=\overline{Q(z)}\). Hadamard factorization for an entire function of order at most two gives \(G_0(z)=Q(z)e^{Az^2+Bz}\). The normalization removes the constant in the exponent. Hermitian symmetry forces \(A\) real and \(B=i\omega\) purely imaginary. The displayed product then forces \(A=-1/4\) by comparing Gaussian rates on the real axis. In particular all generators have the form
\[
 g(x)=g(0)e^{i\omega y}e^{-y^2/4}(1+i\beta y-r y^2),\qquad r,\beta,\omega\in\mathbb R .
\]
This factorization step is also a special case of Plucińska's decomposition theorem for polynomial-normal laws applied to \(\mu*\check\mu\) after normalization. [Maj and Pasternak-Winiarski, Theorem 1 and its attribution](https://www.ms.u-tokyo.ac.jp/journal/pdf/jms140402.pdf#page=2)

**Positivity and the image.** Modulation translates the Fourier density and disappears in \(|g|^2\). Before translation the Fourier density has the sign of
\[
 1-2r+2\beta v+4rv^2 .
\]
This follows by differentiating the transform of \(e^{-y^2/4}\), a positive multiple of \(e^{-v^2}\). The quadratic is nonnegative on the line exactly when \(0\le r\le1/2\) and \(\beta^2\le4r(1-2r)\), including \(r=0\) where the linear coefficient must vanish. Every such choice defines a positive-definite \(L^2\) function.

The polynomial in \(|g|^2/g(0)^2\) is \(1+(\beta^2-2r)y^2+r^2 y^4\). Using the three Fourier images above, normalizing \(f+\widehat f\) to have value one at zero gives
\[
 c(r,\beta)=\frac{2r^2}{2-2r+3r^2+\beta^2}
 \le c(r,0).
\]
On \([0,1/2]\), \(c(r,0)\) increases continuously from zero to \(2/7\), with derivative \(4r(2-r)/(2-2r+3r^2)^2\). Every value in this interval therefore occurs with a real generator (\(\omega=\beta=0\)). The strictly positive density \(p_{1/3}\) lies outside the image even for complex generators.

## Sources and verification

Scharnhorst discusses self-reciprocal densities and infinite divisibility. A MathOverflow answer discusses Nosratinia's forward construction. A later GitHub note uses the fourth-order Hermite direction in a restricted theta-function problem with density zero at the origin. We found no earlier solution of Nosratinia's conjecture or determination of this generator interval in the sources examined. [Scharnhorst, p. 41](https://arxiv.org/pdf/math-ph/0206006#page=41) · [MathOverflow discussion](https://mathoverflow.net/questions/238461/eigenvectors-of-the-fourier-transformation) · [Theta-function note](https://github.com/andrey-kokoev/marici/blob/8fb160dc7cbea2fbb67d6ade92b5211b1b269365/research/nima/theta-poisson-prime-two-hermite-hostile-pair.md)

The [audit record](audit.md) describes the blind proof, the independent implementation and the separate manuscript review. Run both exact checks from this directory with the Python standard library.

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~
