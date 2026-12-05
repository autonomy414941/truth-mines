# Convolution powers of gamma equilibrium lifetimes

Let \(X\) be a positive lifetime with finite mean. Its *equilibrium lifetime* has density \(\Pr(X>x)/\mathbb E X\) for \(x>0\). In a stationary renewal process this is the waiting time from an observation to the next renewal. For the Laplace transform \(L\) of a probability law on \([0,\infty)\), define its admissible powers by
\[
 \mathcal D(L)=\{r>0 : s\mapsto L(s)^r\text{ is a probability Laplace transform on }[0,\infty)\}.
\]
This set contains the positive integers by convolution. Infinite divisibility is equivalent to \(\mathcal D(L)=(0,\infty)\): convolution roots give all positive rational powers and the continuity theorem for Laplace transforms gives their positive real limits. For a law with lower support endpoint zero, any identically distributed real summands in an \(m\)-fold root must also have lower endpoint zero.

**Theorem 1 (gamma lifetimes).** Let \(L_a\) denote the Laplace transform of the equilibrium lifetime for a gamma variable of shape \(a>0\) and rate one. Then
\[
 \mathcal D(L_a)=
 \begin{cases}
 (0,\infty),&0<a\le4,\\
 \{1,2,3,\ldots\},&a>4 .
 \end{cases}
\]
A change of rate only dilates the variable, so the same classification holds for every positive rate.

**Theorem 2 (unequal rates).** Let \(X\) be a sum of \(n\) independent exponentials. Its equilibrium law is infinitely divisible for every choice of positive rates if and only if \(n\le4\). For each \(n\ge5\) there is an open set of pairwise distinct rates whose equilibrium law has only positive integer powers. One such five-rate vector is \((5,6,7,8,9)\).

Grabchak, Molchanov and Panov study equilibrium laws in §3 of their paper on the Dickman distribution. Their Example 4 treats two unequal rates and discusses the obstacle at three. In Example 5 they establish infinite divisibility for the equal-rate shapes \(1,2,3,4\), then write on p. 104: “We conjecture that the distribution is infinitely divisible for every \(n\), but are unable to show this for \(n\geq5\).” The smallest counterexample has \(n=5\). The integer-shape counterexamples follow already from Taghavian, Drummond and Johansson’s pole–zero criterion, and Ferreira and Simon’s Mittag-Leffler estimates imply the real-shape threshold for infinite divisibility. Here we classify *each individual power* above the threshold, give a factorization proof below it, and determine the phase counts that guarantee infinite divisibility for arbitrary rates. [Original paper, pp. 101–104](https://www.mathnet.ru/links/ac1dce6953f248b51072119c19b078dc/znsl7257.pdf#page=11)

## A simple zero excludes all noninteger powers

Suppose a probability Laplace transform \(L\) extends holomorphically to \(\Re s>-b\), where \(b>0\), and \(L(s)>0\) for every real \(s>-b\). If this half-plane contains a simple zero \(s_0\), then \(\mathcal D(L)=\{1,2,\ldots\}\).

To prove this, choose \(c>0\) so large that \(|s_0-c|<c+b\). This choice is possible because the difference of the squared radii is \(2c(b+\Re s_0)+b^2-|s_0|^2\). For \(r\in\mathcal D(L)\), put \(B(t)=L(c-t)\) and take the germ \(A(t)=B(t)^r\) positive at zero. Its Taylor coefficients are nonnegative: if \(\nu\) has transform \(L^r\), the \(j\)th coefficient is \(\int x^j e^{-cx}\,\nu(dx)/j!\). Differentiation under the integral holds on compact subintervals of \(s>0\) by exponential domination.

The Taylor series of \(A\) has radius at least \(c+b\). Indeed \(B>0\) gives a real analytic branch of \(B^r\) all along \(0\le t<c+b\). If the radius were \(R<c+b\), write \(A(t)=\sum a_k t^k\) near zero. For each \(j\), termwise differentiation and monotone convergence from \(t<R\) give
\[
 A^{(j)}(R)/j! = \sum_{k\ge j}\binom{k}{j}a_k R^{k-j}.
\]
The derivatives on the left are those of the continuation at \(R\). Multiply by \(h^j\) for small \(h>0\) and sum. The left series converges by analyticity at \(R\), and the right sums to \(\sum_k a_k(R+h)^k\) by Tonelli, contradicting the radius. This is the positive-coefficient argument of Pringsheim's theorem.

Now \(BA'=rB'A\) holds on the disk \(|t|<c+b\) by the identity theorem. At \(c-s_0\), the residue of \(B'/B\) is one. The residue of \(A'/A\) is a nonnegative integer, the local vanishing order of \(A\), and the identity equates it to \(r\). This proves the assertion.

## Gamma shapes

The equilibrium transform for general \(X\) is \((1-\mathbb E e^{-sX})/(s\mathbb E X)\), by integrating its survival function. At rate one this gives
\[
 L_a(s)=\frac{1-(1+s)^{-a}}{as},\qquad L_a(0)=1 .
\]
The branch given by the principal logarithm of \(1+s\) is holomorphic for \(\Re s>-1\). On the real interval \((-1,0)\), numerator and denominator are both negative. Both are positive for \(s>0\). The removable value at zero is one. If \(a>4\), the point \(s_0=e^{2\pi i/a}-1\) has real part greater than \(-1\). The numerator vanishes simply there, since \(0<2\pi/a<\pi/2\) and its derivative is \(a(1+s_0)^{-a-1}\ne0\). The simple-zero argument proves the second line of Theorem 1.

At \(a=4\), partial fractions give
\[
 -\frac{L'_4}{L_4}(s)=\frac4{s+1}-\frac1{s+2}
                  -\frac{2(s+1)}{(s+1)^2+1}.
\]
Its inverse Laplace transform is \(k_4(x)=e^{-x}(4-e^{-x}-2\cos x)\ge e^{-x}\). The function \(k_4\) is bounded at zero and decays exponentially at infinity. Thus \(k_4(x)\,dx/x\) integrates \(1\wedge x\). Integrating the displayed identity from \(0\) to \(s\) gives \(-\log L_4(s)=\int_0^\infty(1-e^{-sx})k_4(x)\,dx/x\). The Lévy–Khintchine formula gives infinite divisibility. This endpoint calculation is also in Example 5 of the source.

For \(0<a<4\), set \(q=a/4\), \(v=1-q\) and \(g(s)=(1+s)^q-1\). Direct multiplication gives
\[
 L_a(s)=L_4(g(s))\,H_q(s),\qquad
 H_q(s)=\frac{g(s)}{qs}=\int_0^1(1+us)^{-v}\,du .
\]
For the first factor, \(g(0)=0\) and \(g'(s)=q(1+s)^{q-1}\) is completely monotone. Both \(g\) and \(-\log L_4\) are Bernstein functions vanishing at zero. Their composition has the same properties, so \(L_4\circ g\) is the Laplace transform of an infinitely divisible probability. This uses the composition theorem for Bernstein functions, or equivalently subordination of the two subordinators.

For the second factor, if \(B\sim\mathrm{Beta}(v,1-v)\), then \(\mathbb E(1+ysB)^{-1}=(1+ys)^{-v}\) for \(y,s\ge0\). In the beta integral the substitution \(z=B/(1-B)\) reduces this to scaling \(\int_0^\infty z^{v-1}/(1+z)\,dz\). Thus \(H_q\) is a mixture of exponential transforms, with random mean \(UB\), where \(U\) is independent uniform on \((0,1)\).

The Goldie–Steutel theorem gives infinite divisibility of every exponential mixture. For a direct proof here, in a finite exponential mixture \(\sum_j w_j\lambda_j/(s+\lambda_j)\), order its distinct rates increasingly and take positive weights summing to one. Between consecutive poles the function decreases from \(+\infty\) to \(-\infty\). Its numerator has degree one less than its denominator, so these are all the zeros, at \(-\eta_j\) with \(\lambda_j<\eta_j<\lambda_{j+1}\). The inverse transform of its negative logarithmic derivative is \(\sum_j e^{-\lambda_j x}-\sum_j e^{-\eta_j x}>0\). Integration as at shape four proves infinite divisibility. Approximate the distribution of the random mean by finitely supported probabilities on positive means. Their transforms and every fixed positive power converge pointwise, with limiting value one and continuity at zero. The continuity theorem gives \(r\in\mathcal D(H_q)\) for each \(r>0\). Both factors of \(L_a\) are now infinitely divisible. This completes Theorem 1.

## Equilibrium lifetimes for a sum of exponentials

Order the positive rates \(\lambda_1\le\cdots\le\lambda_n\). Put \(P(s)=\prod_{j=1}^n(s+\lambda_j)\), \(Q(s)=(P(s)-P(0))/s\), and \(m=\sum_j 1/\lambda_j\). The equilibrium transform is
\[
 L(s)=\frac{Q(s)}{mP(s)}.
\]
It is holomorphic on \(\Re s>-\lambda_1\), with \(L(0)=1\). On the real interval \((-\lambda_1,\infty)\), \(P\) is positive and strictly increasing. Thus \(Q\) is positive there, including at zero where \(Q(0)=P'(0)\). No zero of \(Q\) is a zero of \(P\).

Write \(-\zeta\) for the roots of \(Q\), with multiplicity. Logarithmic differentiation gives the kernel
\[
 k(t)=\sum_j e^{-\lambda_jt}-\sum_{\zeta} e^{-\zeta t}.
\]
Indeed a root or pole of order \(h\) contributes one simple pole to \(-L'/L\), with residue \(-h\) or \(h\) respectively. This gives the displayed multiplicity convention even when some rates or roots coincide.

For \(2\le n\le4\), each real \(\zeta\) satisfies \(\zeta>\lambda_2\). To see this, \(P(-x)>P(0)\) for \(x<0\), \(0<P(-x)<P(0)\) for \(0<x<\lambda_1\), and \(P(-x)\le0\) on \([\lambda_1,\lambda_2]\). The zero of \(P(s)-P(0)\) at \(s=0\) has already been removed.

For a nonreal zero \(s=-x+iy\), use conjugation to take \(y>0\). If \(x<(\lambda_1+\lambda_2)/2\), the arguments of the first two factors of \(P(s)\) sum to less than \(\pi\): each belongs to \((0,\pi)\), and the imaginary part of their product is \(y(\lambda_1+\lambda_2-2x)>0\). Each remaining argument belongs to \((0,\pi/2)\). With at most four factors the total is strictly between zero and \(2\pi\), contrary to \(P(s)=P(0)>0\). Thus the conjugate pair contributes at most
\[
 2e^{-xt}\cos(yt)\le2e^{-(\lambda_1+\lambda_2)t/2}
                      \le e^{-\lambda_1t}+e^{-\lambda_2t}.
\]
The last sum also bounds any two real-root terms, since both real roots have \(\zeta\ge\lambda_2\).

For \(n=2\) the one real root is covered by the first rate. For \(n=3\) the two roots are covered by the first two rates. For \(n=4\), first reserve the fourth rate for one real \(\zeta>\lambda_4\), which exists since \(P(-\lambda_4)=0\) and \(P(-x)\to+\infty\) as \(x\to\infty\). The other two roots are covered by the first two rates. Consequently \(k(t)\ge0\). All \(\Re\zeta\) are positive, so \(k\) decays exponentially and \(k(0)=n-(n-1)=1\). The measure \(k(t)\,dt/t\) integrates \(1\wedge t\), and integrating \(-L'/L\) gives the Lévy representation as before. For \(n=1\) the equilibrium law is exponential.

For each \(n\ge5\) the equal unit rates give a simple zero \(e^{2\pi i/n}-1\) strictly to the right of \(-1\). Take a small closed disk around it contained in that half-plane and enclosing no other zero. For all sufficiently small rate perturbations the disk stays to the right of \(-\lambda_1\), and continuity of the coefficients and Rouché's theorem give exactly one zero there, with multiplicity one. The simple-zero argument applies to every such perturbation. Intersecting the neighborhood with the open set where all rates are distinct proves Theorem 2.

## A certificate for rates \(5,6,7,8,9\)

With \(z=s+5\), division by \(s=z-5\) in \(P(s)-P(0)\) gives
\[
 F(z)=z^4+15z^3+110z^2+600z+3024 .
\]
For \(0\le x\le1\) choose \(y=\sqrt{v(x)}\) with
\[
 v(x)=\frac{4x^3+45x^2+220x+600}{4x+15}>0.
\]
Then \(\Im F(x+iy)=0\). Along this curve the real part is
\[
 h(x)=v(x)^2-(6x^2+45x+110)v(x)+F(x).
\]
Exact substitution gives \(h(0)=224>0\) and \(h(1)=-549360/361<0\). Thus \(F\) has a nonreal zero with \(0<\Re z<1\). Each nonreal zero of \(P-P(0)\) is simple: the four roots of \(P'\) are real by Rolle's theorem applied between the five distinct real roots of \(P\). Hence \(L\) has a simple zero strictly to the right of \(-5\), as required for the full power exclusion. The disk argument used in Theorem 2 applies at this vector as well, giving an open neighborhood with the same conclusion.

## Relation to prior results

Grabchak, Molchanov and Panov, *Around the infinite divisibility of the Dickman distribution and related topics*, appeared in **Zap. Nauchn. Sem. POMI 515** (2022), 91–120, and **J. Math. Sci. 293** (2025), 62–82. The conjecture concerns the equilibrium transform in §3, Example 5. Their results on the Dickman distributions occur separately. [Original article](https://www.mathnet.ru/eng/znsl7257) · [Journal version](https://doi.org/10.1007/s10958-025-07981-0)

Taghavian, Drummond and Johansson's Lemma 1 gives the exponential-sum criterion for logarithmic complete monotonicity of rational functions. Proposition 3(b) requires the rightmost zero to lie at or to the left of the rightmost pole in real part. Inserting the explicit equal-rate zeros already disproves the conjecture for every integer \(n\ge5\). Theorem 2 applies the exponential-sum criterion to the actual locations of the unequal-rate roots. [Logarithmically completely monotonic rational functions](https://arxiv.org/pdf/2302.08773#page=4)

Ferreira and Simon's Proposition 3 and the bounds in its proof also imply the infinite-divisibility threshold for **all real shapes**. Write \(E_a(u)=\sum_{j\ge0}u^j/\Gamma(1+aj)\). Expanding the geometric series in \(-L'_a/L_a=1/s-a/((1+s)((1+s)^a-1))\) shows that its inverse transform is
\[
 e^{-x}\{a+e^x-aE_a(x^a)\}.
\]
In their proof of Proposition 3, equations (3) and (6) give \(G_a(x)=e^x-aE_a(x^a)>0\) for \(0<a<1\). Equation (4) gives \(G_a(x)>1-a\) for \(1<a<2\), and decomposition (5) gives the same lower bound for \(2<a<4\). At \(a=1,2,4\) the elementary formulas give \(a+G_a(x)>0\) directly. For \(a>4\) the asymptotic formula printed at the start of their proof is
\[
 -G_a(x)=2e^{x\cos(2\pi/a)}\cos(x\sin(2\pi/a))
               +o(e^{x\cos(2\pi/a)}).
\]
Consequently the bracket \(a+G_a(x)\) changes sign while the kernel \(e^{-x}(a+G_a(x))\) decays. Uniqueness of Laplace transforms precludes a positive representing measure. The factorization proof above supplies an alternative proof of this consequence. The simple-zero argument determines which individual powers survive, and the arbitrary-rate theorem determines the universal phase count. For the general theory of admissible convolution powers see Albeverio, Gottschalk and Wu. [Ferreira and Simon, Proposition 3](https://arxiv.org/pdf/2512.04940#page=16) · [Albeverio, Gottschalk and Wu](https://doi.org/10.1515/form.10.6.687)

## A finite cumulant obstruction

At unit rate and shape five, tilt the equilibrium law by \(e^{-2x}/L_5(2)\). Its cumulant generating function is \(\log L_5(2-z)-\log L_5(2)\). Hence
\[
 \frac{\kappa_{19}}{18!}
 =[z^{18}]\left(\frac1{2-z}-\frac5{(3-z)^6-(3-z)}\right)
 =-\frac{242567678069113771088344992815119634821}
         {4347362708429429773556550593785503964827242811027}.
\]
For example, to evaluate the coefficient in integers and fractions, let \(d_j=[z^j]((3-z)^6-(3-z))\), \(u_0=1/d_0\), and \(u_k=-\sum_{j=1}^{\min(6,k)}d_j u_{k-j}/d_0\). The value is \(2^{-19}-5u_{18}\). Tilting a nonnegative infinitely divisible law preserves infinite divisibility, since its Lévy measure is multiplied by \(e^{-2x}\). Its finite cumulants are nonnegative by the Lévy representation. The negative rational value therefore also witnesses the failure at the smallest integer shape.

## References

- M. Grabchak, S. A. Molchanov and V. Panov (2022), cited above, §3, Examples 4–5. [Original article](https://www.mathnet.ru/eng/znsl7257)
- R. A. C. Ferreira and T. Simon (2025), *Mittag-Leffler functions and convex ordering*, Proposition 3 and its proof. [arXiv:2512.04940](https://arxiv.org/abs/2512.04940)
- H. Taghavian, R. Drummond and M. Johansson (2023), *Logarithmically completely monotonic rational functions*, Automatica 155, 111122. [Journal article](https://doi.org/10.1016/j.automatica.2023.111122)
- S. Albeverio, H. Gottschalk and J.-L. Wu (1998), *Partly divisible probability distributions*, Forum Math. 10, no. 6. [Journal article](https://doi.org/10.1515/form.10.6.687)
- C. M. Goldie (1967), *A class of infinitely divisible random variables*, Proc. Cambridge Philos. Soc. 63, 1141–1143. [Journal article](https://doi.org/10.1017/S0305004100042225)
- F. W. Steutel (1967), *Note on the infinite divisibility of exponential mixtures*, Ann. Math. Statist. 38, 1303–1305. [Journal article](https://doi.org/10.1214/aoms/1177698806)
- R. L. Schilling, R. Song and Z. Vondraček (2012), *Bernstein Functions*, second edition, Chapters 3 and 5, for composition and subordination. [Publisher](https://doi.org/10.1515/9783110269338)
- P. Flajolet and R. Sedgewick (2009), *Analytic Combinatorics*, Theorem IV.6, for Pringsheim's theorem. [Authors' edition](https://ac.cs.princeton.edu/home/)
- W. Feller (1971), *An Introduction to Probability Theory and Its Applications*, vol. II, second edition, §XIII.1, for the continuity theorem for Laplace transforms.

The [verification supplement](audit.md) contains reproduction instructions, independent checks and the search record.
