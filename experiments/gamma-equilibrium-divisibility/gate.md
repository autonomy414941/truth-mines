# Convolution powers of gamma equilibrium distributions

## The question and the proposed answer

Grabchak, Molchanov and Panov consider the equilibrium lifetime of a rate-one Erlang random variable in §3, Example 5. They prove infinite divisibility through shape four and write on p. 104, “We conjecture that the distribution is infinitely divisible for every \(n\), but are unable to show this for \(n\geq5\).” [Original article, pp. 102–104](https://www.mathnet.ru/links/ac1dce6953f248b51072119c19b078dc/znsl7257.pdf#page=12) · [Journal version](https://doi.org/10.1007/s10958-025-07981-0)

For \(G_a\sim\operatorname{Gamma}(a,1)\), its equilibrium lifetime has density \(\Pr(G_a>x)/a\). Integrating the survival function gives its Laplace transform
\[
L_a(s)=\frac{1-(1+s)^{-a}}{a s},\qquad L_a(0)=1 .
\]
For integral \(a=n\) this is the equal mixture of the first \(n\) Erlang transforms. The proposed classification, for **every real \(a>0\)**, is
\[
\{r>0:L_a^r\text{ is a probability Laplace transform on }[0,\infty)\}
=
\begin{cases}
(0,\infty),&a\le4,\\
\{1,2,\ldots\},&a>4.
\end{cases}
\]
Thus shape five is the first integer counterexample. The rate is immaterial by dilation.

## Two proof steps

**Transfer from shape four.** At the endpoint the inverse Laplace transform of \(-L'_4/L_4\) is \(k(x)=e^{-x}(4-e^{-x}-2\cos x)>0\). Integration gives the Lévy density \(k(x)/x\). For \(q=a/4\in(0,1)\), set \(g(s)=(1+s)^q-1\). Direct multiplication gives
\[
L_a(s)=L_4(g(s))\,\frac{g(s)}{qs},\qquad
\frac{g(s)}{qs}=\int_0^1(1+us)^{-(1-q)}\,du .
\]
The exponent \((-\log L_4)\circ g\) is a Bernstein function by composition, since \(g(0)=0\) and \(g'\) is completely monotone. The second factor mixes exponential transforms. Indeed, for \(v=1-q\) and \(B\sim\mathrm{Beta}(v,1-v)\), the beta integral gives \(\mathbb E(1+usB)^{-1}=(1+us)^{-v}\). Exponential mixtures are infinitely divisible. One proof approximates by finite mixtures: their negative real poles and zeros interlace, so pairing ordered rates \(\lambda_j<\eta_j<\lambda_{j+1}\) makes the inverse transform of the negative logarithmic derivative positive. Powers pass to the limit by the continuity theorem for Laplace transforms.

**An interior simple zero forces integral powers.** Let \(a>4\) and \(s_0=e^{2\pi i/a}-1\). The branch of \(L_a\) holomorphic on \(\Re s>-1\) has a simple zero at \(s_0\) and is positive on the entire real interval \((-1,\infty)\). Choose \(c>0\) large enough that \(2(c+1)\cos(2\pi/a)>1\). Then \(|c-s_0|<c+1\). If \(L_a^r\) were a probability transform, the Taylor coefficients of \(A(t)=L_a(c-t)^r\) at zero would all be nonnegative by the tilted moment formula. Its radius is at least \(c+1\): a smaller finite radius would force a singularity at its positive real endpoint by Pringsheim's theorem, while the positive real branch continues analytically across that point. With \(B(t)=L_a(c-t)\), the identity \(BA'=rB'A\) now holds on the disk by analytic continuation. At \(t=c-s_0\) the order of the zero of \(B\) is one. Comparing leading terms yields \(\operatorname{ord}_{c-s_0}A=r\), a positive integer. All positive integer powers are realized by convolution.

## Unequal exponential rates

The same question has a sharp universal answer for a sum of \(n\) independent exponentials with arbitrary positive rates. Its equilibrium law is infinitely divisible for **every** vector of rates exactly when \(n\le4\). The source works out two unequal rates in Example 4 and describes the difficulty of extending this even to three. [Primary text, pp. 101–102](https://www.mathnet.ru/links/ac1dce6953f248b51072119c19b078dc/znsl7257.pdf#page=11)

Order the rates \(\lambda_1\le\cdots\le\lambda_n\) and write \(P(s)=\prod_j(s+\lambda_j)\). The equilibrium transform is proportional to \((P(s)-P(0))/(sP(s))\). Write \(-\zeta\) for the \(n-1\) roots of the numerator after division by \(s\), counted with multiplicity. The inverse transform of the negative logarithmic derivative is \(\sum_j e^{-\lambda_jt}-\sum_\zeta e^{-\zeta t}\).

For \(2\le n\le4\), every real \(\zeta\) is at least \(\lambda_2\): \(P(-x)>P(0)\) for \(x<0\), \(P(-x)<P(0)\) for \(0<x<\lambda_1\) and \(P(-x)\le0\) between the first two rates. For a nonreal pair let \(s=-x+iy\), \(y>0\). If \(x<(\lambda_1+\lambda_2)/2\), the first two factors of \(P(s)\) have arguments summing to less than \(\pi\) (their product has positive imaginary part), and each remaining factor has argument less than \(\pi/2\). The total lies strictly between zero and \(2\pi\), so \(P(s)\ne P(0)\). The contribution of a conjugate pair is therefore at most \(2e^{-(\lambda_1+\lambda_2)t/2}\le e^{-\lambda_1t}+e^{-\lambda_2t}\). These same two exponentials cover any two real roots. When \(n=4\), there is also a real root \(\zeta>\lambda_4\), since \(P(-\lambda_4)=0\) and \(P(-x)\to+\infty\); allocate the fourth exponential to it first. This proves kernel positivity in each case, including repeated rates. For \(n=1\) the equilibrium law is exponential. For each \(n\ge5\) the simple zero at equal rates persists under small rate perturbations and stays to the right of the rightmost pole. Hence counterexamples also exist with all rates distinct.

## Where prior results enter

- Taghavian, Drummond and Johansson give a necessary pole–zero condition for logarithmic complete monotonicity of rational transforms. Their Proposition 3(b) already rules out the conjecture for each integer \(n\ge5\) on inserting the above zeros and the pole at \(-1\). [Primary text](https://arxiv.org/pdf/2302.08773#page=4)
- Ferreira and Simon's Proposition 3 and its proof give sharp bounds on \(e^x-aE_a(x^a)\) up to \(a=4\) and exponential oscillations above four. Since the inverse transform of \(-L'_a/L_a\) is \(e^{-x}\{a+e^x-aE_a(x^a)\}\), their results also imply the infinite-divisibility threshold for real shapes. The transfer argument above gives a separate proof. The proposed contribution is the explicit resolution of the probability conjecture and the full set of admissible convolution powers. [Primary text, Proposition 3](https://arxiv.org/pdf/2512.04940#page=16)
- Albeverio, Gottschalk and Wu developed the general framework of partial and minimal divisibility. The three ten-venue searches recorded alongside this gate and direct searches using equilibrium lifetime, Erlang mixture, hypoexponential and beta–gamma product terminology located no explicit classification of the powers for this family or universal four-phase bound for arbitrary rates. [Partial divisibility](https://arxiv.org/abs/math/0501183)
- The three indexed papers citing the journal version that the OpenAlex search returned concern Dickman processes or simulation and approximation of multivariate gamma processes. [Stochastic processes](https://doi.org/10.1080/17442508.2025.2522789) · [Simulation](https://doi.org/10.1007/s00180-026-01725-7) · [CARMA processes](https://doi.org/10.1007/s11009-026-10328-0)

## Exact counterexample check

At shape five, the law tilted by \(e^{-2x}\) has a negative nineteenth cumulant. Its sign violates a necessary condition for a nonnegative infinitely divisible law, preserved by exponential tilting. The gate program computes the cumulant from the original Erlang mixture and independently by dividing polynomials in the logarithmic derivative. It also checks shape four and the interpolation identity at rational test points.

Run `python3 -E -B -O gate.py`.
