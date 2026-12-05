# Sharp trace-norm bounds for the first resampling coefficient

The level-one estimate in Lemma 4.1 of the [Cogentic Log-Rank paper](https://github.com/google-research/google-research/blob/2925645f4e882dcadff978000a422cc1a22127fe/cogentic_research_papers/logrank_conjecture/paper.pdf) has a squared logarithm. For bounded real matrices, the optimal estimate interpolates between a single logarithm when source atoms are bounded away from zero and a squared logarithm when atoms can be sufficiently small. Both orders, and the transition between them, are attained by symmetric matrices with zero row and column sums. For Boolean matrices, an estimate uniform over all source biases requires a logarithm raised to at least \(\log_3 6\).

Let \(Z\) have a finite product distribution \(\pi\), and obtain \(Z'\) by retaining each coordinate independently with probability \(u\) and resampling it from its marginal otherwise. Given \(Z,Z'\), draw \(x\) from \(F(Z)\) and \(y\) from \(G(Z')\) independently. Let \(\mu_X,\mu_Y\) be their respective marginal distributions, taken to have full support. Write \(P_A(u)=\mathbb E[A(x,y)]\), \(c_1=P_A'(0)\), and \(L(A)=\|\operatorname{diag}(\sqrt{\mu_X})A\operatorname{diag}(\sqrt{\mu_Y})\|_*\), where \(\|\cdot\|_*\) is the sum of singular values. Under square uniform marginals of size \(n\), this is \(\|A/n\|_*\).

**Theorem.** Suppose all positive source atom probabilities in each coordinate are at least \(p\), where \(0<p\le 1/2\). If \(\max_{x,y}|A(x,y)|\le M\) and \(L(A)\le L_0\), with \(0<M\le L_0\), put \(K=\lceil\ln(eL_0/M)\rceil\). Then
\[
 |c_1|=O\!\left(M\min\{K^2,K/\sqrt p\}\right).
\]
The constant is absolute. For every integer \(d\ge2\) and \(p=1/q\), \(q\ge2\) an integer, there is a coupling using only independent \(\mathrm{Bernoulli}(p)\) coordinates, with \(F=G\) and uniform marginals, and a symmetric \(A\) with zero row and column sums, \(\max_{x,y}|A(x,y)|\le 1\) and \(L(A)\le 7^d\), for which
\[
 |c_1| \ \ge\ \tfrac{1}{256}\min\{d^2,d/\sqrt p\}.
\]
For a prescribed atom lower bound \(p\le1/2\) not of reciprocal-integer form, use \(q=\lfloor 1/p\rfloor\). Then the Bernoulli source has both atom probabilities at least \(p\) and \(1/q\le2p\), preserving the lower order with an absolute constant. For \(q\ge32d^2\) one can instead achieve \(|c_1|\ge d^2/5\) with \(\max A\le d^2/q\). This makes the quadratic-logarithmic bound necessary even with arbitrarily small positive entries.

**Boolean separation.** For every integer \(t\ge1\) there are symmetric Boolean matrices \(A\) with constant row and column averages \(\mu\). They use the same coupling with any \(q\ge16\cdot6^t\) and satisfy
\[
 |c_1|\ge \tfrac{15}{64}\,6^t,\qquad L(A)\le 31^{(3^t-1)/2},\qquad \mu\le 6^t/q.
\]
The first two bounds also hold for \(\mu J-A\), where \(J\) is the all-ones matrix. Thus an upper bound \(O((\ln(eL_0))^\alpha)\) on this coefficient, at \(M=1\) and uniform over the source bias, fails for every \(\alpha<\log_3 6\), even after removing the constant component of a Boolean matrix. The general Log-Rank exponent and the full Boolean analogue of the sharp real estimate remain open.

## Upper estimate

The normalized singular value decomposition and the product orthogonal expansion, as in the proof of [Lemma 4.1](https://github.com/google-research/google-research/blob/2925645f4e882dcadff978000a422cc1a22127fe/cogentic_research_papers/logrank_conjecture/paper.pdf), give a polynomial \(P_A=\sum_k c_k u^k\) with \(\sum_k|c_k|\le L(A)\). Indeed, for each singular vector the conditional expectation on the latent space has \(L^2(\pi)\) norm at most one by Jensen. Its component supported on a coordinate set \(S\) has noise eigenvalue \(u^{|S|}\). The sum of absolute scalar products of the corresponding left and right components is at most one by Cauchy–Schwarz over \(S\).

In a coordinate with law \(\pi_i\), the transition \(u\,1_{z=z'}+(1-u)\pi_i(z')\) is still nonnegative down to \(u=-p/(1-p)\). Restricting each coordinate to its support gives \(|P_A|\le M\) throughout \([-a,e^{-1}]\) for \(a=\min\{p/(1-p),e^{-1}\}\). Truncate at degree \(K\) to get \(Q\) with \(Q'(0)=c_1\) and \(\|Q\|_{\infty,[-a,e^{-1}]}\le M+L_0e^{-(K+1)}\le (1+e^{-1})M\). The interior Bernstein inequality gives \(|Q'(0)|\le K\|Q\|_\infty/\sqrt{ae^{-1}}\), and the endpoint Markov inequality on \([0,e^{-1}]\) gives \(|Q'(0)|\le 2eK^2\|Q\|_\infty\). Both \(p/(1-p)\) and \(e^{-1}\) are at least \(2p/e\), so \(a\ge 2p/e\). The two bounds give the estimate. For the polynomial inequalities on a rescaled interval, see [Filmus, Hatami, Keller and Lifshitz, Proposition 3.1](https://arxiv.org/pdf/1404.3396v3).

## Agreement on a sparse Bernoulli product

Fix \(p=1/q\). In a block of \(q\) independent Bernoulli bits with parameter \(p\), draw a label uniformly from the successful coordinates, or from \([q]\) if there are no successes. Write \(F_*(Z)\) for the probability vector of this label. By permutation symmetry its marginal is uniform. For two copies of the block coupled by retention with probability \(u\), let \(\tau(u)\) be the probability the two labels agree. Then \(\tau(0)=p\).

Fix one bit \(Z_i\). Given \(Z_i=1\), the chance of drawing label \(i\) is \(\mathbb E(1+\operatorname{Bin}(q-1,p))^{-1}=(1-(1-p)^q)/(qp)\), by integrating the binomial expansion of \((1-p+ps)^{q-1}\) over \(0\le s\le1\). Given \(Z_i=0\), it is \((1-p)^{q-1}/q\). Their difference is \(a_q=1-(1-p)^{q-1}\). The other \(q-1\) coordinates of the difference of the two conditional probability vectors are \(-a_q/(q-1)\). When only \(Z_i\) is shared, the change from the independent agreement probability is the variance of the conditional probability vector, namely \(p(1-p)a_q^2(1+1/(q-1))\). Differentiating over the \(q\) possible one-bit retentions at \(u=0\) gives
\[
 \tau'(0)=a_q^2\ge 1/4,
\]
since \((1+1/(q-1))^{q-1}\ge2\).

Use \(b\) independent blocks to give two labels \(x,y\in[q]^b\). For a function \(h\) on \(\{0,1\}^b\), form the matrix \(A_h(x,y)=h(1_{x_1=y_1},\ldots,1_{x_b=y_b})\). At retention \(u\) the agreement bits are independent with parameter \(\tau(u)\), so
\[
 P_{A_h}(u)=H(\tau(u)),\qquad
 H(s)=\mathbb E_{\mathrm{Bernoulli}(s)^{\otimes b}} h,\qquad
 c_1=\tau'(0)H'(p).
\]
All rows and columns have average \(H(p)\). Each monomial on a support \(I\subseteq[b]\) gives a matrix \(B_I\) that is a tensor product of \(q\times q\) identities at \(I\) and all-ones matrices elsewhere. It is positive semidefinite with normalized trace one. The constant vector has normalized eigenvalue \(p^{|I|}\), so \(B_I-p^{|I|}J\) is also positive semidefinite with normalized trace at most one. Consequently both \(L(A_h)\) and \(L(A_h-H(p)J)\) are bounded by the coefficient \(\ell_1\) norm of any polynomial representing \(h\) on the cube. Replacing repeated variables in a monomial with a single copy preserves its evaluation and cannot increase this bound.

## Real matrices

Let \(f_m(s)=T_m(1-2s)\) for the Chebyshev polynomial \(T_m\), and take \(h(z)=f_m((\sum_i z_i)/b)\). Its values belong to \([-1,1]\), and \(A=(A_h-H(p)J)/2\) has sup norm at most one and zero row and column sums. The coefficient \(\ell_1\) norm of \(f_m\) is at most \(7^m\). Indeed \(f_0=1\), \(f_1=1-2s\), and the recurrence \(f_{m+1}=2(1-2s)f_m-f_{m-1}\) gives the bound by induction. Substituting the average of the \(z_i\) does not increase it. Hence \(L(A)\le 7^m\).

Here \(H\) is the Bernstein polynomial of \(f_m\) on the grid of step \(1/b\). Its derivative at \(p\) is \(b\,\mathbb E[f_m((J_b+1)/b)-f_m(J_b/b)]\), where \(J_b\sim\operatorname{Bin}(b-1,p)\). Equivalently this is the average of \(f_m'((J_b+v)/b)\) with \(v\) uniform on \([0,1]\) and independent of \(J_b\). Markov's inequality applied twice gives \(\|f_m''\|_\infty\le 4m^4\). Since \(\mathbb E|J_b-\mathbb E J_b|\le\sqrt b/2\) and \(|v-p|\le1\), the derivative differs from \(f_m'(p)\) by at most \(4m^4(1/(2\sqrt b)+1/b)\).

There is an \(m\le d\) with
\[
 |f_m'(p)| \ge \tfrac{1}{16}\min\{d^2,d/\sqrt p\}.
\]
To see this write \(\theta=2\arcsin\sqrt p\in(0,\pi/2]\), so \(|f_m'(p)|=2m|\sin(m\theta)|/\sin\theta\). If \(d\theta\le1\), use \(m=d\) and \(\sin(d\theta)\ge d\theta/2\) to obtain \(d^2\). If \(d\theta>1\), at least one integer \(m\) from \(\lceil d/2\rceil\) to \(d\) has \(|\sin(m\theta)|\ge1/8\). Otherwise all those angles lie in neighborhoods of multiples of \(\pi\) of width \(2\arcsin(1/8)<1/3\). The step \(\theta\le\pi/2\) is shorter than the gap between the neighborhoods, so all angles lie in one neighborhood. Their span is \(\lfloor d/2\rfloor\theta>1/3\), a contradiction. Now \(\sin\theta\le2\sqrt p\) yields the bound. Choose \(b\) so that the Bernstein derivative error above is at most one half of this lower bound. The constant is \((1/16)(1/2)(1/2)(1/4)=1/256\), using the derivative bound, the approximation error, the scaling of \(A\), and the agreement slope, respectively.

For the sharper bound at small \(p\), choose \(m=d\), \(b\ge32d^2\), \(q\ge32d^2\). The same average formula and \(f_d'(0)=-2d^2\) give
\[
 |H'(p)-f_d'(0)|\le4d^4(p+1/(2b))\le 3d^2/16 .
\]
Thus \(|c_1|\ge29d^2/128>d^2/5\). Finally \(1-H(p)\le \|f_d'\|_\infty p\le2d^2p\), giving the positive-entry bound. In this construction with \(b=q=32d^2\), the real rank \(r\) is at most \(\sum_{j=0}^d \binom bj q^j\), since \(B_I\) has rank \(q^{|I|}\) and the empty support includes the constant term. Hence \(\ln r=O(d\ln d)\). Even with rank in place of the trace-norm budget, these examples rule out a bias-uniform bound \(O((\ln(er))^{2-\epsilon})\) for any fixed \(0<\epsilon<2\).

## Boolean matrices

Use Kushilevitz's Boolean polynomial \(k\) in six variables, recorded in [Nisan and Wigderson, Section 2, footnote 1](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/NW94/journal.pdf) and given explicitly in [Hatami, Kulkarni and Pankratov, Example 6.3.2](https://theoryofcomputing.org/articles/gs004/gs004.pdf#page=21). It is the sum of the six singletons minus all 15 pair monomials plus the ten triple monomials with supports
\[
 134,\ 125,\ 145,\ 234,\ 235,\ 126,\ 136,\ 246,\ 356,\ 456.
\]
Its independent Bernoulli mean is \(g(s)=6s-15s^2+10s^3\). Its \(t\)-fold substitution on disjoint blocks has \(b=6^t\) inputs, degree at most \(3^t\), mean \(H=g^{\circ t}\), and coefficient norm \(C_t\le 31^{(3^t-1)/2}\). For the last inequality the recurrence is \(C_t\le31 C_{t-1}^3\), since \(C_{t-1}\ge1\), starting from \(C_0=1\).

For \(N=6^t\) and \(p\le1/(16N)\), write \(p_i=g^{\circ i}(p)\le6^i p\) using \(0\le g(s)\le6s\) on \([0,1]\). The chain rule and \(g'(s)\ge6(1-5s)\) give
\[
 H'(p) \ \ge\ N\prod_{i=0}^{t-1}(1-5p_i)
 \ \ge\ N(1-5\textstyle\sum_{i=0}^{t-1}p_i)
 \ \ge\ 15N/16 .
\]
This proves the separation using \(\tau'(0)\ge1/4\). The conclusion persists under subtraction of the constant component by the centered monomial estimate. The original matrix is nonnegative with constant row and column sums, so its constant singular vector attains its largest singular value by the row and column norm bound. With \(q=16N\), the same monomial-rank estimate as above gives \(\ln r=O(3^t t)\). Even with rank in place of the trace-norm budget, these examples rule out a bias-uniform bound of order \((\ln(er))^{\log_3 6-\epsilon}\) on the Boolean coefficient for any fixed \(0<\epsilon<\log_3 6\). Conversion to a sign matrix \(J-2A_h\) and removal of its constant component likewise preserve the separation up to a factor of two in the coefficient and a factor of two in the centered trace budget.

More generally, any Boolean function \(h\) fully sensitive at the origin has \(|H'(0)|=b\), the number of its input bits. By continuity and the bound \(\tau'(0)\ge 1/4\), it gives \(|c_1|\ge b/8\) for all sufficiently large \(q\) with the same polynomial coefficient budget. The iterated example supplies an explicit bias range and an exponent.

## Scope and replay

The upper estimate uses the negative part of the retention kernel's probability interval. It gives a linear logarithm for fair bits. The construction shows why this improvement requires a bias bound, even for identical left and right label laws and exactly centered matrices. Cogentic's Proposition 4.3 uses Bernoulli sources with parameters that can tend to zero with rank. The examples here address the hypotheses of Lemma 4.1 and impose no Bregman regularity or KL stability of the kind used elsewhere in that paper. They place a limit on what a generic replacement of that lemma could prove.

The polynomial methods have precedents in the pointwise influence bound of [Filmus, Hatami, Keller and Lifshitz, Theorem 3.3](https://arxiv.org/pdf/1404.3396v3) and in the AND lift of the Kushilevitz function in [Nisan and Wigderson, Section 2](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/NW94/journal.pdf). The results here concern the trace norm and the derivative of the two-copy resampling expectation with specified product source bias. See [prior-work.md](prior-work.md) for the venue search.

Run the exact arithmetic checks with Python's standard library. The proof above handles the unbounded parameters.

```sh
python3 -E -B -O verify.py
python3 -E -B -O verify.py --wrong-agreement
python3 -E -B -O verify.py --wrong-triple
```

The first command must pass. Each other command must reject its deliberately modified input.
