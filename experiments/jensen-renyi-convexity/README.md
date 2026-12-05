# When is the Jensen–Rényi divergence jointly convex?

In every dimension \(d\ge3\), the Jensen–Rényi entropy difference is jointly convex exactly at order one. Each side of order one admits a fixed counterexample on three symbols that works throughout that range. Below one, fixing the first distribution already gives a strict violation. The largest violation of joint convexity grows as \(\tfrac12\log d+O_\alpha(1)\) for every fixed positive order other than one, even allowing noncommuting inputs.

## The entropy difference

A state is a positive semidefinite complex \(d\times d\) matrix of trace one. A probability vector represents the diagonal matrix with those entries. Write \(e_j\) for the point mass at \(j\). With natural logarithms, define
\[
 H_\alpha(P)=\frac{\log\operatorname{Tr}P^\alpha}{1-\alpha},
 \qquad J_\alpha(P,Q)=H_\alpha((P+Q)/2)-\tfrac12(H_\alpha(P)+H_\alpha(Q)).
\]
Here \(\alpha>0\), and \(H_1(P)=-\operatorname{Tr} P\log P\) with \(0\log0=0\). The weights inside \(J_\alpha\) are always equal. Joint convexity asks whether averaging input pairs with arbitrary common weights can increase \(J_\alpha\) above the weighted average of its input values.

**Theorem 1.** Fix \(d\ge3\). On all pairs of states, or on all pairs of classical distributions, \(J_\alpha\) is jointly convex if and only if \(\alpha=1\). The classification also holds on strictly positive states and in the interior of the simplex.

**Proof.** At order one, put \(M=(P+Q)/2\). Both input supports lie in the support of \(M\), and expansion of the two traces gives
\[
 J_1(P,Q)=\tfrac12 D(P\|M)+\tfrac12 D(Q\|M),\qquad
 D(X\|Y)=\operatorname{Tr}X(\log X-\log Y).
\]
Joint convexity of quantum relative entropy applies to each term because \(M\) is affine in the inputs. One may equivalently prove the inequality first for positive definite states and extend it by continuity of \(J_1\). This argument works in every dimension. [Lindblad, *Expectations and entropy inequalities for finite quantum systems*](https://doi.org/10.1007/BF01608390)

For \(\alpha\ne1\), one calculation will also quantify the loss of convexity. If \(P,Q\) are uniform on disjoint blocks of sizes \(1,m\), the midpoint has eigenvalues \(1/2\) once and \(1/(2m)\) repeated \(m\) times. Thus
\[
 J_\alpha(P,Q)=\log 2+\operatorname{sgn}(1-\alpha)L_b(m),\qquad
 b=|1-\alpha|,\quad L_b(m)=b^{-1}\log\cosh\bigl(\tfrac b2\log m\bigr).
 \tag{1}
\]
Indeed the power sum is \(2^{-\alpha}(1+m^{1-\alpha})\), and the input entropies are \(0,\log m\).

For \(0<\alpha<1\), give the pairs \((e_1,e_2)\) and \((e_1,e_3)\) equal weight. Both have value \(\log2\), as does any pair of distinct point masses. Their average has value \(\log2+L_b(2)>\log2\) by (1). The first argument stays fixed. Pairs of identical point masses have value zero, so the same example exceeds every pair of point masses.

For \(\alpha>1\), give \((e_1,e_2)\) weight \(2/3\) and \((e_3,e_3)\) weight \(1/3\). The averaged pair has midpoint uniform on three symbols, and each of its two distributions has positive entries \(2/3,1/3\). Its value is
\[
 \log3-H_\alpha(2/3,1/3)>\log3-H_1(2/3,1/3)=\tfrac23\log2.
\]
The right side is the average input value. To see strictness, \(F(s)=\log((2/3)^s+(1/3)^s)\) has strictly positive second derivative, the variance of the two distinct log probabilities with positive tilted weights. Since \(F(1)=0\), the secant slope from 1 to \(\alpha\) exceeds \(F'(1)=-H_1(2/3,1/3)\).

Padding with zeros embeds the witnesses in any \(d\ge3\). Replacing each input \(X\) by \((1-\eta)X+\eta I/d\) preserves a strict violation for all sufficiently small \(\eta>0\), by continuity. This proves the interior assertion. ∎

## Size of the failure

Define \(D_\alpha(d)\) as the supremum, over finite probability vectors \(w\) and \(d\)-dimensional state pairs, of
\[
 J_\alpha\Bigl(\sum_i w_iP_i,\sum_i w_iQ_i\Bigr)-\sum_i w_iJ_\alpha(P_i,Q_i).
\]
Also let \(M_\alpha(d)=\max_{P,Q} J_\alpha(P,Q)\), which exists by compactness and continuity.

**Theorem 2.** For \(d\ge2\) and \(0<\alpha<1\),
\[
 L_b(d-1)\le D_\alpha(d)\le\log2+L_b(d),\qquad
 \log2+L_b(d-1)\le M_\alpha(d)\le\log2+L_b(d).
\]
For \(d\ge2\) and \(\alpha>1\),
\[
 L_b(\lfloor d/2\rfloor)\le D_\alpha(d)\le\tfrac12\log d+\frac{\alpha}{\alpha-1}\log2.
\]
Consequently \(D_\alpha(d)=\tfrac12\log d+O_\alpha(1)\) as \(d\to\infty\) for each fixed \(\alpha\ne1\). The same estimates hold for the classical versions of both quantities.

**Proof below one.** Average the \(d-1\) pairs \((e_1,e_j)\), \(2\le j\le d\), with equal weights. Formula (1) gives both lower bounds. Trace concavity of the power \(\alpha\), followed by the increasing concave logarithm, makes \(H_\alpha\) concave, so every input gap is nonnegative. For the upper bounds write \(u=\operatorname{Tr}P^\alpha,\ v=\operatorname{Tr}Q^\alpha\). Then
\[
 \operatorname{Tr}(P+Q)^\alpha\le u+v.
\]
Indeed for positive definite \(P,Q\) the map \(X\mapsto X^{\alpha-1}\) reverses the positive semidefinite order. This follows by integrating \((X+sI)^{-1}\) against \(s^{\alpha-1}\sin(\pi\alpha)/\pi\) on \((0,\infty)\). Multiply the two order inequalities by \(P\) and \(Q\), respectively, inside the trace and add. Continuity extends the result to semidefinite inputs. Substitution gives
\[
 J_\alpha(P,Q)\le \log 2+\frac1{1-\alpha}\log\frac{u+v}{2\sqrt{uv}}
 =\log2+\frac1{1-\alpha}\log\cosh\Bigl(\tfrac{1-\alpha}{2}(H_\alpha(P)-H_\alpha(Q))\Bigr).
\]
The range \(0\le H_\alpha\le\log d\) follows by applying the scalar power bounds to the eigenvalue probability vector. It gives the claimed upper bounds. The two bounds on \(M_\alpha(d)\) differ by at most \(\tfrac12\log(d/(d-1))\), because the derivative of \(L_b(e^x)\) lies in \([0,1/2]\) for \(x\ge0\).

**Proof above one.** Use two disjoint blocks of \(m=\lfloor d/2\rfloor\) coordinates. In block \(i\), write \(U_i\) for its uniform distribution and \(p_i\) for its first point mass. Give \((p_1,U_2)\) and \((U_1,p_2)\) equal weight. Both have value \(\log2-L_b(m)\). The two resulting distributions live on disjoint blocks with identical spectra. Their combined midpoint duplicates the common spectrum, scaled by \(1/2\), so its entropy exceeds their common entropy by \(\log2\). The defect is therefore \(L_b(m)\).

For arbitrary states, the Schatten \(\alpha\)-norm triangle inequality gives \(\|(P+Q)/2\|_\alpha\le\max(\|P\|_\alpha,\|Q\|_\alpha)\). The factor \(\alpha/(1-\alpha)\) in \(H_\alpha(X)=\frac{\alpha}{1-\alpha}\log\|X\|_\alpha\) is negative. The midpoint entropy is thus at least the lesser input entropy, giving \(J_\alpha\ge-\tfrac12\log d\). In the other direction, the min–max principle gives \(\lambda_j(P+Q)\ge\max(\lambda_j(P),\lambda_j(Q))\) for each decreasingly ordered eigenvalue. Set \(u=\operatorname{Tr}P^\alpha\) and \(v=\operatorname{Tr}Q^\alpha\). Then \(\operatorname{Tr}(P+Q)^\alpha\ge\max(u,v)\ge\sqrt{uv}\). Substituting this into the gap and accounting for the negative factor \(1/(1-\alpha)\) gives \(J_\alpha\le\alpha\log2/(\alpha-1)\). The difference of these range bounds controls every convexity defect.

In both ranges the lower bounds use diagonal states and the upper bounds cover all states. The asymptotic follows from \(x-\log2\le\log\cosh x\le x\) for \(x\ge0\). ∎

## Earlier statements and scope

Ben Hamza and Krim fix the vector of weights in Definition 1 and specify base-two logarithms on p. 151. For \(0<\alpha<1\), Proposition 1 calls the divergence “a convex function of \(p_1,p_2,\ldots,p_n\).” Proposition 2 says it “achieves its maximum value when \(p_1,p_2,\ldots,p_n\) are degenerate distributions”. Here \(n\) counts input distributions, while \(k\) counts symbols. In their notation the witness has \(n=2,\ k=3,\ \omega=(1/2,1/2)\). In bits the two endpoint values are exactly 1 and the midpoint strictly exceeds 1. This contradicts both propositions under their stated fixed weights. [Ben Hamza and Krim, EMMCVPR 2003, Definition 1, pp. 149–150, and Propositions 1–2, p. 151](https://doi.org/10.1007/978-3-540-45063-4_10)

He, Ben Hamza and Krim also define the weighted entropy difference in §III, Definition 1 (p. 1213), for an arbitrary number of input distributions on a common finite alphabet. Proposition 1 states it “is a convex function of” the input distributions. Proposition 2 says it “achieves its maximum value when” the inputs “are degenerate distributions”. The ternary midpoint violates both conclusions throughout \(0<\alpha<1\), including order \(1/2\) as used in their Figure 5. The earlier statement by He explicitly gives the interval \((0,1)\) in Proposition 3.1 and the corresponding maximum claim in Proposition 3.2. In the special case of as many equally weighted inputs as symbols, the gap is at most the entropy of their average, hence at most \(\log k\), since input entropies are nonnegative. The \(k\) distinct point masses attain that bound. Thus the maximum claim holds in the two-input, two-symbol setting illustrated in Figure 5; the counterexample uses a third symbol. [He, Ben Hamza and Krim, *IEEE Transactions on Signal Processing* 51 (2003), 1211–1220, p. 1213](https://doi.org/10.1109/TSP.2003.810305) · [Accessible copy, §III](https://www.researchgate.net/profile/Hamid-Krim/publication/3318593_A_generalized_divergence_measure_for_robust_image_registration/links/00b7d5214ee5c2885c000000/A-generalized-divergence-measure-for-robust-image-registration.pdf) · [He, dissertation, §3.3, p. 27](https://repository.lib.ncsu.edu/server/api/core/bitstreams/63bdd764-b683-4dca-a1ad-8b7a2586e464/content#page=44)

Liu highlights the open issue of joint convexity for the quantum entropy difference in §1.2. Sra's metric theorem concerns the square root for orders below one. Antolín, Bouvrie and Angulo noted that nonnegativity need not hold above one. Theorem 1 settles joint convexity of the equal-weight entropy difference in every fixed dimension \(d\ge3\). The dimension-two classification and the exact finite-dimensional maxima remain outside the scope of the result. [Liu, STACS 2026, p. 66:5](https://doi.org/10.4230/LIPIcs.STACS.2026.66) · [Sra](https://arxiv.org/abs/1911.02643) · [Antolín, Bouvrie and Angulo](https://doi.org/10.1103/PhysRevA.84.032504)

## Reproduction

Both programs use the Python standard library. The primary verifier compares integer-order power sums as rational numbers and performs half-order comparisons in \(\mathbb Q(\sqrt2)\). Its controls include identical inputs, pairs of distinct point masses and the midpoint of two noncommuting pure states. The analytic proofs above cover the continuum of orders.

```sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
```

The search record is in [prior-work.md](prior-work.md). The independent derivation and manuscript review are described in [audit.md](audit.md).
