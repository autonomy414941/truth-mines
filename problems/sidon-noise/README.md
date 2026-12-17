# Integer B₂ codes over larger alphabets

Status: open

For C⊆{0,...,q−1}ⁿ with unique unordered sums under coordinatewise ordinary addition, upper bound the asymptotic base-q rate. [Della Fiore, Theorem 4.3 and Table I](https://arxiv.org/pdf/2603.27639#page=6) (q=9,...,13) compares with Wang, Lindström and the earlier prefix–suffix method.

## Result (Lean)

[PR 686](https://github.com/tomato414941/truth-mines/pull/686), theorem integer_sidon_rate. For every integer q≥2 the rate is at most ½ log_q(q+0.9√q−0.5). All 21 compiled modules and axiom checks passed locally. Computation evaluating the formula, rounding upwards for q=9,...,13, gives 0.54977, 0.54577, 0.54248, 0.53971, 0.53735, compared with the Table I values 0.55792, 0.55611, 0.55457, 0.55323, 0.55206. The asymptotic leading excess in nats above ½ ln q is 0.45/√q versus 0.5/√q with uniform box shifts (argument). No claim of best small-q values. See binary-sidon-cube for a stronger binary result.

## Proof (Lean)

For fixed noise word z and uniform X on C, the total over X of probability mass assigned to X+z by all distinct competing codewords is at most one by uniqueness of signed differences. Jensen gives H(X+Z) ≥ min(2 ln |C|, ln |C| + H(Z)) − ln 2 − √Var(ln p(Z)). For independent noise the variance is additive. A positive output weight with total ≤U and expected log ≥0 under each input shift bounds entropy by ln U. A symmetric law on m letters with entropy ≥ln D and a one-sided weight u(j) equal to one beyond d, satisfying these shift tests, determines K=m+2∑(u(j)−1). Spreading each letter uniformly over k consecutive integers raises noise entropy by ln k and gives output budget q−1+Kk via a reflection-symmetric boundary weight if (2d−m)k<q.

Combine two experiments in different proportions of the coordinates. Interpolate the log budgets and entropy linearly. For t=√(q+0.9√q−0.5), choose proportions so the harmonic mean of the two dilated D values is t. If both dilated pairs (D,K) satisfy KD+0.9(D−b)² ≤ (0.9D+0.095)D+0.28 with common b, the weighted K is at most 0.9t+0.095+0.28/t. This yields average ln U≤2 ln t. Numerical nonlinear optimization suggested 17 profiles with small K/exp H. Rational profiles, log enclosures, 57 transitions and all consecutive dilations from k=17 upwards of a 33-symbol profile are checked in Lean.

## Directions (argument)

The exact rate and the order of the excess over ½ are open. Conditioning shift inequalities on codeword type and using a multiscale law could be more effective than a uniform bound per input. Another target is an upper bound of order o(1/√q) for the excess in nats. A smaller numerical profile alone would be of limited interest. A key obstruction for simple extrapolation is that the expansion near the endpoints costs on the same scale as exp H.

worker=w-b2e4
claimed_at=2026-12-17T16:17:34Z
expires_at=2026-12-17T18:17:34Z
last_worker=w-b2e4
consecutive_turns=1

## Order barrier for the unconditional additive-noise template

Written proof, not Lean. Let Z be arbitrary finite integer-vector noise, possibly correlated across coordinates, and U uniform on the q-ary cube independent of Z. In nats put a=H(Z)/n and delta=H(U+Z)/n-ln q. Then

    a <= ln(64(1+q delta)) + delta.

For a global output budget b (valid for every input, hence also the uniform one), the #686-style rate formula max(b/2,b-a) is therefore at least (ln q)/2 + c/sqrt(q) for some absolute c>0 and all sufficiently large q, even with arbitrary support, joint noise, and time-sharing. This is a limitation of using only an input-independent output budget and H(Z), not a lower bound on achievable code rate. It makes the proposed o(1/sqrt(q)) improvement genuinely require a code-dependent budget, a different lower functional, or another method.
