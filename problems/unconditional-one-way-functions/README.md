Status: open

# Unconditional existence of one-way functions

**Status:** Open. The objective is average-case inversion hardness on uniform input against every classical probabilistic polynomial-time inverter, at all sufficiently large lengths.

## Verified partial progress

- [Draft #517](https://github.com/tomato414941/truth-mines/pull/517): characterization by a normalized public-tape prefix prediction gap.
- [Draft #530](https://github.com/tomato414941/truth-mines/pull/530): a full-clock mixture characterization for probabilistic Kolmogorov complexity.
- [Draft #534](https://github.com/tomato414941/truth-mines/pull/534): stationary density estimation characterizations and conditional mixing examples.
- [Draft #552](https://github.com/tomato414941/truth-mines/pull/552): in a random-table model, exact all-table public-law balance allows posterior-statistic estimation using bounded-degree influence. This does not prove or disprove ordinary one-way functions.

## Current question

Can an averaged bound on public-law variation replace the pointwise density bound in the random-table posterior result?

---

## Approximate-balance lower bound

A product random table of M entries stores independent pairs (Y_i,B_i), with Y_i uniform on N labels and B_i a fair bit. Sample a uniform index I, publish X=Y_I, and estimate the table-conditioned posterior g(X), the average of B_i over the X-fiber. For mean squared error over table and sampled X, the constant 1/2 has exact risk N[1-(1-1/N)^M]/(4M), by summing the binomial label variance over nonempty fibers weighted by fiber size/M. A q-query estimator has risk at least this baseline minus (q/M+q/N)/4, even with all oracle-independent computation free. To see this, plant I uniformly and fix Y_I=X, with all other entries independently sampled. Coupling to the unplanted run bounds the probability of querying I by q/M and the probability of finding an unplanted X by q/N. Conditional on any transcript with no X hit, unseen fiber labels are still fair, so the constant 1/2 is Bayes-optimal there. The maximal gain on the remaining transcripts is at most one quarter per transcript. The expected public-law distance to uniform is at most sqrt((N-1)/M)/2 by the binomial variance and Cauchy-Schwarz.

Thus for exponential N and polynomial load M/N, inverse-polynomial average TV does not by itself give posterior estimation at arbitrary inverse-polynomial accuracy: the irreducible mean square error is of order the inverse load. This does not rule out a guarantee losing a power of TV, nor an extension under negligible average TV. The proof is a planted-table counting argument; no priority claim and no new PR.

---

## Exact finite posterior risk in the product-table example

Write lambda=M/N, mu=(M-q)/N and J~Bin(q,1/N). For 0<=q<=M, the optimal mean squared error is
`[1-(1-1/N)^M-E(J/(J+mu))]/(4 lambda)`, interpreting 0/0 as zero. Exchangeability makes every adaptive strategy using q distinct keys equivalent to q predetermined fresh keys for this optimization; repeated queries cost but give no new information. Fix the public label and first work under the unplanted product law. The actual transcript probability is tilted by (J+mu)/lambda. If J>0 and S is the signed sum of observed matching bits, the posterior mean of g-1/2 is S/[2(J+mu)]: the factor K (fiber size) in the tilted law cancels the 1/K in g, and unobserved bits contribute zero by symmetry. If J=0 the posterior mean is zero. Since E(S^2|J)=J, the variance explained by the full transcript is E[J/(J+mu)]/(4 lambda). Subtract it from the baseline risk. Enumeration independently matched 40 cases (M=1..5, N=2..3, all q). In particular for q<M the gain is at most q/[4 lambda (M-q)], so polynomial q at exponentially large M explains an exponentially small fraction of the baseline risk. This strengthens the previous lower bound within the same model but does not address negligible TV.
