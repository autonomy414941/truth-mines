Status: obstructed

# Unconditional existence of one-way functions

Status: obstructed

Open. The objective is average-case inversion hardness on uniform input against every classical probabilistic polynomial-time inverter, at all sufficiently large lengths.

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

---

## Output-dependent restriction and denominator-free error transfer

A sufficient weakening of the all-table envelope in Draft #552: before estimation read a polynomial-length adaptive oracle transcript T(x), possibly dependent on the given public output. Suppose for a set of good (x,T) of actual joint probability at least 1-eta, every completion of T obeys P(X=x)<=C nu(x), where C is polynomial and nu is a fixed oracle-free reference. Goodness need not be decidable by the estimator. Run the bounded-degree influence estimator on the residual subcube with numerator and denominator normalized by C nu(x), using a fixed polynomial query cap even for bad pairs. Conditional on T(x) under the independent reference law, residual oracle bits remain independent fair bits; on good (x,T) both polynomials are bounded by 1 on their whole cube. The ratio estimator has absolute-error expectation at most eta+O(C sqrt(epsilon)) under the actual joint law if both conditional mean-square errors on good pairs are at most epsilon. Indeed writing a,b for normalized numerator and denominator, project the two reported estimates to 0<=a'<=b'<=1 (with constant-factor L1 loss), and let h=a'/b' with an arbitrary value in [0,1] when b'=0. Then b|h-a/b| <= |a'-a|+|b'-b|, and b is precisely the transfer factor apart from C. No small-denominator cutoff is required for this averaged error. The good-set condition is uniform over completions, not an assertion merely about the actual table.

Example: sample independent uniform m-bit Y,Z. If the m designated table bits indexed by Y are all zero, publish (Y,0); otherwise publish (Y,Z). Its maximum table-wise ratio against uniform is 2^m. Query the designated bits associated with the observed first block. Outside the trigger, the whole residual subcube now has density ratio 1 at the queried public output, and the bad actual mass averaged over tables is exactly 2^(-m). The same argument works with arbitrary polynomial-query private labels generated from the original seed. This gives a usable sufficient condition for some spiky laws, not a derivation from average TV alone, and standard padded runtime and quantifier checks are needed before any PR update.

---

## Negligible average TV does not imply a local envelope

For M=2^m, equip each m-bit seed i with its own independent table row consisting of an m-bit trigger and an m-bit target. A uniform seed I publishes itself unless its trigger is all zero, in which case it publishes its row's target. The public marginal averaged over tables is exactly uniform. The expected TV to uniform is at most 1/M by coupling the actual output to I. Nonetheless for every x and every restriction reached by at most q table queries, at least M-q rows remain entirely untouched. There is a completion of that restriction taking every such row to x, so the supremum of the likelihood P(X=x) within the leaf is at least 1-q/M. This applies even if a query reads a whole row rather than a bit. For any fixed reference nu, only at most C/(1-q/M) labels can therefore have a good polynomial-factor C envelope leaf at all. The actual joint mass of good leaves is at most C/(M-q), because the table-averaged marginal of X is uniform. The counterexample holds for all output-dependent adaptive preprocessing rules and even for a polynomial number of different fixed reference distributions by union bound. No computational hardness of posterior estimation follows: for each deterministic private-label function B^O of the original seed, simply compute B^O(x). Its absolute posterior estimation error averaged over actual (O,X) is at most Pr[I!=X]<=1/M, by conditional Jensen. Thus this is an obstruction specifically to the previous local-envelope approach, and suggests discarding a rare component at the joint-law rather than restricting the oracle cube.

---

## One independent row per seed: average TV suffices

Suppose each uniform seed i reads only its own independent table row, and the row plus i deterministically produce public X_i and binary label B_i. For fixed x let Z_i=1[X_i=x], W_i=Z_i B_i, K=sum Z_i, A=sum W_i, p_i=E Z_i, mu=E K, v=Var K, and D=E|K-mu|. Split at p_i>1/2. On the low-probability side sum p_i<=2v, hence replacing its actual sum of W_i by its expectation costs at most min(4v,sqrt(2v)) in expected absolute error (triangle or independent variance). The fourth centered moment of K is at most v+3v^2 by independence and bounded summands. By holder interpolation D>=v^(3/2)/sqrt(v+3v^2)=v/sqrt(1+3v), so the low-probability replacement costs O(D), both above and below v=1. On the high-probability side there are at most 2mu rows; estimate the sum by uniform independent row sampling, at expected absolute error O(mu/sqrt(t)) for t queries. All required constants and uniform high-probability-row samples can be computed with an oracle-free PSPACE helper (finite polynomial-bit row/seed count, rank, and approximate uniform indices with bounded rejection); no private table calls are needed for those computations.

Normalize the combined estimate of A by mu and clip to [0,1]. Pointwise, K times its posterior absolute error is bounded by the numerator estimate's absolute error plus |K-mu|. The expected error on the actual sample law is therefore O(sum_x D_x/M+1/sqrt(t)), where M is the seed count. By adding and subtracting any fixed reference and Jensen, sum_x D_x/M<=4 E_O TV(P_O(X),nu). Thus negligible averaged TV suffices for arbitrarily small inverse-polynomial average posterior absolute error in this independent-row model, despite failure of local envelopes. Exact public marginal is not required for the estimator because mu is an oracle-free count. Overlapping or shared rows are excluded; the moment step fails for generic dependency; no general approximate-balance conclusion.

---

## Bounded sharing within independent groups

The previous bound extends to a partition of the M equiprobable seeds into independent blocks of at most L seeds each. Each block may internally use the same table entries and adaptively read a polynomial-size table, but different blocks have disjoint independent randomness; block membership and local tables must be uniformly indexable without oracle calls. Replace per-seed Z_i,W_i by the block's counts H_i,G_i of public hits and private-1 hits, with 0<=G_i<=H_i<=L. Split on Pr(H_i>0)>1/2. For low blocks, writing p_i=Pr(H_i>0), E H_i^2 >= (E H_i)^2/p_i shows Var H_i >= (1-p_i)E H_i^2 >= E H_i^2/2 (trivial for p_i=0). Therefore the low-block label approximation again costs min(4v,sqrt(2v)), because H_i is nonnegative integer, so E H_i<=E H_i^2. Fourth centered moment now obeys E(K-mu)^4<=L^2 v+3v^2; interpolation gives D>=v/sqrt(L^2+3v) and low-block replacement costs O(L D), splitting at v=1. On high blocks E H_i>1/2, so there are at most 2mu. Each sampled block can be evaluated exactly and contributes a number in [0,L]; t independent uniform high-block draws cost expected error O(L mu/sqrt(t)). It follows that average posterior absolute error is O(L(t^-1/2+tau)) for average public TV tau, plus arbitrarily small sampling implementation error. Thus negligible average TV still suffices for polynomial-size blocks even with arbitrary internal correlations and adaptive queries. This does not apply to a general overlap graph: pairwise disjointness between blocks is used in both the variance and fourth moment identities.

---

## Group bound with dimension-free TV loss

The group theorem can sharpen the error to O(tau+sqrt(L/t)), with no L loss on the TV term. For a low block, let (H',G') be an independent copy. For every u>0,
Pr(|H-H'|>=u) >= 2 Pr(H=0)Pr(H>=u) >= Pr(H>=u).
By Jensen and symmetry, E|sum_low (G-EG)| <= E|sum_low eps_i(G_i-G'_i)| <= 2 E|sum_low eps_i G_i|, where eps_i are independent uniform signs. Couple the magnitudes independently across blocks to dominate each G_i by |H_i-H'_i| via the tail inequality. For fixed other signs, sign-averaged absolute value is max(|partial sum|, magnitude), monotone. Consequently the last expression is at most 2 E|sum_low (H_i-H'_i)| <= 2 E|K-K'| <= 4D. The middle inequality adds back independent mean-zero high-block differences by Jensen. This only uses block independence and the low-block atom at zero, not a fourth moment or the size L.

For high blocks, draw block i with probability proportional to mu_i=E H_i; report G_i divided by selection probability. Since G_i^2<=L H_i and the high-block count is <=2 mu, its second moment under both table and index is <=2L mu^2. Conditional sampling is unbiased for each fixed table, so averaging t draws costs expected absolute error <=mu sqrt(2L/t). As before the normalized-denominator transfer costs D and summation yields O(tau+sqrt(L/t)). The earlier weaker moment proof also passed 6,561 exhaustive pairs of four-outcome block counts in {0,1,2}; this finite check does not independently establish the stronger comparison argument.

---

## Output-dependent separator version

For each given x, first run a fixed polynomial-query exploration tree. Require that from its reached transcript one can compute (in oracle-free PSPACE) a partition of the seeds into bounded independent groups for the residual table; the partition can depend both on x and on the transcript. On each good leaf the same group proof gives conditional unweighted numerator error O(D_T+mu_T sqrt(L/t)), with mu_T=E[K_x|T_x] and D_T=E[|K_x-mu_T||T_x] under the unplanted product law. Bad leaves may be treated as arbitrary and charged their actual mass eta, provided the solver can detect them and still obey the fixed cap. Crucially the exploration tree need not be common across public outputs: summing over x, E mu_T sums to M by total expectation and sum_x E D_T <= 2 sum_x E|K_x-M nu(x)| <= 4M tau. The intermediate conditional distribution on leaves is unplanted; multiplying the final pointwise absolute error by K_x transfers to the actual joint law. This handles, for instance, polynomial-size shared global coordinates plus locally overlapping groups after their revelation, without a uniform ratio bound on the residual cube.

Independent exact sanity check of the earlier symmetrization inequality: exhaust all 46,656 triples of binary-equiprobable two-outcome groups with integral pairs 0<=G<=H<=2. Comparing the absolute deviation of the low-block G sum to that of the full H sum found maximal nonzero ratio 1, and no nonzero G deviation at zero H deviation. This is a check of the analytic bound 4, not a claim that the observed finite constant is general.

---

Draft #552 now contains the approximate independent-block posterior theorem and output-dependent separator version as a companion proof. The draft invites review of theorem scope and comparison with bounded-polynomial simulation. General approximate balance remains open.

---

## Colored overlapping blocks

Use r colors with disjoint oracle coordinates within each color. If each public hit sum U of a color and the complementary sum V are positively quadrant dependent, then E|U-EU|<=E|U+V-E(U+V)|: mixed differences of |u+v-E(U+V)| are nonnegative, so replacing V with independent V' cannot increase its expectation; apply conditional Jensen. Coordinatewise monotone public counts with a common orientation per x suffice by association. Private counts need not be monotone. Estimating each color separately gives average error O(r tau+sqrt(L/t)) with t draws per color. Opposite counts B and 1-B show the deviation comparison can fail without the dependence condition; this is not an estimation lower bound. Draft unchanged pending check.

---

Draft #552 now includes colored overlap with a quantitative cancellation correction and 19,682 finite checks.

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---

---
