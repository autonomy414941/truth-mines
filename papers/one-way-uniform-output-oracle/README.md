# Oracle barriers for exactly balanced samplers

**Draft for proof and prior-art review.** We give two limited oracle results concerning a sampler whose output law is unchanged by the oracle table. The first is distributional inversion for polynomial fibers with unrestricted polynomial query count. The second estimates bounded posterior statistics for arbitrary fiber size with O(log n / log log n) adaptive queries in the sampler's public-output stage. These statements apply to exactly table-invariant laws, not approximate regularity, general polynomial-query constructions with exponential fibers, or non-black-box OWF constructions.

## Model and statements

An oracle sampler G has polynomial-length random coins R and reads a table O at finitely many possible addresses of polynomial encoding length. Each address has a fixed finite answer alphabet of polynomial bit length. The exact law of G^O(R), for fixed n, is the same for all completions of the table. Think in particular of a uniform output, but the law may be nonuniform. The algorithmic results are relative to O and to a fixed, oracle-free PSPACE-complete predicate such as TQBF. No PSPACE query refers to the hidden oracle as an oracle. This is an abstract complexity-theoretic model, not a claim about implementations or deployed systems.

**Polynomial fibers.** If each nonempty output fiber has size K_x <= poly(n) with uniform coins, a sampler with polynomially many queries admits efficient approximate **uniform preimage** sampling on the joint distribution of the random table and output. For almost every infinite product-random table, every such fixed sampler admits inverse-polynomial average accuracy at all sufficiently large lengths (with the polynomial chosen in advance).

**Few queries, unrestricted fibers.** For a sampler making at most q adaptive read queries, any bounded posterior statistic of the random coins can be estimated for every fixed table, output of positive probability, and requested error. The statistic itself may make additional polynomially many table queries after the coins have been selected. Apart from polynomial overhead and the desired accuracy dependence, the sampling overhead is 2^{O(q log(q+2))}. In particular this is polynomial for q=O(log n/log log n). The signed procedure estimates expectations; it does not physically sample positive posterior weights.

The [recent bounded-polynomial application](#arbitrary-polynomial-query-counts-from-the-bounded-polynomial-influence-theorem) below removes the query cap for posterior statistics on typical random tables; the fixed-table signed result remains distinct.

## Polynomial fibers via a multicover surplus

Fix x and fix some already queried table entries. Under the independent random completion measure mu, let C range over accepting transcripts of G^O(R)=x, with the coin strings attached. Each C fixes answers at its queried addresses, i.e. is a cylinder, and coincident cylinders of different seeds are counted separately. For one seed the consistent transcripts are disjoint. Exact table invariance implies that every completion lies in exactly K=K_x cylinders, even after restrictions. Sample a cylinder with weight mu(C)/K; equivalently choose a random completion and then a uniform preimage of x. Let u be the total weight of cylinders involving at least one unread address.

For independent cylinders under these weights,
```text
sum_{C,D} mu(C ∩ D) = K^2 = sum_{C,D} mu(C) mu(D).
```
Compatible cylinders have intersection mass at least the product under a product measure. Incompatible ones have zero intersection. The probability of an incompatible pair therefore equals the normalized positive surplus over the compatible pairs. In particular it is at least the diagonal surplus
```text
sum_C [mu(C) - mu(C)^2] / K^2 >= u/(2K),
```
using mu(C)<=1/2 for a nontrivial unread coordinate under the uniform product oracle model (singleton answer alphabets may be omitted). An incompatible pair must share an unread address. Since each transcript has at most q unread addresses, there is an address whose posterior inclusion probability is at least u/(2Kq).

Query a heaviest such address. Under the random completion and uniform preimage, the expected number of unread addresses in the actual transcript drops in expectation by at least u/(2Kq): use the same table and preimage before and after revealing the answer, and then apply the tower property. The initial potential is at most q. Moreover on each fixed table u is the fraction of its K preimages still not completely determined by the revealed answers, so it is nonincreasing along the learner path. After T steps E[u_T]<=2Kq^2/T. On each fixed revealed table the learner returns a uniform determined preimage, with conditional total variation error u_T (or gives an arbitrary answer if none is determined, counted at error at most one). The desired weighted counts are obtained by enumerating seeds and length-q transcript answer sequences in polynomial space and weighting a consistent transcript by its product probability. Their exact dyadic numerators have polynomial bit length. No full oracle table is enumerated by a QBF query. Approximately sampling from rational counts to finer inverse-polynomial error is routine with bounded coins.

The estimate holds for each x; average over the single table-invariant law of x. Taking the expected error small enough and applying Markov and Borel–Cantelli gives the almost-sure all-sufficient-length statement at any specified inverse-polynomial target. With nonconstant fiber size, use its fixed polynomial upper bound for T. For almost every random length-preserving function oracle O, O itself is one-way even with this fixed TQBF oracle: the usual planted-input experiment bounds any polynomial-query attack's average success by a polynomial divided by 2^n. Queries to fixed TQBF or unrelated random cells do not reveal the planted input. Markov and Borel–Cantelli over lengths and the countable uniform adversaries give the usual almost-sure claim. Therefore an all-table exact uniform-output construction with polynomial fibers cannot produce one-wayness in this oracle setting.

## Signed posterior recursion for few adaptive queries

First pad early termination and repeated-address cases to exactly q distinct queried addresses, using disjoint dummy addresses for unused slots and caching repeated replies. Dummies are ignored by the output map. For fixed x and final address set S, let g_S(O_S) be the probability of output x and visiting exactly S, as a function of the replies at S. It is well defined: simulate using those replies and abort any path that queries outside S. The sum of g_S over all size-q sets is independent of O. The full mixed difference in the q coordinates of one such S therefore vanishes for g_S, since every other size-q set omits a coordinate of S.

For theta in [0,1] consider an independent random hybrid table: keep each true cell with probability theta and replace it otherwise with an independent sample from its answer alphabet. For fixed true O, the probability of x and final set S varies as a polynomial f_S(theta) of degree at most q-1. Indeed, it is the product of q coordinatewise mixture operators on g_S; the top coefficient is the averaged full mixed difference just shown to be zero. The full output law is unchanged for all theta and all true O, because it is unchanged on each complete table.

Equivalently, choose real-versus-fake masks as each distinct address is first seen, so mask bits are iid and fake values are independent. Conditional on exactly k real slots, the mask is a uniform k-subset of the q chronological slots. Let W_k denote this wrapper, making only k actual oracle queries. Write b_(S,k) for its probability of (x,S), where its metadata contains the full set S, including addresses with fake answers. Then the b_(S,k) are the Bernstein coefficients of degree q for f_S, so
```text
b_(S,q) = sum_{k<q} (-1)^(q-1-k) binom(q,k) b_(S,k).
```
Also each W_k separately has the same table-invariant output law as G, by uniqueness of the Bernstein expansion of that constant polynomial for each x. Uniform choices from non-power-of-two sets are interpreted as exact rational probabilities in this algebraic argument, then approximated numerically in the actual evaluator.

Divide the last identity by the common output mass at x. For each S with positive original posterior mass, after obtaining S we may query all its genuine replies and sample the original R conditional on x, that original S, and those replies, using oracle-free polynomial-space counting. For a set with zero original posterior mass use any fixed fallback; its net signed coefficient is zero. This converts the signed linear combination of wrappers' conditional metadata laws into the original conditional coin law. To obtain a wrapper's metadata, recursively represent its **full** conditional coins (including masks and fake replies) by a signed law and replay it using its actual query budget. It is not enough to keep only the wrapper's actual queried cells.

For the recursion at zero actual queries use ordinary weighted counting with the fixed TQBF oracle. If W_q bounds the total absolute signed mass at q queries, pick k proportional to binom(q,k) W_k, carry the sign from the displayed identity, and use W_0=1 and
```text
W_q = sum_{k<q} binom(q,k) W_k <= 2^q q! .
```
The inequality follows by induction from sum_{j>=1} 2^-j/j! < 1. Each sampled path makes O(q^2) actual table queries before evaluation of the statistic; each enumeration uses polynomial space on explicit coins and reply lists. A bounded statistic times the sign and W_q is an unbiased estimator with magnitude at most W_q in the exact arithmetic analysis. For a requested inverse-polynomial additive error, polynomially more draws and sufficiently fine rational sampling (accounting for W_q and the recursion depth) give the claimed polynomial evaluator at q=O(log n/log log n). This applies directly to a hidden binary label, whose value can be computed from the recovered coins by additional table queries. In the random-oracle plus fixed TQBF model it rules out the claimed exact-uniform hidden-label primitive at that public-stage query bound, even with exponential fibers.

## Stability of the multicover argument under average approximate balance

The polynomial-fiber argument also admits a variance-controlled form. Here the output law may vary with the table. Let R be a uniform coin string with S possible values, let K_x(O) be the fiber size at table O, and let
```text
V = S^-1 sum_x Var_O K_x(O),
J = S^-1 sum_x E_O[K_x(O)^2].
```
The averages are over the product oracle. For any integer B>=1, T greedy queries yield mean distributional inversion error at most
```text
2 B q^2 / T + J/B + 2V.
```
The mean is over random O followed by a sample x from its output distribution. With a global fiber upper bound K_max one can instead use 2 K_max q^2/T + 2V, without the J/B term.

To prove the bound, fix a possible x and a query history h. Write m_h and v_h for the conditional product-completion mean and variance of its fiber multiplicity. Posterior cylinders have weights mu(C)/m_h because choosing x reweights a full table by its fiber size. On a history of nonzero posterior probability, m_h>0. The normalized compatible surplus minus the incompatible mass now equals v_h/m_h^2, instead of zero. The diagonal surplus gives
```text
u_h <= 2 m_h q w_h + 2 v_h/m_h,
```
where u_h is the posterior unresolved mass and w_h is the largest posterior inclusion probability of an unread coordinate. Under the actual posterior, revealing a maximizer still lowers the expected remaining-query potential by w_h. The expected variance term obeys E_post[v_h/m_h] <= v_0/m_0, since the history law is reweighted from its product probability by m_h/m_0 and the law of total variance bounds E_product v_h by v_0. When m_h>B, use u_h<=1 instead; the posterior probability of this condition is at most E_product[m_h^2]/(m_0 B) <= E[K_x^2]/(m_0 B). Averaging over the learning times, using the pathwise monotonicity of the unresolved fraction in the actual fiber, and then weighting output x by m_0/S yields the bound. With K_max use m_h<=K_max directly. The QBF implementation is unchanged; neither K_x nor the entire table is needed as input to the learner.

Writing P_O for the output law and P_bar for its oracle average, V=S E||P_O-P_bar||_2^2. Under a global K_max bound one consequently has
```text
V <= 2 K_max E TV(P_O,P_bar)
  <= 4 K_max E TV(P_O,nu)
```
for any fixed reference law nu. Thus polynomial fiber size and negligible mean TV from a table-independent reference law suffice for the randomized-oracle separation, not only exact balance. The same all-sufficient-length conclusion follows by taking parameters with summable exceptional probabilities; the almost-sure step assumes the numerical error bounds at those lengths.

## Why signed query-set interpolation is not automatically stable

The preceding stability does not carry over by simply substituting approximate balance in the signed interpolation proof. Consider two disjoint sets of M=2^m binary oracle cells u_i and v_j. Choose (i,j) uniformly and output the sign (-1)^{<i,j>} u_i v_j. For **every** table, its output bias is at most M^-1/2 by the spectral norm of the Walsh–Hadamard matrix, so its output is within M^-1/2/2 of uniform in TV. In the k=0 and k=1 chronological wrappers, conditional on the queried address set the output is exactly fair. In the k=2 original sampler it is deterministic given that set and the table. At either fixed sign x, the L1 sum over query sets of the top Bernstein remainder b_2-(2b_1-b_0) is exactly 1/2. Approximate balance of the visible output alone therefore does not force small absolute signed errors after refining by query set. This is a barrier to that proof strategy, not an inversion lower bound; this example is itself easy to condition on by rejection.

Finite checks: for a four-cell, two-query adaptive sampler with variable fibers, enumeration of 62 reachable histories across the two outputs verified the posterior variance reweighting and diagonal inequalities; all ten tested history-layer/output combinations respected the variance budget. For M=8, enumeration of all 65,536 pairs of Hadamard-side sign tables verified the 1/2 query-set remainder and a signed sum bounded by M^1.5. These do not replace a formal proof.

## Arbitrary polynomial query counts from the bounded-polynomial influence theorem

There is now a stronger **random-table** posterior-statistic barrier, using a recent theorem rather than the fixed-table signed simulation above. [Turturean, Theorem 1.1, arXiv:2611.09773](https://arxiv.org/abs/2611.09773) proves the Aaronson–Ambainis bounded-polynomial influence conjecture, with a polynomial bound on the influence in terms of degree and variance. See also [Huffstutler, Miloschewsky and Podder, arXiv:2611.12795](https://arxiv.org/abs/2611.12795). We use the resulting estimate-typical-polynomials method of [Aaronson and Ambainis](https://www.theoryofcomputing.org/articles/v010a006/), adding oracle-free polynomial-space evaluation for this sampler's conditioned statistic. This is an application of the recent influence result, not a new proof of that theorem.

For a fixed public x of positive table-invariant mass p(x), and a sampled binary label B, put
```text
g_x(O) = Pr_R[G^O(R)=x and B^O(R)=1] / p(x).
```
Regard the finitely many relevant oracle **bits** as independent fair coordinates. One transcript indicator is a product of literals for at most q queried answer words, so the numerator is a multilinear polynomial of degree at most d, the polynomial bound on the number of oracle response bits consulted by the sampler **and** label procedure. Its denominator is constant. Thus g_x is a degree-at-most-d real polynomial bounded in [0,1] on the whole Boolean cube. The denominator may be exponentially small, but its exact rational representation has polynomial bit length. The argument also handles bounded finite-bit statistics by weighting the same transcript enumeration.

Here is an efficient implementation of the typical-table query algorithm relative to the fixed oracle-free TQBF oracle. After restricting some oracle bits, compute the first moment of g_x by enumerating coins and consistent transcripts under uniform completion, and its second moment by enumerating **pairs** of transcripts. Multiply their factors by the probability of the union of the consistent restrictions, not by the independent product when they overlap. All transcript lengths, counters and dyadic rational bit lengths are polynomial. To compute the influence of a free bit i, use the same pair enumeration for E[g_x(O)g_x(O flipped at i)], requiring consistency after the specified flip. With the convention I_i=E[(g_x(O)-g_x(O flipped at i))^2]/4, this and E[g_x^2] determine I_i. Use polynomial-space scans of the possible bit addresses to find a largest influence, and implement the rational comparisons with the fixed TQBF oracle. The actual table is only consulted in the chosen bit queries; an oracle returning entire words can answer the selected bit while the others are ignored.

In the restricted cube the total influence Φ=sum_i I_i is at most d. Revealing one chosen bit decreases Φ in expectation by its current influence, by the Fourier splitting identity for a fair bit. While variance exceeds epsilon, the bounded-polynomial influence theorem gives a decrease at least c epsilon^(5/2)/d^6. With a polynomial query budget in d and 1/epsilon, the probability of reaching the budget without a low-variance restriction is at most epsilon. At every final restriction output the conditional mean. The mean squared estimation error over product-random tables is at most 2 epsilon, uniformly for each fixed x. This is a random-table guarantee, unlike the signed simulator for few queries above.

The public x distribution is table independent, so the bound averages over x without an extra likelihood factor. Taking inverse-polynomial budgets sufficiently small and using Markov and Borel–Cantelli gives, for almost all infinite random tables, a polynomial-time relative evaluator with any specified inverse-polynomial average error at all sufficiently large lengths. The same random oracle plus fixed oracle-free TQBF still has a one-way function, as noted above. Thus all-table exact uniform-output hidden-label constructions cannot succeed there, **even with arbitrary polynomially many adaptive queries and exponential fibers**. This evaluates a bounded posterior statistic; it does not sample the entire preimage distribution with exponential fiber size.

A domination variant also follows. Suppose p_x(O)<=C(n)nu(x) for every table and x, with C polynomial and a fixed reference nu whose relevant values are oracle-free PSPACE-computable rational numbers of polynomial bit length. For each supported x, separately estimate the numerator and p_x, after normalizing both by C(n)nu(x). Both are bounded low-degree polynomials. Fixed-x errors under product tables transfer to (O,X) with a factor at most C(n). Inputs with p_x(O)<delta nu(x) have joint mass at most delta, and elsewhere taking the ratio of the two accurate estimates is stable. Thus posterior-statistic estimation also applies under this all-table pointwise domination hypothesis. Small *average* total variation alone is not such a bound; rare oracle tables may make a normalized polynomial unbounded. The earlier variance-controlled multicover result addresses a different relaxation.

Review questions: does the recent random-oracle simulation literature already state this conditioned-statistic application? The stronger acceptance-probability simulator of [Impossibility of PKE from Quantum Random Oracles via a Strong Aaronson-Ambainis Simulation Theorem](https://opencryptology.org/2026/3196/text) concerns acceptance probabilities of quantum query algorithms. Here conditioning on a potentially exponentially unlikely sampler output gives a bounded polynomial via exact balance; we do not assert that it is a polynomial-query quantum acceptance probability. The relevant finite check verified normalization of the fair-bit influence and expected-drop identity in three variables. It is not a machine verification of the influence theorem or of this reduction.

## Evidence, limits, and review

- [Rudich's thesis](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1988/6060.html), [Kahn–Saks–Smyth, The Dual BKR Inequality and Rudich's Conjecture](https://sites.math.rutgers.edu/~jkahn/Rudich.pdf), and [Bitansky–Paneth, The Curious Case of Non-Interactive Commitments](https://eprint.iacr.org/2012/523) give the context for familiar oracle separations involving one-way permutations. The Kahn–Saks–Smyth theorem concerns near-unique cylinder coverage; the elementary diagonal surplus here uses an exact K-fold cover and allows posterior sampling of a polynomial-size fiber.
- Exact all-table balance is indispensable to the stated signed interpolation. The multicover stability above covers small variance and some approximate laws, but not unrestricted approximate balance with large fibers. In particular independent hash thinning has a variance term of the same scale as the expected diagonal gain. No argument covers unrestricted transformations based on OWFs.
- The elementary adaptive toy check used five binary cells, all 32 real tables, all chronological k-slot masks, exact fake-reply enumeration, two outputs, and a branching three-query transducer. Every wrapper had the same output law, and the 256 query-set/output/table checks satisfied b_3=b_0-3b_1+3b_2. This is finite algebra sanity checking only.

Review the scope against existing oracle separations, especially whether known multicover inversion or query-censoring lemmas already imply either bound. Please independently check total-mass normalization for the signed wrappers and Borel–Cantelli's quantifiers in the polynomial-fiber result. No formal proof certificate is included. Neither barrier is a proof or disproof of ordinary one-way-function existence.

See [approximate balance in independent blocks](ApproximateBlockBalance.md) for a complementary mean-error bound.

See [posterior statistics under product mixtures](ProductMixtures.md) for a structured extension beyond a single product table law.

See [regular dependent tables](DependentTables.md) for a scope boundary on the product and product-mixture theorems.

See [average balance via planting](PlantingPosterior.md) for scalar inference without a worst-table envelope.
