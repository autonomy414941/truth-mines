# Global separable concave objectives on Poisson-binomial laws

Fix h >= 1 and a continuous strictly concave function phi on [0,1], differentiable on (0,1). Any maximum of sum_{k=0}^h phi(f_k) over the Poisson-binomial family f is attained at an iid Bernoulli parameter, necessarily interior.

A face on which one coin is deterministic cannot contain an optimizer. Replace that coin by a fair one. This gives an equal mixture of the two distinct shifted copies of the distribution of the remaining coins, embedded in the same h+1 slots. The copies have identical objectives and strict concavity makes the mixture strictly improve them.

At an interior optimizer, d_k = phi'(f_{k+1}) - phi'(f_k), for k=0,...,h-1, changes sign at most once, from negative to positive: f is strictly log-concave by Newton (h>=2). The sequence d is not identically zero because the positive Poisson-binomial pmf cannot be uniform for h>=2. Suppose two parameters a,b differ, and let g be the pmf of the other h-2 coins. Their stationarity equations are (1-b)A+bB=0 and (1-a)A+aB=0, with A=sum g_k d_k, B=sum g_k d_{k+1}, hence A=B=0. On indices k=0,...,h-1 set g_k=0 outside [0,h-2]. The ratio g_{k-1}/g_k strictly increases from 0 to infinity (Newton, with no interior ratio when h=2). If d has only one weak sign, A or B is nonzero because their weights together cover all indices. Otherwise choose a positive finite c strictly between the ratios at the last negative and first positive entry. Every summand (g_{k-1}-c g_k)d_k is nonnegative, and those with nonzero d are strictly positive. Thus B-cA>0, contradiction. This proves all parameters agree; h=1 is immediate.

Apply this to phi=x^alpha for 0<alpha<1, -x log x for alpha=1 and -x^alpha for alpha>1. It reduces the unrestricted scalar global Rényi optimization to iid, even at alpha>2 (it does not imply a fair iid optimizer above 2). With binomial_escort_bias.md the fair vector uniquely optimizes for 0<alpha<=2.

## Application to dependent rows

Let each of h independent rows take values in {0,1}^n and have a real-stable probability generating polynomial (not necessarily identical). Then the probability generating polynomial of their coordinate sums is the product of the row polynomials; it is real stable. Fixing any prefix of observed sum coordinates extracts their coefficients by taking partial derivatives and specializing those variables to zero; specialize unobserved coordinates except the next to one. Standard closures of real stability under derivatives and real specializations give a nonzero real-rooted polynomial whenever the conditioning event has positive probability. The normalized polynomial has nonnegative coefficients and degree <=h. Factor it into Bernoulli generating factors, with deterministic zeros/ones permitted. Each conditional next-coordinate pmf therefore has fair Bin(h,1/2) as a Rényi upper bound throughout (0,2]. For alpha different from one the conditional power sums are multiplied by the prefix probabilities to power alpha and added; iterate the bound, in its correct direction, over all coordinates. At one use the entropy chain rule. Equality implies every positive-prefix conditional is fair by the scalar uniqueness, so the sum distribution is the product of fair binomials.

Compare Hillion--Johnson, arXiv:1810.09791, Sec. 4: this is a global optimization theorem, not their stronger coordinate-monotonicity or all-direction concavity conjectures. Compare Yu, arXiv:1010.2043: fixed-mean Shannon comparison, not the unrestricted trace-objective conclusion. Standard stability closures are from Borcea--Branden--Liggett, arXiv:0707.2340. No priority or independent-review claim.

## Direct two-dimensional case without stability

Take h iid rows in {0,1}^2 from an arbitrary law, and write S and T
for the two column sums. Given any particular first-column bit pattern
of weight k with positive probability, the second-column bits remain
independent, with conditional success probabilities p_1 on the k ones
and p_0 on the other rows. Hence the conditional law of T given S=k is
Bin(k,p_1) + Bin(h-k,p_0), since the distribution does not depend on the
specific first-column pattern. Cases with an unused conditional
probability simply omit that factor. Apply the scalar bound to each
conditional law and to S itself. This proves the two-dimensional case
of Gu, arXiv:1809.07364, Conjecture 5.4, throughout 0<alpha<=2 and for
arbitrary h. It does not extend by this argument to arbitrary three
or more columns: a prefix of two column sums does not determine the
counts of the four possible two-bit row types.

An exhaustive floating-point sanity check over h=1,...,6, Bernoulli
parameters in {0,1/4,1/2,3/4,1}, and orders 1/4,1/2,0.9,1.1,1.5,1.9,2
made 136,710 comparisons and found no violations. This is not a proof
certificate. The stationarity and conditional reductions above remain
pending independent mathematical review.
