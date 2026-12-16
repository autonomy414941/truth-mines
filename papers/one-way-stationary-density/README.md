# Stationary zero-entropy density estimation and one-way functions

**Status.** Draft for review of the stationary construction, recognition of rotated tags, and comparison with known distributional inversion results. This is a characterization, not an unconditional construction of a one-way function.

## Statement

There is a fixed, stationary binary process S with full support, supported on periodic trajectories, and with entropy rate zero. Its length-N marginal S_N has an exact, uniform, worst-case polynomial-time sampler. For a randomized polynomial-time algorithm E, define
```text
err_E(N) = Pr_{X ~ S_N, E} [ |E(X) - log_2(1 / S_N(X))| > 3 ] .
```
Ordinary one-way functions exist if and only if every such E has err_E(N) > N^-3 at all sufficiently large lengths N. Neither stationarity nor zero entropy here asserts ergodicity. As usual, E may output a finite rational representation of a log probability. The process is a single fixed source, not a source chosen in response to E.

## A stationary sampler with readable, rare components

Enumerate clocked uniform samplers D[i,n]. An index i identifies a machine and allows at least n^(i+1) source steps; use a redundant enumeration so every polynomial-time sampler family occurs at a sufficiently large index. A universal implementation uses at most 2^{O(i)}(n+2)^{O(i+1)} ordinary steps and random bits, and outputs at most that many bits. Invalid machines output a fixed default word. Choose i>=1 with probability 2^-i, independently choose k>=0 with probability 2^(-k-1), and choose n uniformly from [2^k,2^(k+1)). Thus the mass of any particular n is Theta(n^-2). Write w(i,n) for the joint weight.

Fix a sufficiently large absolute constant c. Let A=A(i,n) be the smallest power of two at least [2^i(n+2)^{i+1}]^c. This allows the simulation just described, and ensures that the tag lengths and random seed budgets are, say, below A/16. Given x sampled from D[i,n], form a nonzero A-bit word P with a uniquely recognizable cyclic start: a run of three 1s followed by two 0s, a Manchester encoding of a self-delimiting (i,n,x), then zeros, at least two. Data Manchester pairs are 01 and 10; therefore runs of 1s in the data have length at most two. The only cyclic run of three is the marker, and its start determines the word's origin and unambiguously recovers the tag. (Increasing the absolute padding constant covers the smallest parameters.)

Draw a uniform A-bit R and let W be the length-2A word R followed by R xor P. Independently choose a uniform cyclic phase r in [0,2A); output the periodic sequence obtained by repeating W from phase r. The exact uniform phase is sampled with log_2(2A) fair bits. Uniform phase makes each conditional component stationary, hence the mixture is stationary. For a requested prefix N<=A, all visited coordinates of R modulo A are distinct, and the optional XOR constants do not affect the uniform law of the prefix. Therefore to sample an N-bit prefix, truncate the geometric choices of i and k as soon as a lower bound for A exceeds N; on that branch output N fair bits. For the remaining choices compute A (with capped arithmetic) and output N fair bits if A>=N. Otherwise A<N, so D[i,n], the mask, the exact phase, and the necessary repetitions all fit within a worst-case fixed polynomial in N. This proves exact sampling with consistency. The mixture assigns positive probability to A>=N, so its marginal has full support. It is a countable mixture of periodic trajectories. For any epsilon>0 a finite set of trajectories carries mass 1-epsilon, so the prefix entropy is bounded by 1+log(size of that set)+epsilon N; its normalized limit is zero.

## Recovering the weight of a tagged sample

Fix i,n,x in the support of a component and N>=2A. Generate a length-N prefix z of the corresponding periodic trajectory using independent R and r. The XOR of the two first A-bit halves is the rotation of P by r modulo A, hence yields (i,n,x) uniquely within the scale A. Exactly two phases r modulo 2A are compatible with that rotation; for each there is exactly one compatible mask R. The conditional component weight of z is exactly
```text
w(i,n) D[i,n](x) 2^-A / A.
```
A smaller power-of-two scale has period 2A' dividing A, whereas z's first 2A bits do not have period A (their half-XOR is nonzero). All larger scales A'>=2A have uniform first 2A bits. Their total contribution to z is at most 2^-2A. Since a positive D[i,n](x) is at least two to the negative seed budget, and that budget is at most A/16, the larger-scale contribution is negligible relative to the tagged contribution, already for fixed i and all sufficiently large n. In particular,
```text
-log_2 S_N(z) = A + log_2 A - log_2 w(i,n) - log_2 D[i,n](x) + o(1)
```
uniformly over all such masks, phases, and x as n tends to infinity at fixed i. The sign of the o(1) is nonpositive, since the extra component mass is nonnegative. This equation remains valid if N exceeds 2A, as the upper bound on contamination used only the first 2A bits.

## One-way functions imply all-sufficient-length hardness

Use the [Håstad–Impagliazzo–Levin–Luby implication](https://doi.org/10.1137/S0097539793244708) from an ordinary one-way function to a polynomial-time pseudorandom generator G from n bits to 2n bits. One fixed family index i represents
```text
D[i,n] = ( U_{2n} + G(U_n) )/2 .
```
On outputs of G the negative log probability of D[i,n] is at most n+1. For uniform inputs outside the range of G it is 2n+1, and the exceptional fraction is at most 2^-n. For every sufficiently large N choose the largest power of two A<=N/2 and a canonical n with A(i,n)=A. Such n exists for all large scales because the ratio of successive unrounded scales tends to one at this fixed i. The choice has n=Theta_i(N^{1/d_i}) for a fixed positive degree d_i, and is computable by monotone search.

If an evaluator makes errors on at most N^-3 overall mass at such a length, its conditional error when sampling the tagged component (i,n) is at most N^-3/w(i,n)=o(1). Thus, by generating the tagged prefix from a candidate x, subtracting A+log_2 A-log_2 w(i,n) from the output and thresholding midway between n and 2n, it distinguishes the two cases with constant positive advantage. All computations are polynomial in n for fixed i, even though the time exponent may depend on i and the evaluator.

To justify all-sufficient-length hardness, suppose an evaluator succeeds at infinitely many N. Given n, enumerate the polynomially many lengths N assigned to that n by the fixed canonical choice. For each length estimate the signed distinguishing advantage by independent simulation on G(U_n) and U_{2n}, which are both efficiently samplable. Polynomially many trials per length estimate all advantages to small constant accuracy with high probability; use the empirical best positive advantage, or a constant decision if none exceeds the noise margin. At infinitely many n there is a good candidate, so this gives a uniform PRG distinguisher on infinitely many lengths. Learning the sign and choosing a candidate is needed here; simply mixing tests could cancel the advantage. The conclusion contradicts ordinary PRG security.

## No ordinary one-way functions imply infinitely-often density estimates

We record the length bookkeeping for standard distributional inversion, to distinguish the claim from a no-infinitely-often-OWF hypothesis. The argument works for any exact uniform PPT sampler F_N(U_m) whose fixed random bit budget m=m(N) is padded to a monotone polynomial. Adjoin to its output the independent choice of j in [0,m+1] (use dyadic weights within constant factors of uniform), the choice of a pairwise-independent hash h to j bits, and the digest h(u) of the sampler seed u. The induced target is (N,j,h,F_N(u),h(u)). All choices can be put into a single uniform function on seeds of length L by monotone polynomial padding: disjoint consecutive polynomial-sized ranges of L encode N; unused input bits are ignored. Decode N from L, and use a fixed-length hash seed with row truncation for the varying j. Below the first range use any fixed function.

No ordinary one-way functions implies no weak one-way functions (standard weak-to-strong amplification). Consequently, for any prescribed inverse polynomial error in L, there is one uniform inverter whose verified failure is below that error on infinitely many L for this function. Call such an L good and let N be its associated output length. With a sufficiently high fixed exponent in the failure bound, Markov's inequality and a union bound give, for all but (1/2)N^-3 of y~F_N(U_m), small (say at most 1/96) verified failure at that L for every j, when conditioned on F_N(u)=y and that j. This step uses the inverse-polynomial weight of each j, and incurs no error requirement on the other L.

For y with fiber size M, draw h and a uniform candidate digest z of length j. A verified preimage returned on (N,j,h,y,z) certifies occupancy of that cell; there are no false positives. For fixed h, a cell with positive occupancy size c has probability c/M under a real seed conditioned on y, and 2^-j under the uniform digest. Their ratio is at most M/2^j, so the synthetic probability of an occupied but failed cell is at most (M/2^j) times the real failure rate. For j*=ceil(log_2 M), put lambda=M/2^j* in [1/2,1]. Pairwise independence gives expected occupancy count lambda and second moment at most lambda+lambda^2, so occupancy probability is at least lambda/(1+lambda)>=1/3. The verified success probability at the good L is thus larger than 1/4 by a fixed margin. For all j it cannot exceed occupancy, which is at most min(1,M/2^j).

The estimator does not know the good L. On each synthetic digest it tries the fixed inverter for all polynomially many L encoding the given N and verifies returned preimages. A success for the good L is still a success, and false occupancy remains impossible. Estimate each j's success rate by independent sampling to within 1/48 simultaneously with failure probability <=(1/2)N^-3. The largest j with empirical rate at least 1/4 is at least j*, and its true rate is at least 11/48, so 2^j is between M and (48/11)M. Output m-j as the estimate for -log_2 Pr[F_N(U_m)=y]. Its error is below three bits. On infinitely many N this algorithm has failure at most N^-3. Applying it to S proves the converse.

## Prior work, review scope, and verification

- The density-estimation ingredients are classical distributional inversion, hashing, and weak-to-strong amplification. See [Hirahara, Lu, and Ren, Impagliazzo's Worlds Through the Lens of Conditional Kolmogorov Complexity](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2024.110) and [Hirahara, Lu, and Oliveira, One-Way Functions and pKt Complexity, Theorems 7 and 11](https://eccc.weizmann.ac.il/report/2024/136/). The results for all lengths under absence of infinitely-often one-way functions should not be substituted for the ordinary hypothesis without the length bookkeeping above.
- [Nandakumar et al., One-Way Functions and Polynomial-Time Dimension](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX-RANDOM.2026.44) connects efficient infinite sources, prediction/capital functions, and one-way functions. Here the property is pointwise cylinder density on a high fraction of samples at each length, not a gale or per-symbol prediction property. In particular the periodic source does not yield a prediction-dimension gap.
- The candidate contribution is the same-source restriction: one explicit stationary, full-support, entropy-rate-zero source with exact PPT marginals, fixed factor and error budget, and all-sufficient-length hardness. The standard inversion and PRG reductions are not claimed as original. The stationary construction is nonergodic.

Finite sanity check (not a machine-checked theorem): at A=8, with two length-eight toy tags of the stated form containing one Manchester bit, we enumerated all 256 masks and 16 phases per tag. The 4,096 distinct prefixes each had exactly two phase/mask representations and never represented both tags; all 32 phases at the next scale read distinct mask coordinates for their first sixteen bits.

Review questions: do existing stationary-source or universal-density constructions already give this conjunction of restrictions? Are the random-phase tag recognition and larger-scale contamination bounds valid at the exact lengths used by the cryptographic reduction? Formalization or an independently checked proof certificate remains required before Ready.

An [ergodic stationary variant](Ergodic.md) achieves the same characterization with positive entropy rate, using the same tagged mask and reductions.

For the opposite endpoint, [binary one-dependent laws](OneDependent.md) always admit efficient relative density estimates on their own samples, even without stationarity.

[A conditional nonstationary two-dependent counterpart](TwoDependent.md) gives density hardness under one-way permutations, contrasting with the unconditional binary one-dependent evaluator.

[A nearly exponentially mixing variant](NearExponentialMixing.md) gives conditional hardness under one-way permutations for seven symbols at inverse-polynomial accuracy.

[A binary near-exponential variant at fixed three-bit accuracy](BinaryNearExponentialMixing.md) strengthens the conditional mixing result under one-way permutations.
