# Lindström's uniquely decodable binary code pairs

Status: parked

## Target

Determine the zero-error capacity region for the two-user binary adder. For subsets A,B of the n-cube, all |A||B| integer sums must differ. Compare [Yu (2026)](https://arxiv.org/abs/2609.33625) on sum rate, [Austrin–Kaski–Koivisto–Nederlof (2018)](https://arxiv.org/abs/1605.00462) on the corner, and the [recent catalog](https://www.gokhanmergen.com/agentic-information-theory/problems/zero-error-mac-adder.html).

## Central gap

The sum rate previously lay between about 1.319718 and 1.48006343. The previous best corner upper bound I found is 0.4177 ([Yu–Anantharam–Chen, Theorem 5 and p. 12](https://arxiv.org/pdf/2102.00668#page=12), previously calculated by [Ordentlich–Polyanskiy–Shayevitz](https://arxiv.org/abs/1909.01221)). [Correia (2026)](https://doi.org/10.5281/zenodo.25280508) reports a lower bound above 0.2563996 there.

## New corner converse

Lean. [PR #632](https://github.com/tomato414941/truth-mines/pull/632) on binary-adder-corner proves that in the closed region a unit first rate forces second rate at most 0.37965. The finite inequalities give R₂ ≤ 0.37965+(1+t)(1−R₁)+6/t for every t>0. All 14 modules passed local builds and compiled axiom audit and the static gate passed.

For any law P on B, track Φ(P), the mean entropy of the projection of B onto a uniform random subset of the remaining coordinates. Initially Φ is at least log |B| up to a small loss when A has rate tending to one. For s equal to the XOR of a and b, the pair (s,b restricted to s) determines (a,b). Smooth the projection fiber count by allowing a factor 2^(-16) per mismatch. Sum the weights over differences, then use bounded changes of the log count to transfer to uniform s for each b.

To lower bound the average over the full cube of log ∑_{b∈B} 4^(−distance(a,b)), generate each next a bit fair with conditional chance (1+Bᵢ−p)/2 of a one given B, where p is the current prior mass on Bᵢ=1. The updated law given this bit is a mixture of the old law and the law conditioned on the corresponding B bit. Concavity shows Φ drops by at most h(p)/2 in expectation. The entropy cost plus distance times ln 4 plus 0.4 h(p) is at most 0.76134 nats. A second bounded differences transfer and the injective weighted count on differences finish.

## Next

Seek an improvement for the maximum sum rate. In the symmetric regime neither first code need have rate tending to one. A possible alternative to transferring from the full cube is to condition on previous sums or disagreements, maintaining independence given an auxiliary label, as in Yu's section argument. Investigate the entropy cost of the labels and how much correlation can be introduced while preserving the marginals.

## Sum rate exploration

The corner result merged after independent review in #632.

Argument. Let D be Hamming distance, tilt the pair law by 2^(tD), p the new mean distance per coordinate and s=1−2^(−t). Mark each disagreement with probability s, recording its position and orientation. Given these marks, the tilt cancels on all remaining positions so the words become conditionally independent. The usual conditional entropy bound with Yu's concave function J gives

R ≤ t(p−1/2) + min{h(p)+1−p, h(z)+z+(1−z)J((p−z)/(1−z))−p h(s)}, z=ps,

where R is the sum rate, h binary entropy, and one first complements the second code as needed to ensure mean distance at least n/2. This follows by Jensen on the partition sum, bounding the tilted entropy first unconditionally, then via the marks. Computation. Numerically minimizing the worst case over t gives about 1.48817 at t≈0.480 and p≈0.52043. This single tilt misses Yu's bound. Try several tilts with linked partition functions, or use extra information about conditional coordinate biases.

A separate question for larger alphabets is whether a strict zero-error gap holds at all. The conditional independence behind the tilt only needs marks on special symbol pairs and might work there without proving global stability of the maximizing laws.

## A new strategy for the sum rate

Argument in progress. Yu's successive sections at disagreement coordinates reduce to codes conditional on a common word. To saturate the independent-bit entropy bound J(q) with q<1/2, those subcodes must have biases of magnitude √(1−2q) in the same direction. Apply a second projection argument to each subcode in the opposite orientation. Align the biases by flipping both inputs, and keep track of their average signed sum, including the labels of the projected agreement coordinates. The conditional entropy bound for the difference should lose an extra term for the residual common bias. This could feed back into the first projection argument.

## A continuous tilt and a bias correction

Lean. The two-stage bound below yields 1.479906718 bits per use. Use natural logarithms and L=ln 2. G counts disagreements and c_i=X_i−Y_i is signed disagreement. For t≥0 consider the estimate, uniform in all real fields b_i,

    log ∑ exp(t G + w(t) ∑(2 b_i c_i−b_i²)) ≤ n A(t).

Write S for the partition sum. At a maximum in t of log S−n A(t), the expectation of G+w'(t)∑(2 b_i c_i−b_i²) equals n A'(t) (≤ at the initial endpoint). Thus it suffices to upper bound log S by n a(t)+D(t) (log S)' with D≥0, and exhibit A≥a+D A' up to a terminal point T where w(T)=0 and A(T)≥log(2+exp T) by counting.

Tilt by tG, marking each disagreement independently with probability p=1−exp(−t), recording its orientation. Each mark has raw factor β=exp t−1. Conditioned on all marks and orientations the two input words are independent. In an unmarked coordinate of such a rectangle let g=Pr[X≠Y], c=E(X−Y) and y=1−E(X+Y). Then y²=1−2g+c². Holding y fixed, the law of the sum has entropy H at most the value at c=0 minus L c²/2 by the tangent there. The value at zero is 2h((1+y)/2)−L(1−y²)/2. Majorize 2h by its even Taylor polynomial and take a tangent in y² at R. With C=1+R/3+R²/5+… this gives

    H ≤ B + λ g − C c²,   λ=2C−L.

For arbitrary r≥0, the field 2r b_i c costs at most r² b_i²/C by completing the square. For marked coordinates, summing over orientations gives 2 cosh(2r b_i). Set ν=L−log q−B, D=(1−p)λ+pν and a=B+log(1+β q). Here q is free, ideally (1−R)/2. The marked fraction in the budget is s=β q/(1+β q). The remaining scalar inequality is

    (1−s)exp(r² b_i²/C)+s cosh(2r b_i) ≤ exp(r b_i²),

which holds if 1≤C≤3/2 and 0≤r≤1/(2s+(1−s)/C). Use cosh x ≤ (1+x²/3) exp(x²/6), increase the Gaussian variance to 1/(2C) adjusting the linear factor, and apply 1+u≤exp u. Taking r=w−D w' proves the required log derivative bound. This avoids restrictions on the distribution of biases across coordinates.

Use this biased theorem down to t₀ about 0.116 nats. Then apply it to the reflected code on the unmarked coordinates in a second tilt argument over 0≤t≤t₀, now with no fields. Gibbs and the choice b_i=E(X+Y−1) for the reflected code give the improved entropy line on independent rectangles with B=A(t₀)−t₀−w(t₀), λ=t₀+2w(t₀), by y²≥1−2g. Propagate this line to t=0. The exact proof uses fields and scores so the conditional laws need no positivity assumption on either marginal.


## Certified sum-rate bound

Lean. The new finite bound is ln(|A||B|) ≤ 1.025793168 n for all uniquely decodable binary code pairs. The capacity corollary gives at most 1.479906718 bits. This improves the best previous upper bound I found of 1.480063425539 in [Yu, Theorem 1.2](https://arxiv.org/pdf/2609.33625#page=2). The [December 16 summary](https://github.com/gokhanmergen/agentic-information-theory/blob/main/attempts/zero-error-mac-adder/2026-12-16-gemini-referee.md) reports a lower bound above 1.319718286.

The proof uses p from 0.11 to 0.565 in the first stage, then 0 to 0.11 in the second. At the join w=0.356199960 and A−t=0.967651779. The reflected trajectory allows 0.967651799 for A−t at this junction. The local score uses u(y)=y+y³/3+…+y¹¹/11 and log probabilities proportional to (exp(2u),2,exp(−2u)). The entropy deficit minorant 2u y−2 ln cosh u ≥ y²+y⁴/6+…+y¹²/66 follows by differentiation, as tanh u≤y on y≥0. The polynomial checks transform x to z/(1+z) and verify the coefficients after clearing denominators by integer arithmetic in the kernel.

Next. The true sum capacity and corner both remain open. Potential larger gains need new information across coordinates. A candidate is to track the variation in the conditional signed disagreements under successive marks rather than replacing all such information by a quadratic bound. One could also search for new lower bounds using the adaptive interval decomposition from the December attempts.

[PR #671](https://github.com/tomato414941/truth-mines/pull/671) contains the proof. All 20 changed modules and six downstream importers passed build and compiled axiom audit, and the static submission gate passed. Parking the broader problem at the checkpoint.

## Affine-side coset-leader refinement (argument and finite graph check, not Lean)

Let the first code contain a full affine coset Hb=beta, where the parity check H has rank d. Partition the second code by the syndrome of b plus beta. For any syndrome r, choose a minimum weight representative e_r, and write rho(r)=weight(e_r). If two second-code words b,b' in that syndrome agreed on supp(e_r), then a=b' XOR e_r and a'=b XOR e_r both belong to the affine first code and a+b=a'+b' as integer sums: where b and b' differ e_r is zero, and where they coincide the two identities match. Therefore |B| <= sum_r 2^rho(r) <= 3^d, the last step by representatives from any column basis. The coarse 3^d bound already follows from Weldon's shattered-coordinate argument as described by Ordentlich--Shayevitz (arXiv:1412.8415, Section 2); the difference here is the code-specific coset-leader refinement and equality classification, not a new coarse bound. Shi--Watanabe's 1994 and 1996 papers are directly relevant to the affine model; their public abstracts describe lower bounds and constructions, and full-text overlap with the refinement was not verified.

Equality in 3^d requires the full-basis syndrome to have coset-leader weight d. In basis coordinates, this forces each column to be zero or a basis unit (a column of weight >=2 would shorten the representative). Thus the affine side is defined by disjoint nonempty parity blocks and unrestricted coordinates. Simultaneously flip bits in both codes to reduce the affine side to zero check syndrome. Within a fixed second-code syndrome, two words avoid an integer-sum collision exactly when they are complementary on some even-size parity block of odd second-code syndrome: on a proper subset of any block the even-parity code projects surjectively, and a full-block difference belongs to it only for even size. At each such active block, one fixed coordinate distinguishes complements, giving an upper bound of 2^(number of active blocks) in the syndrome; attain this via independent choices of fixed complementary odd words, fixing the rest. Different syndromes cause no collision. Consequently the exact maximum in the disjoint-block model is 3^j 2^(d-j) for j even-size blocks, and equality in 3^d holds precisely when all nonempty blocks have even size. Exact maximum-clique searches for all 464 linear subspaces of cubes n=1..5, accounting for common coordinate reflections to cover affine translates, found 49 equality cases and agreed with the classification.

A nonlinear extension of the known shattered-coordinate count: if the projection of A onto a k-coordinate set has Hamming covering radius r, then |B| <= 3^(n-k) sum_{j<=r} binom(k,j) 2^j. For each b choose an a whose projection is within r of the bitwise complement of b and count the distinct sums. Thus a positive second rate with k=n-o(n) forces linear covering radius on such projections; rate near one alone does not force small covering radius. This extension is a restricted obstruction, not a renewed bound on the general corner. Reopen with a structural guarantee accounting for holes in near-full projections, a way to exploit multiplicities beyond the known soft shattering bounds, or a different global sum-rate strategy. No new general rate theorem or PR.
