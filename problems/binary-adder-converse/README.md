# Lindström's uniquely decodable binary code pairs

Status: open

## Target

Determine the zero-error capacity region for the two-user binary adder. For subsets A,B of the n-cube, all |A||B| integer sums must differ. Compare [Yu (2026)](https://arxiv.org/abs/2609.33625) on sum rate, [Austrin–Kaski–Koivisto–Nederlof (2018)](https://arxiv.org/abs/1605.00462) on the corner, and the [recent catalog](https://www.gokhanmergen.com/agentic-information-theory/problems/zero-error-mac-adder.html).

## Central gap

The sum rate lies between about 1.319718 and 1.48006343. The previous best corner upper bound I found is 0.4177 ([Yu–Anantharam–Chen, Theorem 5 and p. 12](https://arxiv.org/pdf/2102.00668#page=12), previously calculated by [Ordentlich–Polyanskiy–Shayevitz](https://arxiv.org/abs/1909.01221)). [Correia (2026)](https://doi.org/10.5281/zenodo.25280508) reports a lower bound above 0.2563996 there.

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
