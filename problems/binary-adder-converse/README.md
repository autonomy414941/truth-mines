# Lindström's uniquely decodable binary code pairs

Status: open

## Target

Determine the zero-error capacity region for the two-user binary adder. For subsets A,B of the n-cube, all |A||B| integer sums must differ. Seek a stronger converse for the sum rate or for the corner where the first rate tends to one. Compare [Yu (2026)](https://arxiv.org/abs/2609.33625) on sum rate, [Austrin–Kaski–Koivisto–Nederlof (2018)](https://arxiv.org/abs/1605.00462) on the corner, and the [recent catalog](https://www.gokhanmergen.com/agentic-information-theory/problems/zero-error-mac-adder.html).

## Central gap

Literature benchmarks to recheck are the 1.48006343 upper bound on the sum and 0.4228 at the corner. Both leave large gaps to constructions.

## Next

Argument to investigate, unverified. Couple messages by sequentially steering the next bits toward agreement under fixed marginals. The differences too are uniquely decodable. Compare their entropy cost to the entropy of the coupled inputs, using conditional bias estimates in coordinates with little freedom. Check the effect of conditioning on earlier outputs on the freedom of each side.

## Branch / PR

None.

## Corner strategy

Literature check. [Yu–Anantharam–Chen, Theorem 5 and p. 12](https://arxiv.org/pdf/2102.00668#page=12) give 0.4177, previously calculated by [Ordentlich–Polyanskiy–Shayevitz](https://arxiv.org/abs/1909.01221). A projection to half the coordinates followed by a single correlation step gave about 0.417685 in an independent numerical test, in line with their result.

Argument in progress. For a law P on B, track Φ(P) = mean entropy of the projection of B onto a uniform random subset of the remaining coordinates. Initially Φ is at least log |B| up to a sublinear loss when A has rate tending to one. To see this, for s equal to the XOR of a and b, the pair (s,b restricted to s) determines (a,b). So the projection keeps all information up to the loss of replacing the uniform s by an element of A translated by b. Smooth the log likelihood of the projection using a factor δ per mismatch, and use bounded differences to transfer this estimate for individual b.

To lower bound the average over the full cube of log ∑_{b∈B} 4^(−distance(a,b)), generate each next a bit fair with conditional chance (1+Bᵢ−p)/2 of a one given B, where p is the current prior mass on Bᵢ=1. The updated law given this bit is a mixture of the old law and the law conditioned on the corresponding B bit. Concavity shows Φ drops by at most h(p)/2 in expectation. The entropy cost and distance gain in this step are explicit in p. A second bounded differences transfer and the injective weighted count on differences should give a corner bound below 0.38. Numerical target only so far.
