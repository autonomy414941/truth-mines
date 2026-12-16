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
