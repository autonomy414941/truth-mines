# The unit-rate corner of the zero-error binary adder

Suppose A,B are nonempty subsets of the binary n-cube and the map
(a,b) ↦ a+b is injective on A×B. Addition is over the integers in
each coordinate. Write R₁,R₂ for the base-two logarithms of the sizes
divided by n.

**If R₁ tends to one, then limsup R₂ ≤ 0.37965.** More precisely,
[Solution.lean](Solution.lean) (specified in [Statement.lean](Statement.lean)) proves for all t>0

    R₂ ≤ 0.37965 + (1+t)(1−R₁) + 6/t.

The bound applies to each finite code (`finite_bound`) and to the
closure of the downward rate region (`outer`), hence to the corner
(`TruthMines.Results.AdderCorner.corner`). It allows a first codebook of
vanishing density in the cube.

[Austrin, Kaski, Koivisto and Nederlof, Theorem 1](https://arxiv.org/abs/1605.00462)
give 0.4228 at this corner. [Ordentlich, Polyanskiy and Shayevitz](https://arxiv.org/abs/1909.01221)
calculated 0.4177, obtained in [Yu, Anantharam and Chen, Theorem 5
and the numerical consequence on p. 12](https://arxiv.org/pdf/2102.00668#page=12).
The exact corner is open. For comparison, [Correia (2026)](https://doi.org/10.5281/zenodo.25280508)
reports a refinement of Wiman's lower bound giving more than
0.2563996 there. The maximum **sum** rate is a separate question.

## Two counts of differences

Use nats in the proof. Put D = n ln 2 − ln |A|. If f changes by at
most L on a cube edge, [Transfer.lean](Transfer.lean) gives

    E_cube f ≤ E_A f + err(L,u),    err(L,u) = uD + nL²/(8u),    u>0.

Indeed, reveal a uniform member of A bit by bit. For a conditional
bias p the cost of replacing a fair bit by this bit is bounded by
L|p−1/2| ≤ u(ln 2−h(p)) + L²/(8u), with h the binary entropy.
The entropy deficits sum to D.

The differences a−b also determine (a,b), by swapping b and b′ in
a collision. Their coordinates are blank on agreement and give the
bit of b on disagreement. [Counting.lean](Counting.lean) packs any
product weights on this ternary alphabet. We use this twice.

1. For W(x)=∑_{b∈B} 4^(−d(x,b)) with d the Hamming distance, assign
   weight one to a blank and 1/4 to each sign. Thus ∑_{a∈A} W(a)
   is at most (3/2)^n. Jensen and transfer give

       E_cube ln W ≤ n ln(3/2) − ln |A| + err(ln 4,u).

2. For a law P on B let Φ(P) be the mean entropy of the projection
   onto a uniform random subset S of the coordinates. For the uniform
   law U on B we need Φ(U) close to ln |B|. To control sensitivity to
   the mask, smooth the size of the fiber of b by counting each c∈B
   with weight exp(−r d_S(b,c)), where d_S counts mismatches inside S.
   Its logarithm changes by at most r on a mask edge.

   For S the disagreement set of a,b and a fixed c, the three symbol
   weights are 1 for a blank, 1 for matching c and exp(−r) otherwise.
   Summing over pairs costs at most (2+exp(−r))^n for each c. For
   fixed b the map x ↦ x XOR b preserves the uniform law, so we can
   transfer the mean log count from uniform masks to disagreement
   sets, then average over b. Jensen and the exact fiber size lower
   bound on the smoothed count give [Projection.lean](Projection.lean)

       ln |B| − Φ(U) ≤ n ln(2+exp(−r)) − ln |A| + err(r,v).

## Reusing projection entropy

The key lower bound from [Partition.lean](Partition.lean) is

    E_cube ln W ≥ ln |B| + 0.8 Φ(U) − 0.76134 n.

Start with a random word of law U. At a coordinate with current
probability p of a zero, make a query whose answer is zero with
probability (1 + 1[bit=0] − p)/2 given the word. Each answer is
fair conditional on all earlier answers, so the answers form a
uniform word x. Update the law P on B and drop the coordinate from
the set used for Φ. There are two charges.

* The decrease in entropy of the word, in expectation, is

      L(p) = ln 2 − p h(p/2) − (1−p) h((1−p)/2).

  The probability of a disagreement with x is 1/2−p(1−p).
* The expected decrease of Φ is at most h(p)/2. Indeed the posterior
  given answer z is a mixture of the prior and the prior conditioned
  on bit z, with weight P(bit=z) on the latter. By concavity, for any
  projection on the other coordinates, the remaining entropy is at
  least as high on average as if we revealed the bit half the time.
  The random projection originally included that bit half the time.
  The chain rule gives the claimed cost. See [Query.lean](Query.lean)
  and [Potential.lean](Potential.lean).

[Scalar.lean](Scalar.lean) proves on the entire unit interval

    L(p) + ln(4)(1/2−p(1−p)) + 0.4 h(p) ≤ 0.76134.

The derivative of the left side is convex on [0,1/2] away from zero
and vanishes at 1/2. At 0.21545 it lies between zero and 0.00001.
This bounds the maximum by a single evaluation and a linear error.
The logarithms are enclosed by integer computations checked in Lean.

Sum the charges and use Gibbs' inequality on the final posterior
with weights 4^(−d(x,b)). This proves the key bound. Combine it with
both counts at r=16 ln 2, u=t/5 and v=2t to get the rate inequality.
