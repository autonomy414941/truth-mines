# How much wire information must a multiplicative-complexity proof retain?

Research checkpoint, 2026-12-30. The six claims in Statement.lean have proofs in Solution.lean. The applications below use those claims and elementary mathematical arguments. This is a barrier for a class of proofs of unrestricted lower bounds. It leaves the circuit lower bounds themselves open.

## Model

Let A be the affine functions on the n-bit cube over the field of two elements. The wire space V contains A. Each charged gate adjoins a single product uv for arbitrary u,v in V. This is the unrestricted XOR–AND model since all earlier wires remain available, and all affine combinations are free. A chain of k steps therefore describes precisely the information available after k AND gates. Its single-output cost is the least k for which the output belongs to that space.

Write d(V) = dim(V/A). A score p is defined on all spaces of d at most b. Its value at A is zero. It is monotone, increases by at most one on adjoining any one product within the budget, and has a maximum witness of dimension at most r above A. Equivalently, p(V) is the maximum of p(U) over A ≤ U ≤ V with d(U) ≤ r. The score can depend on the particular target, need not be efficient, and need not be invariant under changes of input basis. The proofs use the axioms on arbitrary budget-legal spaces, **including spaces no b-gate circuit need realize**. Dropping this last requirement changes the problem.

The Lean statements use natural numbers. For real scores the same upper bounds follow by taking ceilings, since the relevant posets are finite, the scores are nonnegative by monotonicity, and adding one commutes with ceiling.

## Kernel-checked results

* **Soundness.** If k ≤ b and f has a k-gate computation, then p(A+⟨f⟩) ≤ k for b ≥ 1.
* **Completeness with one spare dimension.** For 1 ≤ b ≤ r+1 and r ≥ 1 there is a single score that agrees with multiplicative complexity truncated at b+1 on every singleton extension. Use the maximum truncated simultaneous cost of an r-dimensional witness (or smaller). Whenever a gate strictly extends a legal space, its predecessor has dimension at most b−1 ≤ r above A, so that predecessor is itself an eligible witness. This construction does not supply an efficient way to evaluate the score.
* **Ceiling with two spare dimensions.** If b ≥ r+2, then p(V) ≤ r max(n−1,0) on every legal V. Thus fixed r rules out every superlinear single-output bound by these scores, even with dimension budgeting.
* **Selection with a prepared prefix.** Let B be the space of a t-gate prefix, t ≤ b. Place B at the leaves of a k-level tree. Each level uses one common affine selector x, and the parent may equal g+xh for any two members of the lower space. For legal V in the resulting space with dim((V+B)/B) ≤ m, one has

      p(V) ≤ t + Σ_{i=0}^{k−1} min(r, 2^i m)       (b ≥ r+2).

  This includes arbitrary table lookup because selecting a or b uses a+x(b−a).
* **Extension with three spare dimensions.** If b ≥ r+3, every such score agrees on its domain with a single score valid at every budget. The extension takes the maximum over the small witnesses. For a product step from an arbitrary large V, an r-dimensional witness in V+⟨uv⟩ has at most one new direction g+uv. Retain its old subspace of dimension at most r−1 above A, then add g,u,v from V. The predecessor costs at most r+2 dimensions and the product at most r+3. This proves the one-step inequality for the extension. This does not assert that three are necessary for extension.
* **Sparse sets.** If b ≥ r+3 and S has at most 2^w elements of the n-bit cube, then

      p(A+⟨1_S⟩) ≤ n + 2wr.

  Each distinct ordered pair in S collides under exactly half the affine bits, by toggling a coordinate on which the pair differs. Successively halve the remaining collisions, initially fewer than 2^(2w), to obtain an injective sketch on S. Every function of these 2w bits is in the selection space, so the extended score of the entire space is at most 2wr. Include affine wires, an image-membership flag and the n coordinates of the decoded representative. Multiply the flag by the n equality bits between input and representative. This uses n further steps. The decoder can be arbitrarily complex. Small score does not imply a small implementation.

## Why the two-spare-dimension bound works

One cannot apply the score directly to a saturated space of all functions of j bits when its dimension exceeds the budget. Instead, let P be that space plus A, and consider a local witness W in the next layer. Charge the number j' = dim((W+P)/P). For positive j', write W = D+⟨f⟩ where D contains W∩P and has codimension one in W. Write f=g+xh with g,h in P and x affine. The predecessor D+⟨g,h⟩ has at most r+1 dimensions above A. Its extension by xh contains W and fits in r+2. Every small witness in the predecessor has at most j'−1 directions outside P. Induction costs at most j' gates to move back one layer. The initial one-coordinate layer is affine. No saturated layer needs to be a legal argument of p.

For the refined estimate keep the prefix B inside P and record dim((W+B)/B)+j'. It cannot increase when stepping to a local predecessor witness, since adding two coefficients in place of one direction increases relative dimension by at most one. Starting with width m, the next width is at most 2m and the current charge is at most min(m,r). Iteration gives the displayed sum.

## Consequences for hardness magnification

Write L=2^n for the number of inputs to the meta-problem asking whether a truth table has AND complexity at most s. Padding with dummy gates, a description with two affine operands per gate and one affine output takes

    W = Σ_{i=1}^s 2(n+i) + n+s+1 = s²+(2n+2)s+n+1

bits. Hence the YES set has at most 2^W elements. The score is at most L+2rW. For all s and r polynomial in n this is L plus a polynomial in log L, irrespective of the complexity of recognizing the YES set. In particular even an arbitrarily nonconstructive score in this class cannot prove an excess larger than every polylogarithm, or an ω(L s²) bound for growing s. The same observation applies to any sparse language at that scale. The constant 1 in front of L cannot be uniformly reduced: for r≥1 the maximum over wires of the binary denominator exponent of their signed mean is a legal one-wire score. Indeed each AND replaces a signed mean by a half-sum of four signed means via (-1)^(uv)=(1+(-1)^u+(-1)^v−(-1)^(u+v))/2. A singleton support gives score L−1 for L≥2.

Another example uses a k-bit address to read one of 2^k data bits. Its local score is at most Σ min(r,2^i), which is o(2^k) for r=o(2^k). The true cost is 2^k−1. Remove the all-zero address datum by a free linear change and output XOR. The remaining coefficients are independent modulo constants. The elimination argument in the companion note gives the lower bound, and the full binary selection tree attains it.

In the dyadic packing of odd address lengths on L−2n inputs, a block of largest address length k has k≥n−2 for n≥5. Assume the remaining 2n inputs hold a predicate on n bits with a fixed n-bit padding check. Even an arbitrary n-bit predicate costs O(2^(n/2)) ANDs by precomputing all monomials on each half and taking one product per left monomial. Compute that prefix and all the smaller blocks by actual circuits. If the budget is at least L, they fit for large n. Apply the selector result to the largest block. Its actual cost 2^k−1 is replaced by o(L) in the score for r=o(L). The block and prefix together fit as a small output space (one extra direction relative to the prefix), so either XOR or one extra OR costs at most one more step. Consequently such scores miss the L baseline by Ω(L) on these packed targets. This argument uses no assumption about P versus NP.

## Scope and literature

The obstruction uses neither largeness nor efficient recognition of a truth-table property. It is distinct from the conditional natural-proofs barrier of Razborov and Rudich. No oracle class separation is proved. The identities concern explicit Boolean products and affine operations. They give no claim of evading relativization or algebrization. In particular the proof does not constrain a step rule that is required only on realizable computation histories, or a global invariant lacking a small maximum witness.

Relevant comparisons include [Braulov et al. on multiplicative complexity](https://arxiv.org/abs/2612.22834), [limits of gate elimination](https://doi.org/10.1016/j.jcss.2018.04.005), [sparse-language magnification](https://eccc.weizmann.ac.il/report/2019/118/) and [hardness magnification and locality](https://arxiv.org/abs/1911.08297). Locality here refers specifically to a maximum over small subspaces of available wires, not oracle fan-in in magnification. This checkpoint makes no claim of external priority or readiness for a results PR.
