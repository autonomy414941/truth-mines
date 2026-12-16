# The log-rank conjecture for total Boolean communication

Status: open

## Target

Show that every finite total Boolean matrix of real rank r admits a deterministic two-party communication protocol using log(2+r)^O(1) bits, or give a counterexample. A monochromatic rectangle of relative mass exp(−log(2+r)^O(1)) under every product law would suffice. See [Song and Zhang, Theorems 1.1 and 3.1](https://hexagonmath.org/pdf/2612.01226v1#page=6).

## Central gap

The December upper bound is O(r^(1/3) log⁷(2r)). A Boolean pairing in real rank r is simultaneously an integral bilinear form taking only the values zero and one. Try to exploit the high tensor powers and place-dependent subspace costs in [Euclidean and arithmetic tensor geometry](https://github.com/openai/math/blob/main/CONTENTS.md#family-385) to find a large pair of orthogonal difference spaces. The goal is to force small description cost on one margin or a large rank drop after conditioning.

For XOR functions, [Zhang §4](https://arxiv.org/pdf/2611.03452#page=24) asks whether the O(4^d log s) parity decision tree bound for binary degree d and Fourier sparsity s improves to O(2^d log s) or better. The top alternating d-tensor has binary contraction ranks at most 2^(d−2) log₂ s. At independent symbolic anchors the available comparison loses a further 2^(d−2). Contract instead along one formal Frobenius orbit. This costs a factor under four by two finite-field rank comparisons, proved in the log. It remains to recover a low-codimension vanishing subspace from this restricted rank test.

A second rank test works at fully generic independent anchors. Filtering the algebra of functions of the binary entries gives the commutative square-zero algebra. A generic basis change and a second filtration reduce the comparison to the normalized rank ρ_k of multiplying by a k by k determinant in that algebra. See the log for proof. Even ρ_2=3/8 and diagonal blocks improve the exponential loss, but the asymptotics are unclear.

Lean now checks the full consequence of the paired comparison. For a Boolean phase of degree at most k+2 with real XOR sign rank r there is a parity decision tree of depth at most 1+2(32/3)^floor(k/2) 4^(k mod 2) ceil(log₂ r). This replaces 4^d by (√(32/3))^d up to absolute constants. The binary mean-rank constant for a pair of alternating slots is optimal by the scalar two-by-two determinant. A one-parameter rank argument gives the radical property, and reduction of binary power series descends the subspace.

## Ruled out

* Argument. The binary rank bound alone cannot imply the conjecture. Binary inner product on m bits has binary rank m and needs order m deterministic bits by the real rank of its sign matrix. It is essential to exploit the bounded integral lift.

* Argument. The address-of-an-address matrix in the log has rank at most L² and small interactive cost, yet even constant-advantage simultaneous messages need order L bits under the product law. Its complete bipartite tensor products also have rank at least binom(L,k)^k for k≤L.
* Argument. A cubic in Plücker coordinates can vanish to order k at every binary k-plane by stacking a generic matrix with its square, so generic rank cannot be compared by a naive uniform multiplicity bound at binary planes.

* Argument. A decomposition of the determinant on k vectors over an extension of degree e into binary determinants of projected vectors needs order ke terms for large e, by picking basis vectors in simultaneous kernels. This excludes a uniform linear-in-e transfer by exact scalar decompositions.

* Argument. The real fourth moment gives a 1/(k+1) rank fraction for the determinant multiplier. It cannot transfer directly to binary rank, as the projective plane incidence example in the log demonstrates.

* Argument. The grouped Frobenius calculation in the log reaches a common vanishing problem over the subfield of squares. A uniform descent bound for general trilinear slice rank fails over such fields by the independent square-root construction. See inseparable-slice-rank.

## Second turn

* Computation. Elimination over the binary field gives ρ₁ = 1/2, ρ₂ = 6/16, ρ₃ = 156/512 and ρ₄ = 17216/65536. The rows are indexed by subsets S of the k by k grid and have support on the unions of S with a perfect matching disjoint from S. The first Frobenius splitting number of the generic determinantal hypersurface is the same unnormalized rank by the colon ideal formula, but [Huang et al.](https://arxiv.org/abs/2609.32955) bound the asymptotic signature and their lower bound decays exponentially.
* Argument. Mixed vanishing on a subspace and its Frobenius twists would suffice. All the twists have the same residual subspace in the binary power-series descent. For a Moore contraction with generic x put R = ker M(x). Under x → x + ty, y in R, the first-order term annihilates R by the tangent condition and symmetry. The Schur complement on R therefore starts to receive correction terms only at order four. The coefficient at order three frees the first two anchors simultaneously along y, y². Whether higher carry terms can be controlled is open.
* Plan. Test amplification of the exterior-algebra comparison, including the ideal of maximal minors in a slightly wider rectangle. Also test whether cheaper evaluations of the top derivative can bypass the generic rank comparison.

* New plan by argument. Address Zhang §4 first question, efficient construction. [Fredriksen v0.4.0](https://github.com/Quantyra/parity-degree-reduction/releases/tag/v0.4.0) gives a randomized per-input policy for an explicit algebraic normal form. Aim for deterministic, everywhere correct evaluation of the improved depth tree. Do not solve symbolic maximum rank. For each polynomial anchor tuple compute a bounded polynomial kernel and take its constant coefficients. Test vanishing on this binary space by maintaining a basis of reachable states under differences acting on the direct sum of translation spaces of the original monomials. Each summand costs at most 2^d dimensions even after many affine restrictions. Lift a failing word and move the anchors one at a time along its directions. On each pencil either a coordinate perturbation raises rank or the whole old kernel persists along a successful move. An n+2 point grid handles the minor and witness tests. Greedily return every coordinate to this grid after each strict rank increase. For a matrix of degree H, polynomial kernel vectors of degree at most nH suffice by counting coefficients against independent rows and peeling off constant terms. Use all bits at large d.

## Next

Seek a dimension-free comparison or a route to polylogarithmic cost beyond binary degree O(log log r). Study the radical of the Moore contraction. Its first derivative frees one anchor. Higher Hasse derivatives introduce carry terms in the Schur complement. Test algebraic cancellation or a mixed orbit and free-anchor construction. Explore the determinant multiplication rank or an amplification of the filtration argument.

## Branch / PR

[PR #629](https://github.com/tomato414941/truth-mines/pull/629) on alternating-tensor-ranks. Merged after the 24 scoped Lean targets, compiled audit, submission gate and independent reviews passed. The full conjecture remains open.
