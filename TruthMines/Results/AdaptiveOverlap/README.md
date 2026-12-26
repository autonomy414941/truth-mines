# From Clifford orbit overlap to adaptive stabilizer protocols

## Finite theorem

Let Q be an arbitrary orthogonal projection and v a pure unit input on W qubits. Let s be the number of **signed** Hermitian Pauli words fixing v. Count the identity. Given 0 <= ε <= 1, suppose that in any pairwise commuting collection of Pauli words with no opposite pair there are at most M words P with

    ||Q P Q|| > ε.

Let b be an upper bound on ||Q U v||² over all Clifford unitaries U. Consider any finite tree of Clifford gates and Pauli measurements. Every operation and decision may depend on all previous outcomes. Allow rejection at any leaves. Write p for the joint probability of acceptance and passing Q. Then

    p (p - ε) <= (1 - ε) M b / s.                                            (1)

In particular p <= ε + sqrt((1-ε) M b/s). There is no transcript count or cost for the number of measurements. No special structure on Q such as low rank, or a limit on the depth of the Clifford circuit, is required. The coefficient one in (1) is attained, for example with a computational basis input, its own rank-one target, the whole Pauli family and any ε<1, using M=s and p=b=1.

Claim.tradeoff in Statement.lean is the only claim. Solution.lean proves it. The theorem holds in arbitrary finite dimension with the word relations specified there. For qubits take both signs of each tensor product of I, X, Y, Z. These are symmetric involutions in complex Hilbert space. Two such words commute or anticommute. A product of two or three is a Pauli times a fourth root of unity, and equality to the reverse product makes it Hermitian, hence a signed word. On a finite space a norm-preserving endomorphism is unitary. Its conjugation on a finite family that it preserves is injective and therefore surjective. Thus the intertwiner predicate gives exactly the usual Clifford group in this example.

Arbitrary finite stabilizer workspace can be provided in v. For N retained qubits the test is Q_N tensored with identity on W-N qubits. Appending stabilizers during a finite protocol can be handled by allocating enough zeros in advance and applying Cliffords. Traced wires can be left idle. Any record-dependent choice of outputs can be implemented by a Clifford permutation. Classical random choices are handled by conditioning on the coins and applying the same upper bound for every choice. The result charges for postselection through the joint success probability. It does not bound the conditional fidelity on an arbitrarily unlikely record.

## Proof

For a subnormalized nonzero branch x write S(x) for the signed words fixing it and s(x) for their number. Let b(x) be the supremum of ||Q U x||² over the Clifford group. Set

    h(x) = (1 - ε) M b(x) / s(x),                    h(0) = 0.

The key fact is that h cannot increase in sum over an adaptive step. Clifford gates transport the stabilizers and preserve the orbit bound. For a measurement of P there are three possibilities.

1. A deterministic measurement has just one surviving child.
2. Some G in S(x) anticommutes with P. Then the two unnormalized children are (I ± PG)x/2. Each (I ± PG)/sqrt(2) is Clifford. Conjugation fixes a word commuting with PG, and sends each anticommuting word R to ±PGR. Both children therefore cost at most h(x)/2.
3. P commutes with S(x) and neither sign is deterministic. Each child has at least twice as many stabilizers, by the disjoint cosets S(x) and (±P)S(x). Also b(child) <= b(x) since each child is an average of Clifford images of x. Again the total cost is at most h(x).

Write d=||x||² and y=||Qx||². The average over S(x) is the orthogonal projection onto its common fixed space. Its compression by Q has norm at most ε+(1-ε)M/s(x). Applying the norm identity for the two orders of a product of projections gives

    y (y - ε d) <= d h(x).

Indeed multiply the bound y-εd <= (1-ε)M d/s(x) by y <= b(x), using nonnegativity of the upper bound. On rejected leaves take y=0. For every real t, the nonnegativity of (y-td)² gives (2t-ε)y <= t²d+h(x). Sum over the leaves using the Born rule and take t=p. This yields (1).

Words.lean and Turn.lean prove the required word and Clifford identities. Measure.lean proves the doubling via disjoint cosets and the Born rule. Overlap.lean proves the compression estimate directly using a finite sum. Guard.lean propagates upper bounds on h, so no existence of a maximizing unitary is needed. Bound.lean carries the linear estimate through the whole tree.

## Why the orbit parameter matters

[Beverland, Campbell, Howard and Kliuchnikov, Theorem 5.3](https://arxiv.org/pdf/1904.01124#page=22) give a normal form for postselected stabilizer computations and develop stabilizer nullity. See also [Balada Gaggioli and Mareček](https://arxiv.org/abs/2610.31115) on tolerated fault patterns under adaptive distillation. A canonical form for one selected record alone does not charge for the probability summed over all records. The new estimate couples the orbit of the **actual** resource to the geometry of the target and keeps the total over a tree. This remains useful when the resource has more qubits than the output and a bare nullity comparison gives no obstruction.

The application below is motivated by [Coble, Coudron, Nelson and Nezhadi, Theorems 1 and 3](https://arxiv.org/abs/2310.01347) on linear Pauli rotation cost for low-energy states, and by the alternating Clifford and shallow circuit models of [Parham](https://arxiv.org/abs/2504.19966). With arbitrary intermediate measurements, even slightly more than N entangled qubits prepared at any prescribed bounded depth can fail exponentially to reach a positive low-energy density on N output qubits. A resource qubit here can be part of a general entangled state. It is not charged per Pauli rotation used in preparing that state.

## Application to bounded-degree low energy

We give the application in detail to specify the scale of (1). This section is a mathematical specialization outside the formal claim, including the code construction and the estimate for the unitary orbit.

There is a family on an unbounded sequence of even N with a sum H of Θ(N) commuting, bounded-degree, bounded-locality, real rational frustration-free projectors. For each fixed D there are δ,e,c>0 with the following property. Start with any m<=(1+δ)N qubits prepared from zeros by depth D with arbitrary disjoint one- and two-qubit gates per layer, counting all m wires of that preparation. Add arbitrary finite stabilizer workspace. Use unrestricted adaptive stabilizer operations as above. At large N the probability of acceptance and H<=eN on the output is at most exp(-cN). In particular a state obtained with nonnegligible success cannot have conditional mean energy <=eN/2. The same family works for every fixed D, with depth-dependent constants.

### Protected factor on a binary code

Use the binary CSS Tanner codes in [Golowich and Kaufman, ITCS 2024, Corollary 11 and Theorems 12, 13 and 16](https://doi.org/10.4230/LIPIcs.ITCS.2024.54). For example take fixed large degree l one above a power of two and inner dimensions a=floor(l/4) and l-a with product expansion for the pair and the dual pair. There are n bits on squares and 2n/l² local check spaces of dimension a(l-a) for each type. Thus at least n/4 logical bits remain. Use a local basis in each check space. Bounded incidence and the small-set boundary and coboundary expansion of Theorem 16 imply that in single-bit Pauli steps from identity to a nontrivial logical Pauli a syndrome of weight at least β n must be crossed, for a fixed β>0. Indeed one component ends outside its stabilizer row space. Its distance from that space changes by at most one per step. As long as this distance is small enough, applying expansion to a minimum representative bounds the syndrome weight below by a positive constant times the distance. This forces a nonzero final distance to be linear and gives the crossing. Local changes of basis cost only a constant in these estimates.

Use one failure projector per check. For fixed small e₀,a₀>0 the band of at most e₀ n failures has a common tensor factor of dimension r>=exp(ρ n) for some ρ>0. Every operator on at most a₀ n bits compresses to identity on this factor tensored with another operator. Here is the argument, as in the protected-sector method of [Wei, Han, Li and Liu, Lemma 20](https://arxiv.org/abs/2609.40220). Every occurring syndrome sector is a Pauli translate of the code by the Pauli basis identity. Connect sectors in the band by all Pauli moves of weight <=a₀ n. A closed walk has stabilizer label up to phase. Its partial syndromes relative to its start weigh at most 2e₀ n and refining each edge into single-bit steps adds at most a₀ n times the incidence. Choose the sum less than β n. The crossing bound rules out a nontrivial logical return. In each component choose paths from a root and use them to identify the logical coordinates. Different paths then agree up to phase. This proves the compression property on the whole band by expanding in Paulis.

### A two-qubit isometry

At each bit append a zero pin with its own penalty for being one. Encode bit and pin together by a rational orthogonal transformation with isometry J on the pinned input given by

    9 J = A = [ 1  -4 ]
              [ 0   6 ]
              [ 4   5 ]
              [ 8  -2 ].

Indeed AᵀA=81 I, and the extension can use successive Householder reflections. Every nonidentity two-qubit Pauli P satisfies ||J* P J||<=η for a common η<1. Equality to one would force the column spaces of A and P A to intersect. With XZ representing Y up to phase, the determinants of [A, P A] for the lexicographic pairs of I, X, Z, XZ are

       0   -693   4032  -4797
   -1152   1845  -2880   3645
   -1152   1845  -2880   3645
    5832  -6525  -1800   1035.

Conjugate the penalties and checks by the tensor product of these transformations. This gives H on N=2n physical qubits. Let Q(λ) be the image of the data band times the span of pin strings of weight <=λ n. It contains the band H<=min(e₀,λ)n and has the logical factor above. For support on at most a₀ n pairs the exact protection still holds, by taking matrix elements on the pins.

Fix z>0. Any word meeting at least z n pairs has compression norm at most exp(-γ(z)n) on Q(λ) for some γ(z)>0 if λ is sufficiently small. For each choice of the incoming and outgoing defect sets, the other pairs contribute at most η^((z-2λ)n). Dropping the data constraints only enlarges this upper bound. Summing over at most exp(2n H₂(λ)) pairs of sets suffices, where H₂ denotes binary entropy in nats. The same bounds hold with additional identity workspace on the test, even for words acting on that workspace.

### Unitary orbit

First set z=a₀ to fix Q₀=Q(λ₀). Thus **every** Pauli compression is within exp(-γ₀N) of identity on the logical factor tensored with another operator. Use zero for that operator in the large-support case. We show b<=exp(-c₀ N) for Q₀, for all m<=2N.

For this unitary estimate absorb any stabilizer preparation into the Clifford. At most 2N extra zeros need be kept. Pull a generating list of 2N output Paulis back through the Clifford. Their binary X components on the zero register span dimension at most 2N. A binary basis change by CNOTs and swaps preserves the zeros and puts all these masks on at most 2N wires. Delete the remaining I and Z letters. The reduced list obeys the exact same pair relations, since deleted letters commute. It is obtained from standard output generators by a Clifford. For instance move an anticommuting pair to Z and X on one bit by single-qubit basis changes, CNOTs and a controlled Pauli to clear the second word's other factors. Recurse on the words commuting with this pair. Signs can be corrected by Paulis. Every product has its original expectation as the deleted letters fix zero. Hence the whole output marginal is preserved. The reduced width W' satisfies N<=W'<=4N.

Let φ be the final pure state at this width. Let Z be the number of input ones conjugated through its preparation. Each summand has Pauli coefficient one-norm at most a fixed K depending only on D, by bounded support before the last Clifford. For positive integer t, F=(I-Z/W')^t fixes φ, lies between zero and identity, and has Pauli coefficient one-norm <=(1+K)^t. If p₀=||Q₀φ||²>0 put θ=Q₀φ/sqrt(p₀), using identity on extra wires. Average its density on the logical factor to give a state σ of norm <=1/r. Since F dominates the projector onto φ, the compression estimate gives

    p₀ <= <θ,Fθ> <= Tr(σ F) + 2 exp(-γ₀ N)(1+K)^t.

Choose v>0 with 4 H₂(v/4)<ρ/4. The spectral subspace Z<vN has dimension at most exp(ρ n/2) by the Hamming ball bound at 4N bits. Above it F has norm <=exp(-vt/4). Taking t a sufficiently small fixed positive multiple of N proves the orbit estimate. A smaller final energy test inherits it.

### Summing adaptive outcomes

Choose δ,α>0 small enough that (δ+α) log 2 < c₀/2, with δ<1. Then choose z>0 small so that

    sum_{j<z n} binom(n,j) 16^j <= 2^(α N).

Reduce λ<=λ₀ to meet the compression estimate for this z. For Q(λ) use ε=exp(-γ(z)n). A commuting collection with no opposite pair has at most 2^(W-N) words above each output label. Indeed translate a fiber by one of its words and forget signs. The remaining labels are distinct and mutually commuting on W-N wires, hence span an isotropic binary space of dimension at most W-N. Thus M<=2^(W-N+αN) suffices. The starting vector has s>=2^(W-m), from the free stabilizer register alone. By (1),

    p (p-ε) <= exp(-c₀ N) 2^((δ+α)N).

The original W cancels. This proves the asserted joint probability estimate for e=min(e₀,λ)/2. The order of the two cuts is important. The orbit exponent is fixed before α, z and the final λ.

This argument addresses a resource restriction in low-energy preparation. It gives neither a general NLSS theorem nor a decision hardness statement.
