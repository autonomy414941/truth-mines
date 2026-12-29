# From stabilizer energy to entropy and exponentially small spectral weight

The finite binary Weyl operator algebra is shared in [`Core/InformationTheory/Quantum/Stabilizer`](../../Core/InformationTheory/Quantum/Stabilizer/README.md). The original Z^b X^a phase convention and the native joint-eigenvector specification are unchanged.

The package contains two verified theorems. The original pure-state statement `transfer` and its proof are below. The [mixed-state theorem `concentration`](Concentration.md) uses relative entropy of coherence and gives an exponent proportional to m/g with no bound on the number of shifts per block. It improves the N/L³ circuit exponent below to N/L², including arbitrary finite ancillary width. Its applications include a low-temperature bound on the signed stabilizer cost after unrestricted shallow processing.

## Result and external target

How much magic is necessary before an unrestricted shallow circuit can reach low energy? The no low-energy trivial magic (NLTM) problem asks for a **mean** lower bound starting from a stabilizer. See [Conjecture 1 of *Long-range nonstabilizerness and quantum codes, phases, and complexity*](https://arxiv.org/pdf/2503.04566#page=6) and [Wei, Han, Li and Liu, Theorem 15 and Corollary 18](https://arxiv.org/pdf/2609.40220#page=29) for a solution. [Coble, Coudron, Nelson and Nezhadi, Theorems 1 and 3](https://arxiv.org/pdf/2310.01347#page=3) prove linear Pauli-rotation lower bounds via local pseudo-stabilizer tests on particular Hamiltonians.

[Zhang, Kim, Bao and Vijay, Section 3.4, Eqs. (68)-(69)](https://arxiv.org/pdf/2605.15150#page=31) obtain exponentially small stabilizer overlap for the low spectral component of particular non-Abelian string-net models under geometrically local circuits. Their argument uses the excitation structure and counts states in a spectral window. The result here is a uniform transfer for arbitrary qubit Hamiltonians with controlled interaction neighborhoods. Even the **true stabilizer optimum**, which may involve frustration across many terms, cannot be beaten extensively by states with small measurement entropy in one stabilizer basis. For coherent supports we bound the **probability** of beating that optimum by an extensive amount. At bounded locality and degree with a linear number of terms this probability is exponentially small even for support exponential in the system size at a small positive rate. No code, detectability, product-state condition, or independent random variables are required. The entropy bound has no dependence on the number of Pauli coefficients in a term. That feature permits a growing terminal depth.

### Exact finite theorem in Statement.lean

Fix one stabilizer basis and use its coordinates. Write H as a sum of m effects on n qubits. Each effect is a positive Hermitian contraction expanded in a prescribed additive block of binary Pauli labels. Any block containing its Pauli support works. Let g bound the number of neighbors of any block, counting itself and every block with which it has an anticommuting pair of words. Let r bound the number of distinct bit shifts per block. The shift of a word is its X coordinate. Let X be the label measured on a unit vector v in this basis, with Shannon entropy h in nats and support size R.

For every s > 0 there exists a pure stabilizer u such that

    <u,H u> <= <v,H v> + 4 m s + 4 g h / s².                               (1)

Further take m,r positive, a >= 0, a+16s <= 1. If every stabilizer has energy at least (a+16s)m, then for every nonnegative integer t,

    g log(R r^t sum_{j=0}^t binom(m,j)) <= s³ m
        implies   4s Pr_v[H <= a m] <= (1-4s)^(2t).                          (2)

Probability means the squared norm in the entire low eigenspace of the actual Hermitian sum. The theorem uses the finite-dimensional spectral theorem. The only choice of representatives in the Pauli group is the phase convention Z^b X^a. A stabilizer is a unit joint eigenvector of a maximal commuting Pauli system. These finite inequalities together form Claim.transfer. The circuit application and the cited existence theorem are outside the formal claim.

### Proof

For a block A write D(A) for its space of shifts. Define f_A(x) to be the coset of x modulo D(A). A partition f induces the ensemble of normalized restrictions of v to its cells with their Born probabilities. Call the average of a term in this ensemble its dephased energy.

Suppose f refines k. For a random sample X of positive mass let p and q be the containing fine and coarse cell masses. The corresponding unit vectors have overlap sqrt(p/q). Their squared distance is 2(1-sqrt(p/q)) <= log(q/p). Thus a contraction changes in expectation by at most

    2 sqrt(log(q/p)) <= s + log(q/p)/s.

Averaging gives a cost at most 2s when H(f)-H(k) <= s². Adjoining a partition invariant under all shifts of a term leaves that term's dephased energy unchanged. This follows by expanding its matrix elements, since every nonzero entry stays within one cell of the additional partition.

Grow two cross-commuting blocks A,B, initially zero. Keep a list of remaining terms whose blocks commute across both. If for a remaining block C

    H(f_A) - H(f_(A+C)) > s²,

enlarge A by C, removing C and its neighbors from the list. The same move is allowed on B. Each move reduces H(f_A)+H(f_B) by more than s². At most 2gh/s² terms are removed.

For a remaining term C, dephasing by f_A costs at most 2s, using the invisible coarsening f_(A+C). Now further dephase by f_B. Its cost is at most 2s since

    H(f_A,f_B) - H(f_A,f_(B+C)) <= H(f_B) - H(f_(B+C)).

This is conditioning monotonicity. Choose one positive-mass cell of the joint partition with remaining energy no larger than the average. Its normalized restriction w has zero expectation on every Pauli with shift outside D(A) intersect D(B).

All possibly contributing words of all remaining blocks commute. For two such words P,Q pick P' in A and Q' in B with matching shifts. The sums P+P', Q+Q' have zero shift and hence commute. The three cross pairings involving a primed word vanish. This forces P and Q to commute even within overlapping term supports.

Extend these words to a maximal commuting system T. Delete from the remaining sum all coefficients outside T. This preserves its expectation on w. Make each representative Hermitian by multiplying it by i when its square is -I. Successively measure the resulting involutions, retaining at each step a nonzero eigenspace with no increase of the real expectation of the truncated operator. This works because that operator commutes with T. The final vector u is a stabilizer. Every word outside T anticommutes with some word of T and has zero expectation on u. We may therefore restore the deleted coefficients. Each restored effect costs at most one in the energy difference. This proves (1) with room to spare since the argument only removed 2gh/s² terms.

For (2), apply (mI-H)^t to v. Its support size is at most

    R r^t sum_{j=0}^t binom(m,j).

Indeed each monomial uses a set of at most t term indices, and its total shift lies in the sum of their shift groups regardless of repetitions and ordering. The entropy of the normalized filtered vector is at most the logarithm of this count. Inequality (1) thus forces its energy to be at least (a+8s)m. The same homogeneous inequality holds on a zero filtered vector.

Subtract (a+8s)m from the energy in the spectral expansion of that inequality. Eigenvalues in [0,am] contribute at most -4sm ((1-a)m)^(2t) times their original mass. Those in (am,(a+4s)m] contribute nonpositively. We have weakened the available negative coefficient -8sm to -4sm on the first interval. The remaining contribution is at most m ((1-a-4s)m)^(2t). Divide by m ((1-a)m)^(2t) and use 1-a-4s <= (1-4s)(1-a).

### Application to unrestricted terminal circuits

Let N be the number of output qubits, m of order N, and take bounded-degree local effects. Pull them back through arbitrary depth D two-qubit gates, allowing arbitrary finite width and discard. Write L=2^D. Each backward cone has O(L) wires and each wire meets O(L) cones by its forward cone. Take as blocks the full Pauli spaces on these cones, conjugated by the Clifford choosing the input basis. Thus g=O(L²), log r=O(L), independent of the width. No propagation through the global Clifford is charged to the cone sizes.

Let e_D be the infimum extensive energy from any stabilizer and such a terminal circuit. For any fixed density gap δ>0, (1) shows that input entropy at most c N/L² precludes energy below e_D-δN. By (2), for input support at most exp(c N/L²) in one stabilizer basis,

    Pr[H <= e_D - δN] <= B exp(-c' N/L³).

Here c,c',B are positive constants independent of D,N. For a nonnegative cut set a=(e_D-δN)/m and fix s>0 small enough that 16sm<=δN. Use t=floor(c₀ N/L³). For 1<=t<=m the log binomial sum is at most t log(e m/t), by weighting the binomial expansion with (t/m)^j. Thus the growth cost divided by N/L² is at most C c₀ + c₀ log(e C L³/c₀)/L, uniformly small with c₀. The floor costs a constant factor. A negative cut has probability zero. Mixtures follow by linearity for support bounds and concavity for entropy in a fixed basis.

The qubit family of Wei et al. cited above has e_D >= εN up to L <= c₁ N^(1/5). See Appendix C, Eqs. (187)-(191) for the unpadded sizes N=2n. Proposition 23 permits a finite system of any size at least 2n, arbitrary disjoint one- and two-qubit gates per layer, and discard. The transfer yields a linear coherent log-support budget and exponential suppression at fixed depth. Near this logarithmic depth limit the respective orders are N^(3/5) and N^(2/5). A Clifford maps one stabilizer basis to another. A Pauli rotation at most doubles the support. For a fixed sequence expanded inside a transported Pauli space of dimension k, the factor is at most 2^k. Pauli measurements do not increase this support even on a postselected branch. A diagonal measurement just deletes some labels. Otherwise it pairs labels differing by the measured shift, and the projections of each pair are proportional in a common new stabilizer basis defined by the measured Pauli and the old commuting diagonal subgroup. These observations allow adaptive stabilizer processing and postselection **before** the unrestricted terminal depth.

Applying the probability estimate separately to each basis vector and using the triangle inequality would cost a factor R, which can overwhelm exp(-c' N/L³). Applying the filter to the coherent superposition before rounding is what allows log R of order N/L². For R=1 the estimate also gives a witness for robustness of magic. If Q denotes the pulled-back low spectral projection and Tr(Q sigma)<=p for every pure stabilizer sigma, then any signed stabilizer expansion rho=sum_j c_j sigma_j obeys sum_j |c_j|>=Tr(Q rho)/p by linearity. This uses the same dual principle as Zhang et al., Eq. (71), with the full spectral projection.

An entropy bound alone gives no algorithm for accessing the distribution or its probabilities. The theorem leaves general sampleable states, arbitrary unrestricted layers on both sides of a global Clifford, and quantum PCP open.
