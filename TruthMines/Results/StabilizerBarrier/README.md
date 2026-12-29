# A distributed energy barrier for stabilizer resources

The finite binary Weyl operator algebra is shared in [`Core/InformationTheory/Quantum/Stabilizer`](../../Core/InformationTheory/Quantum/Stabilizer/README.md). The original Z^b X^a phase convention and the native joint-eigenvector specification are unchanged.

## Consequence

Give any number of parties **any common stabilizer state** on an arbitrary finite number of qubits. Each can perform arbitrary quantum computation locally, with arbitrary private auxiliaries and discard. Allow shared randomness and no communication. Then allow a final circuit of depth D of arbitrary disjoint one- and two-qubit gates per layer across all parties, with unrestricted connectivity and arbitrary further discard. Only N output qubits are retained.

On a family of frustration-free, bounded-degree commuting local projector Hamiltonians on qubits, there is a fixed positive energy density below which **some party must supply a linear number of active output wires**, at every fixed D. A wire is active if it is in the backward cone of a retained output through the last D layers. At D=0 the count is just the number of retained qubits supplied by that party. One party can attain energy zero by preparing the whole output. The linear order is therefore tight. There is no bound on the number of qubits sent **to** any party by the stabilizer source. In a randomized protocol the conclusion is that the cap cannot hold on every branch.

More precisely, put L=2^D and let p>=1 bound every party's number of active output wires. Preparation to this fixed mean density is impossible for large N when

    p L² min{(1+D)², (1+log log(N+2))²} <= c N                              (1)

for one fixed c>0. This includes the usual model of a stabilizer followed just by D layers and discard, by using one input wire per party. In that case

    D >= (1/2) log₂ N - log₂ log log N - O(1).                              (2)

Inner logarithms are natural. The threshold in (1) can be fixed **before D**. At half that threshold the probability of being in the low band is bounded away from one, since the average Hamiltonian has norm at most one.

The finite energy theorem in **Statement.lean** and **Solution.lean** is proved in Lean for actual qubit unitaries with specified backward cones, arbitrary stabilizer inputs, arbitrary retained subsets and a protected sector. The specialization to the published code family, dilation of local channels, cone choices and asymptotic estimates in Sections 4-5 are on paper.

### External comparison

* [Wei, Han, Li and Liu, arXiv:2609.40220v1, Appendix C, Theorem 15 and Corollary 18](https://arxiv.org/pdf/2609.40220v1#page=29) solve binary no low-energy trivial magic for a qubit embedding of ternary Tanner codes. Their Proposition 23 and Eqs. (187)-(191) give a coefficient 1/5 on log₂ N for two-qubit depth after a stabilizer. A lower bound on this depth imposes no cap on the number of outputs a party can produce using unlimited internal depth. Their main intrinsic result covers more choices of seed alphabet. The present result concerns qubit stabilizers.
* [Parham, arXiv:2504.19966v2, Theorems 1.12-1.13](https://arxiv.org/pdf/2504.19966v2#page=8) obtains a half-logarithmic dependence on code distance for approximation to a ground space of dimension other than a power of two. The accuracy scale in the proof involves the spectral gap divided by the number of terms. Here the energy allowance is extensive. No closeness to the ground space or choice of a pure output is required.
* For a pure state, D=0 and no discard, local basis changes are related to the nonlocal magic considered by [Sierant, arXiv:2608.28563](https://arxiv.org/abs/2608.28563). That work optimizes stabilizer fidelity across a bipartition. Here the conclusion applies to every partition into sufficiently small parts, arbitrary local channels and even a mixed output specified only by low energy.

The theorem is a preparation lower bound. It gives no unrestricted NLSS, decision hardness or intrinsic qudit conclusion.

## 1. Exact finite claim

There are n input qubits. The unitary U acts on all n and O is the subset retained. The Hamiltonian is the sum of m commuting effects. In joint spectral coordinates V its terms are diag(h_i) with entries in [0,1]. Before the change of coordinates, term i is supported on S_i inside O. Each retained wire belongs to at most Δ of these sets. Locality is expressed by the complex span of the ordinary binary shift-and-phase operators supported there. The input predicate Stabilizer is the simultaneous eigenvector condition for a maximal commuting Pauli system in TruthMines.Results.StabilizerEnergy.Statement.

The predicate Causal gives an input set R_j for each retained j. For every retained set S, conjugating any operator on S by U* on the left and U on the right gives an operator supported in the union of its R_j. Define

    C_i = union of R_j for j in S_i,
    D_i = {j in O such that R_j intersects C_i},
    q   = number of distinct C_i.

Suppose |D_i|<=r. No bound on |C_i| or n is needed. In spectral coordinates the space is (ℂ³ tensor G) direct sum E. The exterior E has energy at least b m. Assume that every operator supported on at most r retained qubits together with **all discarded qubits** has compression of the form I₃ tensor A on the first summand. The support condition here is commutation with all single-qubit Paulis on the other retained wires. This is equivalent to identity action on those wires, by expanding in the Pauli basis. There is no invariance requirement on the operator.

Write g=r Δ, R=sqrt(g m) and K=64 R. For m,r,Δ positive integers and δ>0, suppose

    K <= δ m,        q exp(-exp((δ m - g)/K - 8)) <= 1/32.                   (3)

Then the mean total energy after U on **every** pure stabilizer input is strictly greater than (b-δ)m. Energy after discard is exactly the same because the terms act only on O. The statement uses the actual q and the actual number m of terms. It is insensitive to the internal Hilbert space dimensions of the parties.

## 2. Completion and the first failure

We work in the spectral coordinates of Section 1. Conjugate each Hermitian input Pauli by VU. The resulting words are Hermitian involutions. Each pair commutes or anticommutes. For any two nonzero vectors there is a word with nonzero matrix element between them. In the computational basis this last fact follows by choosing a shift joining two nonzero coordinates, then using orthogonality of the binary phase characters. Finally every pure stabilizer seed is a signed eigenvector of each word or has zero expectation on it. Outside its maximal commuting system there is an anticommuting word fixing the seed up to sign.

Let B_i consist of the words from the input cone C_i. Term i lies in the span of B_i by Causal. A word from B_i commutes with all single-site observables on retained outputs outside D_i after undoing V, by disjoint input supports. Hence it has the protected compression. It commutes with every term whose input cone misses C_i. For each selected word below assign one containing cone and take its affected list to be **all terms with cones meeting that cone**. Each such term uses a retained wire in D_i. Thus each list has size at most g and there are at most q distinct lists.

Start with all words in the union of the B_i for which the seed is a signed eigenvector. Extend to a maximal pairwise commuting subset T of this union. The seed expectation on excluded words vanishes by inclusion of every original eigenword. Expand the Hamiltonian in the local words and delete excluded ones. For a Hermitian expansion one may first take the real parts of the coefficients. Equivalently use the real part of the expectation throughout, as in the formal proof. The truncated operator commutes with T. Successively choose signed outcomes of no greater mean, giving a unit vector v. Each deleted word anticommutes with some word of T by maximality, so its compression on the joint sign space P vanishes. Thus P H P=E P for E no larger than the seed mean. Here P denotes also the orthogonal projection onto that space.

The dimension of P is a power of two. Every nonredundant sign halves the dimension. Indeed if both outcomes occur in the previous subspace, choose a word joining two nonzero vectors in opposite outcomes by a nonzero matrix element. It commutes with the old tests, anticommutes with the new one and exchanges the two subspaces bijectively.

Order the selected signs. Write L_j for the projection onto first failure at sign j, i.e. passing all earlier tests and failing at j. These projections are pairwise orthogonal and sum to I-P. Any vector passing sign j is killed by L_j. Let A_j be the sum of terms in the affected list for that word. The central estimate, for every integer s>=0 and every vector x, is

    sum_j ||L_j A_j^s x||² <= (g m)^s ||x||².                               (4)

At s=0 use orthogonality. For the induction step expand the last A_j into at most g effects. Vector Cauchy-Schwarz gives at most g times the sum of the squares over the terms of that list. Include all m indices by positivity and apply the preceding bound to each h_i x. This proves (4), independently of the number of selected signs.

Since H-A_j commutes with test j, for x in P we have L_j (H-E)x=L_j A_j x. Also P(H-E)x=0. Hence (4) gives

    ||(H-E)x|| <= R ||x||.                                                   (5)

## 3. Moving the logical factor through the energy boundary

Suppose E<=(b-δ)m. Write V_ac for the matrix unit from component c to component a on the protected summand, zero on the exterior. All effects are diagonal in these coordinates and have identical compression, by linearity from their local expansions. They therefore commute with all V_ac. Take z=(b-δ)m+8K and put

    f(t)=exp(-exp((t-z)/K)).

It has modulus at most one on the closed complex strip |Im t|<=K. By the Cauchy estimate, ||f^(s)(H)/s!||<=K^(-s). Expand f(H-A_j) about H using the commutation of H with A_j. The coefficient operator f^(s)(H)/s! on the **right** is the same for every j. Apply (4) to its product with x. The triangle inequality for the direct sum over j and the geometric series of ratio R/K=1/64 give

    (sum_j ||L_j(f(H-A_j)-f(H)) x||²)^(1/2) <= ||x||/63.                   (6)

On the real axis |1-f(t)|<=1/64+|t-E|/K, by considering t<=E+K and its complement. Thus (5) gives ||(I-f(H))x||<=||x||/32 on P.

Let x be a unit vector in P. For each j the vector

    y_j=1[H-A_j < b m-g] f(H-A_j) x

belongs to the protected summand, since H<=(H-A_j)+g I. It passes test j, by commutation. The signed involution of that test has identical compression on all three copies. Thus V_ac y_j also passes. In detail, the compression fixes each component of y_j under the common identification, so the signed expectation on V_ac y_j equals its squared norm. The involution is an isometry, forcing equality of the vectors. Consequently L_j V_ac y_j=0.

The remaining part of f(H-A_j)x has norm at most f(b m-g). **It depends only on the affected list**, of which there are at most q. For each fixed list sum the squared norms after applying V_ac and L_j over its j. Orthogonality bounds this sum by f(b m-g)². Taking square roots over all lists gives at most sqrt(q) f(b m-g), which we relax to q f(b m-g)<=1/32 by (3). This step is essential for unbounded input dimensions. Counting all the signed tests could exceed any bound fixed as a function of N.

Combine this with (6) on V_ac x and the error of f(H) on x. The triangle inequality gives

    ||(I-P) V_ac P|| <= 1/32 + 1/63 + 1/32 < 1/8.                           (7)

The adjoint gives ||P V_ac (I-P)||<=1/8. Write x_c for component c and B for the compression of I-P to component zero. Use the three identical blocks B on the protected summand. For x in P we have

    sum_c <x_c,B x_c> = sum_c ||(I-P) V_0c x||² <= 3 ||x||²/64.

At least half the squared norm lies inside by (5), the exterior energy separation and (3). Hence projecting P onto the spectral subspace of the three blocks below 1/2 is injective. Conversely any x in the protected summand perpendicular to P has sum at least (1-3/64)||x||² by duality in (7). Thus projection back to P is injective on that same spectral subspace. The ranks are equal. The spectral count **inside the protected summand** is divisible by three, contradicting the power of two. This proves the finite claim.

## 4. Specialization and comparison with the published depth bound

In [Wei et al., Appendix C, Eqs. (133)-(135)](https://arxiv.org/pdf/2609.40220v1#page=28) use the unpadded N=2n₃ qubits encoding n₃ trits. An embedded check vanishes on any illegal pair it touches. The illegal-pair penalty is |11><11| on each pair. On each fixed illegal set the surviving checks commute and the penalties are scalars. Proposition 14 gives m=Θ(N) commuting projectors of locality l, twice the maximum of one and the check weight. Write Δ₀ for the maximum trit check incidence and Δ=Δ₀+1 for full physical incidence. We use fixed positive upper bounds.

[Corollary 18 and Theorem 19](https://arxiv.org/pdf/2609.40220v1#page=31) give a linear barrier at least β₀ n₃ and at least one logical trit. As in Eqs. (187)-(191) reduce β₀ to at most Δ₀ and take

    η₀=min{1/4, β₀/(8(3+l/2)Δ₀)},   e=floor(η₀ n₃),   b=η₀ n₃/m.

For a sufficiently small fixed α>0, u=floor(αN) satisfies (3e+floor(u/2))Δ₀<β₀ n₃. Equation (152) protects the **entire** spectral projection Q_e up to e, including illegal sectors, for every operator on at most u physical qubits. A set of u qubits meets at most u pairs. All exterior energies are at least b m by integrality. With δ=b/2 the excluded mean is η₀ n₃/2=ηN in their notation. In particular δ has a positive lower bound independent of N.

Use one logical trit for the three components. With discarded wires A take Q_e tensor I_A and the common other factor consisting of all remaining logical trits, G_e of Theorem 19, and A. For fixed discarded basis labels z,z', the partial matrix element of any operator as in actsWithin is supported on at most the specified retained wires. Apply Eq. (152) to each such matrix element with the **same** isometry and reassemble in matrix units on A. This is Protection for r<=u. Every Hamiltonian term commutes with H, hence preserves Q_e. Its support is small enough for protection for large sizes. The restrictions are commuting operators on the common other factor and can be jointly diagonalized there. Diagonalize on the exterior as well to obtain V. This verifies the assumptions on the spectral coordinates.

For a two-qubit circuit of depth D each individual backward or forward cone has at most L=2^D wires. The support assertion Causal follows layer by layer. A gate disjoint from the support of an observable cancels in the conjugation. A touched gate only adds its own wires. Consequently r=l L² suffices, independent of discarded width. Use q<=m. For

    L <= c' sqrt(N)/(1+log log(N+2))

the support fits u. Also g=o(N) and (δm-g)/K is at least a positive family constant times (1+log log(N+2))/c'. A small enough fixed c' ensures (3) for all large N. This proves (2). In contrast [Proposition 23 and Eqs. (182)-(191)](https://arxiv.org/pdf/2609.40220v1#page=36) budget protected support O(sqrt(N) L^(5/2)), using a polynomial degree proportional to the square root of an active input count bounded by NL. Even a degree of order sqrt(m) on one joint penalty per term would give a support budget of order sqrt(N) L². The filter instead uses protection on single-cone words.

## 5. Distributed specialization

Fix the randomness. Use local unitary dilations with extra private zero inputs for each party, preserving the stabilizer assumption. Retain all environments as discarded outputs. Discard inactive interface wires without changing the retained state. Any omitted operations outside the backward cone of the outputs can be replaced by identity. There are at most L N active wires, including any fresh zero ancillas supplied by singleton parties. The total input and output dimensions of each dilation can be matched by including extra zero inputs and discarded outputs.

Let each party supply at most p active wires. Define R_j as the union of the **entire** party input sets for all parties met by the backward cone of j through the last D layers. These sets satisfy Causal by disjointness of the party unitaries. Each term sees at most l L parties. The set D_i of retained outputs reached from its cone thus has size at most l p L². With r=l p L², q<=m the previous calculation gives the second alternative in (1).

For the first alternative, merge parties greedily until the current group has at least p active wires, then start the next. There are at most a=ceil(L N/p) groups, each supplying at most 2p active wires. Ignore any party with no active wires by keeping its inputs idle and discarded. Use the same cone definition with entire groups. Now

    r=2l p L²,        q <= (a+1)^(l L).

The latter bound encodes a list of at most l L groups by sorting and padding with blanks. The effective number of distinct cones is independent of the widths of those groups.

Put X=N/(p L²). Then a<=L³ X+1, g/m<=C₁/X, and K/m<=C₂/sqrt(X), with positive constants depending only on the family. For X>=1,

    log log(32q) <= C₃ (1+D+log(1+log X)).

This follows directly from the bound on q and log L=D log 2. Choose A sufficiently large and assume X>=A(1+D)². The support fits u. Then (δm-g)/K>=c₁ sqrt(X) for some fixed c₁>0. This is at least 8+log log(32q) by increasing A once, since 1+D<=sqrt(X/A) and log(1+log X)=o(sqrt(X)). Both requirements of (3) follow. This proves (1), including mixtures by linearity.

To obtain every sufficiently large N use the bounded consecutive size ratio in Eq. (148). Use the largest unpadded size at most N and ignore spare outputs. The active-wire cap cannot increase and the size loss is a constant factor. The energy bound per term is unchanged, and the bound per output can be decreased by that factor. All claims permit unlimited finite ancillary space. The distributed example does not allow arbitrary uncharged communication or conditioning on a joint success flag.

## Proof files

* Statement gives the physical hypotheses. The shared BinaryWeylComparison, and Qubits, Locality and Neighborhood, construct the spectral Pauli action, the seed condition and the affected lists. System contains the internal bookkeeping.
* Frame, Coordinate, Measurement, Completion, Witness, Centered and Functional implement local completion and scalar compression. Transport, Rank and Failure give the dimension obstruction.
* First, Residual, RowBound and Fluctuation prove (4)-(5) and the exterior estimate. DoubleExponential, AnalyticRows and GateEstimate handle (6).
* Copies, Protection, CopyTransfer, ShiftedFailure and Boundary prove the transfer through the energy boundary using the distinct affected lists. Cut, SpectralCut and TransferRank compare ranks via (7). Solution applies the argument to the given physical unitary.
