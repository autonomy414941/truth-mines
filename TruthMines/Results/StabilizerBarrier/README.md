# Protected sectors force a macroscopic party in distributed preparation from stabilizers

## Distributed preparation and circuit depth

Consider a source distributing any number of qubits of an arbitrary common stabilizer state to any number of parties. Each party may perform **any local quantum channel**, without communication. They can share randomness and use arbitrary private auxiliaries. After this stage allow any fixed depth D of unrestricted one- and two-qubit gates across the parties, with finite but unbounded discard. On an explicit family of bounded-degree frustration-free commuting qubit Hamiltonians, preparing a state of sufficiently low mean energy requires **one party to supply at least c_D N active output wires**, where N is the retained output size and c_D>0 is independent of N and of all input dimensions. The energy-density threshold can be fixed before choosing D. Even D=0 allows arbitrarily many internally unbounded computations on an arbitrary global entangled stabilizer resource. The order N at fixed D is tight by using one party. A low band at half the stated mean threshold has probability bounded away from one because every term has norm at most one.

For pure states without discard and D=0, this obstructs local-unitary equivalence to stabilizers across every partition with small enough parts, and even gives a fixed fidelity deficit against the whole low band. Compare [Sierant, arXiv:2608.28563](https://arxiv.org/abs/2608.28563) on optimizing stabilizer fidelity under local unitaries across a bipartition. Here there can be many parties, arbitrary local channels, and a mixed target specified only by energy.

The mathematical applications here use a finite theorem proved in Lean. The distributed conclusion uses criterion (2) below with no control of the block dimensions. Grouping the terms by the parties on their backward cones lets it apply even if the input dimensions grow faster than every function of N fixed in advance. A depth bound on local two-qubit computation alone would not imply this conclusion.

[Wei, Han, Li and Liu, arXiv:2609.40220v1, Theorem 15, Corollary 18 and Proposition 23](https://arxiv.org/pdf/2609.40220v1#page=34) obtain a logarithmic lower bound on the two-qubit depth following any stabilizer seed for a fixed positive energy-density target on a qubit family derived from ternary Tanner codes. They allow unrestricted ancillary qubits and discard. Equations (187)-(191) give the coefficient 1/5 on log₂ N. The underlying no low-energy trivial magic question is [Conjecture 1 of arXiv:2503.04566](https://arxiv.org/pdf/2503.04566#page=6).

This package gives a different quantitative obstruction in the same setting. The finite theorem in Statement.lean replaces a degree proportional to the square root of the number of completing stabilizers by **exponential concentration on a whole stabilizer subspace**. There are two bounds on leakage and a separate analytic argument at the energy boundary. The first uses small sets of witnesses for each term. The second uses a moment estimate independent of the number of tests and their block dimensions. The dimension comparison uses just one joint failure projection per local term. For the qubit family of the cited theorem the consequence is

    D >= (1/2) log₂ N - log₂ log log N - O(1).

Solution.lean proves the finite obstruction in Lean. The cited code-family theorem and the translation to circuit parameters below are mathematical applications outside the claim. This is a stabilizer-seed result. No general quantum PCP, NLSS or non-Clifford initial layer conclusion follows.

## Finite statement

Use an orthonormal common eigenbasis of m commuting effects on a Hilbert space of dimension 2^n. Let H be their sum. Work with a binary projective Pauli frame of Hermitian involutions spanning the full operator space. Translation into the spectral basis also conjugates every word and the seed. A stabilizer seed has norm one, and for every word it is a signed eigenvector or has zero expectation. Ordinary stabilizers have this property because each word outside their maximal commuting Pauli space anticommutes with a stabilizer.

The i-th effect lies in the linear span of frame words from a binary subspace B_i of dimension at most k. Each individual word of any B_i fails to commute with at most g effects in the Hamiltonian. Assume an orthogonal direct sum of three copies of a space contains every eigenvector of energy strictly below b m. In these coordinates every word of each B_i has equal diagonal compressions on the copies and zero off-diagonal blocks between them. The three copies can be larger than the band.

For m,k,g positive integers and 0<δ<=1, if any of the following criteria hold

    (1+2m) exp(-δ² m / (128 g sqrt(2k))) < 1,                              (1)

there is a positive integer t with

    6t sqrt(gm) <= δm       and       1+2m < 4^t,                            (2)

or, writing R=sqrt(g m),

    64 R <= δ m,     m k exp(-exp((δ m-g)/(64 R) - 8)) <= 1/32,             (3)

then every stabilizer seed has mean energy strictly above (b-δ)m. Criterion (2) is independent of k. In particular there is no bound on the number of tests changing an effect.

## Local completion

Fix a seed. Include every local label on which it is a signed eigenvector, and extend to a maximal pairwise commuting subset T of the union of the B_i. Each word excluded from T has zero seed expectation by the seed property and inclusion of every original eigenword. Maximality ensures it also anticommutes with a selected word. Take the Hermitian part of each expansion, so all coefficients are real even in a redundant frame. Delete words outside T. This preserves the seed mean. All remaining terms commute with the selected words. Measuring each selected word and choosing an outcome of no higher mean for this truncated sum gives a unit vector v with definite signs on T. On v every deleted word has zero expectation by anticommutation. Thus the original mean on v is no larger than that on the seed.

Let P be the common subspace with those signs. Its dimension is a power of two. One elementary proof imposes signs successively. If both outcomes occur in the old subspace there exists a frame word with a nonzero matrix element between the two outcomes, by spanning all operators. It must commute with all old tests and anticommute with the new one. It interchanges the two outcome subspaces bijectively. Each nonredundant sign therefore halves the dimension.

For each i choose at most k words from T in B_i spanning the selected local labels there. Their signs force all local signs by projective multiplication. Separately select at most k words from T detecting every failure to commute with T inside B_i. This is possible by intersecting B_i successively with the centralizers of individual words of T until no further decrease is possible. The centralizers are binary subspaces. Each strict decrease drops dimension by at least one. The second set of witnesses can lie outside B_i. In fact the two counts together can be bounded by k, since the final centralizer consists of exactly the selected labels in B_i by maximality. We keep the simpler 2k estimate.

On the joint correct outcome of these at most 2k witnesses the i-th effect compresses to a scalar e_i, its expectation on v. Indeed a contributing Pauli either anticommutes with a witness or is in T and has prescribed sign. Write E=sum_i e_i. On all of P the mean is E.

## First leakage estimate by tilting

For any unit vector w in P tilt by exp(tH), t>=0, and normalize to z(t). Each signed witness S fixes w. Only at most g effects in H need be retained when conjugating S by exp(tH), since the effects commute. If A is their sum then 0<=A<=g I. The vector exp(t(H-A))w is still fixed by S. Comparing it to exp(tH)w shows

    ||(I-S) z(t)|| <= 2(1-exp(-tg)) <= 2tg.

The union bound for commuting binary tests shows that z(t) is within tg sqrt(2k) of its projection onto the joint correct subspace for term i. To see the cost for the i-th effect, write z=z(t), y for its projection and r=z-y. Then <y,h_i y>=e_i ||y||²<=e_i and

    |<z,h_i z>-<y,h_i y>|=|<r,h_i z>+<y,h_i r>|<=2||r||.

Consequently

    <z(t),H z(t)> <= E + 2m g sqrt(2k) t.

This controls the derivative of the log moment log <w,exp(sH)w> at t=s/2. If E<=(b-δ)m, integrate up to s=δ/(64 g sqrt(2k)) and apply the spectral Markov bound. The squared norm outside the three copies is at most

    η = exp(-δ² m / (128 g sqrt(2k))).

Indeed the derivative throughout the interval is at most (b-δ/2)m. There is slack in the constants. The estimate holds for every unit vector w in the whole subspace P.

## Second leakage estimate by the first failure

Take any finite-dimensional Hilbert space and a sum H of m positive contractions h_i that commute pairwise. Let P be the common passing projection of a list of commuting orthogonal projections. Write their failure projections as F_j, so P is the product of I-F_j. Suppose each F_j can fail to commute with at most g of the h_i. Assume P H P = E P. No hypothesis bounds how many tests are affected by a term. In particular the list of tests can be exponentially long. Write A=H-E I and R=sqrt(g m), where m,g are positive.

For each positive integer t we have

    ||A^t P|| <= (3 t R)^t.                                                 (J1)

Order all tests and let L_j be the projector onto failure at j and success on every earlier test. These projections are orthogonal, sum to I-P and kill every vector passing the j-th test. If J_j collects the at most g terms affected by j, put D_j=sum_{i in J_j} h_i. The central estimate for every vector x and r>=0 is

    sum_j ||L_j D_j^r x||² <= (g m)^r ||x||².                               (J2)

For r=0 use the sum of the orthogonal projections. For the step r to r+1 expand only the last factor of D_j. By vector Cauchy-Schwarz the left side is at most

    g sum_i sum_j ||L_j D_j^r h_i x||².

Indeed after taking the sum of squares one may include the omitted pairs of indices by positivity. Apply the inductive estimate to h_i x and sum. No second-neighborhood or number-of-tests factor appears.

For w in P the commuting sum A-D_j respects the j-th test, so L_j (A-D_j)^q w=0 for q>=0. At q=1, (J2) gives ||A P||<=R since P A P=0. By adjoints ||P A||<=R. For every q>=1, D_j commutes with A, so binomial expansion and the triangle inequality in the orthogonal sum give

    ||(I-P) A^q w|| <= sum_{r=1}^q binom(q,r) R^r ||A^(q-r) w||.           (J3)

The P component costs at most R ||A^(q-1) w||. Induct up to t with constant C=3tR. Dividing the resulting bound by C^q ||w|| for w nonzero gives at most 1/(3t)+sum_{r=1}^q 3^(-r) <= 1/3 + 1/2 < 1, using binom(q,r)<=t^r. This proves (J1). Equivalently one may use 3^t t! R^t. Only the commuting binomial expansion needs pairwise commutation among the h_i.

Consequently whenever 6 t R <= δ m, the squared norm outside the spectral interval |H-E|<δ m is at most 4^(-t) for **every** unit vector in P. This follows by applying the spectral theorem to (J1). It is valid for t=0 by normalization.

In the application the individual signed tests impose the signs of T. For an outcome of mean E<=(b-δ)m take η=4^(-t). The exterior is in the stated tail.

## Counting dimensions at the cut

For each block i take the joint passing projection Y_i for all selected tests in that block. Let G=sum_i (I-Y_i). The projective multiplication rule keeps every product in the linear span of words from its block. Thus on the three copies the compression of G is three identical blocks. Let Q project onto these copies.

We have G<=m I and G vanishes on P. It is at least I on the orthogonal complement of P. Indeed every selected label a belongs to at least one block i, so its first-failure projection L_a satisfies L_a Y_i=0 for that i. Consequently

    ||(I-P)x||² = sum_a ||L_a x||²
        <= sum_i sum_a ||L_a (x-Y_i x)||² <= sum_i ||x-Y_i x||².

The last sum is the expectation of G on x. This argument does not require an independent generating list.

For w in P, ||Q w||² >= (1-η)||w||², and the G expectation on Q w equals that on (I-Q)w, at most m η ||w||². By the applicable criterion this is strictly below half the squared norm on every nonzero vector of QP. Thus projection from QP onto the spectral subspace below 1/2 of the compression is injective. We count only on the range of Q. Composing with the injective restriction of Q to P gives dimension at least dim P. Conversely the orthogonal projection from this spectral subspace onto P is injective because G>=I on the orthogonal complement. Equivalently the high coordinates of the three blocks together with the exterior coordinates separate points on the orthogonal complement of P. This is the injection used in Cut.lean. The dimensions are equal. Three identical blocks force divisibility by three, contradicting the power-of-two dimension.

## Reaching the boundary with an analytic filter

Criterion (3) uses the action of the matrix units on the protected factor. Write V_ac for the operator which extracts the c-th component and returns it in the a-th component, killing the exterior. Each term, and therefore every H-D_j, commutes with every V_ac. Indeed the terms are diagonal in these coordinates, and identical compression follows by linearity from protection of the block words.

Keep only a generating set of at most k selected tests from each block, so the total count l is at most m k and the common sign space is still P. Use the associated first-failure projections L_j in the following argument. Put R=sqrt(g m), K=64 R, z=(b-δ)m+8K and

    f(x) = exp(-exp((x-z)/K)).

The modulus of f on the complex strip |Im x|<=K is at most one. With A_j=H-D_j, the following estimate is uniform in the number of rows.

    (sum_j ||L_j(f(A_j)-f(H)) x||²)^(1/2) <= ||x||/63.                    (3a)

Expand f(H-D_j) at H, using commutativity. At every order r>=1 the coefficient operator f^(r)(H)/r! is the same on the right across all j. By the Cauchy estimate its norm is at most K^(-r). Apply (J2) to its product with x and then sum the geometric series of ratio 1/64. This proves (3a). The scalar estimate |1-f(t)|<=1/64+|t-E|/K, valid when E<=(b-δ)m, and ||(H-E)P||<=R give ||(I-f(H))P||<=1/32.

For a unit vector x in P and w=V_ac x, the j-th signed test fixes the deep component

    1[A_j < b m-g] f(A_j) w.

Indeed 1[A_j < b m-g] lies inside the protected sector since H<=A_j+gI. The corresponding component of x with this cutoff and filter is still fixed by test j, because the test commutes with A_j. A signed word fixing an interior vector fixes each of its transfers V_ac. Its compression is identical on the three copies, and equality of its expectation to the squared norm of the transferred vector suffices by unitarity. Therefore L_j kills the displayed component. The remaining component has norm at most f(b m-g). The sum over at most m k rows thus costs at most 1/32 by (3). Together with (3a) and the estimate on x this proves

    ||(I-P) V_ac P|| <= 1/8.                                                (3b)

By duality ||P V_ac (I-P)||<=1/8 also. Use the eigenvalues of the compression of I-P to copy zero, repeated three times. For x in P the sum of the three corresponding quadratic forms is at most 3||x||²/64 by (3b). The squared norm inside is at least ||x||²/2 by the first moment and the first inequality of (3). For x orthogonal to P and wholly inside, the sum is at least (1-3/64)||x||² by duality. The same two injections at the cut 1/2 as before force divisibility by three. Thus the boundary argument needs only a fixed tolerance in (3b). A fixed tolerance on ordinary leakage would be insufficient for the earlier proof with the sum of failures.

## Proof files

* Frame.lean, Labels.lean, Generators.lean and Coordinate.lean set up the Pauli action, the two binary dimension arguments and real diagonal expectations.
* Measurement.lean and Completion.lean construct a common outcome of no greater energy. Witness.lean proves the scalar expectations for the small sets of local tests.
* Failure.lean gives the commuting union estimate. Transport.lean and Rank.lean show that the nonzero joint sign space has dimension indivisible by three.
* Functional.lean, Tilt.lean, Moment.lean and Leakage.lean prove the exponential estimate, including the differentiations.
* First.lean, RowBound.lean, Centered.lean and Binomial.lean prove the first-failure decomposition and the row estimates. MomentScale.lean, HighMoment.lean and MomentLeak.lean prove the upper tail at arbitrary moment order.
* LocalAlgebra.lean, Penalty.lean, Copies.lean and ProtectedPenalty.lean control the sum of joint failures. Cut.lean and SpectralCut.lean compare both dimensions using the spectral theorem.
* DoubleExponential.lean and AnalyticRows.lean give the Taylor coefficients and (3a). GateEstimate.lean, CopyTransfer.lean and ShiftedFailure.lean handle the two sides of the energy boundary. TransferRank.lean proves divisibility from (3b). Boundary.lean gives criterion (3). Solution.lean combines the estimates.

## Circuit specialization

Use the unpadded subsequence in [Wei et al., Appendix C](https://arxiv.org/pdf/2609.40220v1#page=28). In Eq. (134), N=2n₃ physical qubits encode n₃ trits. The Hamiltonian is the sum of m=Θ(N) projectors. A check vanishes on any illegal pair it touches and the extra penalty is |11><11| on each pair. On each fixed illegal set the surviving checks commute and the penalties are scalars, as in Proposition 14. Write Δ₀ for the maximum check incidence on a trit and Δ=Δ₀+1 for full qubit incidence including penalties. The locality l is twice the maximum of one and the check weight. We may take Δ₀, Δ and l to be fixed positive bounds.

Corollary 18 gives a linear barrier B>=β n₃ and at least one logical trit. Choose 0<λ<1 and α>0 small enough that (3λm+αN/2)Δ₀<β n₃ uniformly. With e=floor(λm) and u=floor(αN), Eq. (151) holds. Theorem 19, Eq. (152), protects q>=1 logical trits on the **entire** spectral subspace Q_e of energy at most e, including illegal sectors. Its support limit u counts physical qubits. A set of u qubits meets at most u pairs. The spectrum is integral, so every eigenvector outside Q_e has energy at least λm. In the ordinary circuit specialization set b=λ.

Use one logical trit as the three copies. Each Hamiltonian term preserves the band and acts identically across the logical factor by protection for large N. Use the common eigenbasis of the commuting operators on the other factor, and a common eigenbasis outside the band. In the presence of discarded wires A set Q=Q_e tensor I_A. The common multiplicity space is the other q-1 logical trits tensored with G_e of Theorem 19 and with A.

Let U have depth D on arbitrary finite width, L=2^D. In the output spectral basis the frame consists of the qubit Paulis conjugated by U and the same coordinate change. With the output Hamiltonian extended by identity on discarded wires, take B_i to be the labels of all Paulis on the backward cone of term i through U. The pulled-back term is in their span by the Pauli basis identity. The cone contains at most l L wires, so k<=2 l L suffices. Each such word spreads forward to at most l L² wires, hence changes at most g=l Δ L² effects. For fixed discarded basis labels z,z', the partial matrix element of the conjugated word on A is supported on at most l L² retained qubits, the retained part of its forward cone. If l L²<=u, Eq. (152) applies with the same isometry to every one of these coefficients. Reassembling the matrix units on A gives identical diagonal compressions and zero off-diagonal compressions, as required in Protected.

The earlier polynomial in [Proposition 23 and Eqs. (182)-(191)](https://arxiv.org/pdf/2609.40220v1#page=36) budgets protected support O(sqrt(N) L^(5/2)), because the active input count can be NL and the degree costs its square root. Here the support budget is O(L²), and concentration or a boundary estimate accounts for the rest.

Take δ=b/2. For L<=c sqrt(N)/log(N+1), the support fits αN. With t=floor(δ sqrt(m/g)/6), the first inequality in (2) holds, while t is at least a constant times log(N+1)/c minus one. Choose c sufficiently small for the second inequality in (2). This works at every sufficiently large size. The separate criterion (1) already suffices for L<=c'(N/log(N+1))^(2/5) because g sqrt(2k)=O(L^(5/2)). Its exponential estimate can be much stronger at small block dimensions. For (3) take L<=c'' sqrt(N)/(1+log log(N+2)). Then g=o(N) and (δ m-g)/(64 R) is at least a positive family constant times (1+log log(N+2))/c''. Meanwhile m k=O(N^(3/2)). A sufficiently small fixed c'' makes (3) hold for all large sizes. The inner logarithms in the depth consequence are natural. This proves the stated consequence including mixtures. No efficiency assumption on preparing the stabilizer or on the discarded width is used.

## A linear party bound even with unrestricted local processing

We prove the distributed assertion in the first paragraph. The new ingredient is combining many effects before applying (2). We use the same Hamiltonian with m>=c₀N and the same λ and α. An output wire of a party is active if it is in the backward cone of the retained N wires through the last D layers. Retain only these cones, dropping any operations with no retained descendants. There are at most L N active wires at the interface, L=2^D. Fresh zero ancillas there can be supplied by separate singleton parties. All local channels can be dilated to unitaries using extra private zero inputs and discarded environments. The shared state together with these inputs is still a stabilizer. The unitary for a party can have arbitrary width. No communication or conditioning on joint success is allowed during the channels.

Fix an integer r sufficiently large in terms of the family and D alone. Suppose each party supplies at most L N/r active wires. Merge whole parties greedily until a group reaches L N/r, then start a new group. With the possibly smaller last group this gives at most r groups, each supplying at most 2 L N/r active wires. Empty parties can be ignored, retaining their inputs only as idle discarded qubits. Put

    a=l L,    R=(r+1)^a.

Each original term sees a set S of at most a groups in its backward cone at the interface. For its block take **all** Pauli labels on the full inputs of these groups, including local dilation ancillas. This suffices to expand the pulled-back term. Any such word, propagated forward, sees at most 2a L² N/r retained qubits, plus discarded environments. This fits u for large r and large N. The partial-matrix-element argument applies.

For each occurring S let n_S be its number of terms. Replace these terms by

    M_S=ceil(R n_S/m)  copies of  (R/(m M_S)) sum_{i of type S} h_i.

These are commuting effects using exactly the same blocks. The number M of effects lies between R and 2R since there are at most R types. Their sum is (R/m)H. In particular the exterior has energy at least λR>=(λ/2)M. This use of fractional rescaling keeps the count independent of N even for extremely unbalanced multiplicities.

Only types meeting S can be changed by a word of its block. Before rescaling, at most 2a L² Δ N/r original terms meet S, by the forward cones of all interface wires in the groups of S. Encode each type by a sorted list padded to a positions with a blank symbol. At most a²(r+1)^(a-1) types meet S, by choosing a position and a group from S. Including the ceiling costs, one may take

    g = ceil(R (2a L² Δ/(r c₀) + a²/(r+1))).

Thus g/M=O_D(1/r), and log M=O_D(log r). For b=λ/2 and δ=λ/4 take t=floor(δ sqrt(M/g)/6). For sufficiently large fixed r, t grows at least as a positive constant times sqrt(r) minus one and hence 4^t>1+2M. Criterion (2) gives mean energy greater than (λ/4)M in the rescaled Hamiltonian, thus greater than (λ/4)m in H. This contradiction proves the party bound c_D=L/r at the fixed target (λ/4)m. A mixture of such preparations has the same lower bound by linearity. For a randomized architecture the conclusion is that the cap cannot hold in every branch.

There is no finite-size restriction on the local input dimensions other than finiteness itself. The joint sign test per block and the first-failure moment bound are both important here. Paying for even the logarithm of the local input dimension could invalidate the argument. This is a local-channel result for stabilizer resources. It makes no assertion about arbitrary pre-shared entanglement or unrestricted classical communication.
