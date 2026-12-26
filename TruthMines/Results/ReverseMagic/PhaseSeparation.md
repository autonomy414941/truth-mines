# One parallel phase layer between two Cliffords versus a shallow circuit on either side of one Clifford

Paper theorem, 26 December 2026. This note gives a state separation at the second level of the magic hierarchy. It also gives a bounded-degree low-energy version for each prescribed final depth. The construction changes both the code input and the local isometry in Anchors.md. It uses only binary codes. For a complete fixed-depth proof take Sections 1-3 here, PhaseBound.md and Sections 5-6 here. Section 4 explains how to use the earlier quantitative estimates as well.

## 1. Result

Use chronological order. C denotes an arbitrary Clifford and Q a layer circuit of disjoint one- and two-qubit gates per step, at any connectivity. Start with zeros. With the notation in Parham [arXiv:2504.19966v2](https://arxiv.org/abs/2504.19966), CQC is A_2^CQ and QCQ is A_2^QC. A width lower bound is unnecessary on the hard side. Every width there may be any finite number, with completely free final discard.

There is a polynomial-time specified family of **real signed flat states** on N output qubits, for all sufficiently large N,

    |psi_N> = 2^(-N/2) sum_x (-1)^g_N(x) |x>,

with both of the following properties.

* Two Cliffords with a single intervening layer of one-qubit diagonal gates prepare the state exactly with zeroed workspace, using O(N²) total qubits and polynomially many elementary gates. The phases are specified by polynomial-time computable dyadic multiples of pi. In particular these are explicit states in A_2^CQ(1).
* For every fixed D,d there are b,c>0 such that, for all sufficiently large N, **squared fidelity** with the state is at most exp(-c N) for every output of initial depth D, a global Clifford and final depth d. This remains true with arbitrarily many intermediate Clifford gates and Pauli rotations of total transported binary span dimension at most b N, and for mixtures. Both shallow circuits can entangle the entire workspace. Thus even the closure in constant-error approximate preparation by fixed-depth QCQ misses these states. Both orders at level one are included in QCQ.

Here independent labels are counted after moving all middle Cliffords to one side. An arbitrary gate on two wires in the middle adds at most four to this dimension, by expansion in its Pauli algebra. There is no restriction on the transported directions inside the span or their multiplicities. The hardness statement allows nonuniform real gates.

There is a more local result **before** combining the blocks for different d. For each d there is one family H on M qubits of bounded-degree, bounded-locality, real rational frustration-free commuting-projector sums with Theta(M) terms. A signed flat ground state has the exact preparation above with O(M²) width. For every fixed D the probability to measure H<=e M in the hard model is at most exp(-c M), with e,b,c>0 possibly depending on D,d. Alternatively one e>0 works simultaneously for every D at the rate of FiniteTail.md, including the indicated slowly growing D and rank. All constants in these assertions are independent of workspace. The family of Hamiltonians is allowed to depend on d. No fixed locality or common energy threshold over unbounded d is asserted for the final state family.

This gives one direction of separation between the two orders at level two. In particular it gives the k=2 step of the **state** question in Parham, Open Problem 5, and a lower bound against A_2^QC in the direction of Open Problem 4. The converse order, hardness against their union MH_2, and general NLSS and quantum PCP are separate questions. [Folkertsma and Speelman, Corollary 6.6](https://arxiv.org/pdf/2612.02413#page=79) give an approximate collapse to an absolute constant level at polynomial width, resolving the all-level question negatively in the approximate setting. Our separation concerns the two orders at the second level. [Li, Appendix B.1](https://arxiv.org/pdf/2603.25023#page=20) places the ZX-cat variant (|0^n>+i|+^n>)/sqrt(2) in QCQ by conjugating a Clifford Pauli rotation with two local basis changes. The family here has exponentially small fidelity against that whole class. [Al-Ghattas, Gamarnik and Kiani, Corollary 1.7(i)](https://arxiv.org/pdf/2610.02166v2#page=10) use a linear total width bound for their higher-level obstruction. The upper bound uses arbitrary one-qubit phases, without a T-depth claim. In particular the state family itself has short preparation circuits.

## 2. An expanding binary input

Here are details to make the code input explicit. Use Golowich and Kaufman, [ITCS 2024, 54](https://doi.org/10.4230/LIPIcs.ITCS.2024.54), Section 3, especially Corollary 11 and Theorems 12, 13 and 16. Work over F_2. Fix a sufficiently large power Q of two. Write l=Q+1, a=floor(l/4). Pick inner dimensions a and l-a with both products in Corollary 11 expanding. For instance maximize the minimum product expansion of the two pairs, fixing ties lexicographically. This is a finite search with fixed l. Take the inverse-closed Cayley generating sets of Theorem 12 in both directions of the square complex. Its group order is n=Q^(2j)(Q^(4j)-1). Consecutive orders have bounded ratio. In the four-partite square complex, one square is indexed by a starting group element and one generator of each kind, giving l² n squares. There are four parts with n vertices each and two parts per check kind. The dual local tensor spaces have dimensions a(l-a) and (l-a)a, respectively. Both the inner pair and its dual are selected to have product expansion. The binary CSS code on l² n bits has check spaces of dimension a(l-a) at the two types of vertices for each check kind. Take any basis locally. Changing the list within a local space changes syndrome weights by at most a fixed factor. There are 2n a(l-a) checks of each kind and at least l² n/4 logical bits. The row and column weights are bounded. These codes have small-set boundary and coboundary expansion by Theorem 16.

For clarity, consider the path of binary Paulis from I to any nontrivial logical Pauli in one-bit steps. At least one of the two components ends outside the corresponding stabilizer row space. If its distance to this row space is r at some step and r<=alpha l² n for the expansion constant alpha, apply small-set expansion to a minimum representative. The opposite syndrome is unchanged and has weight at least c r for c>0, using the linear check count. Consequently the endpoint distance in this component exceeds alpha l² n. Since distance changes by at most one, some step has syndrome weight Omega(n). This is the binary energy barrier. Use two independent copies, with a site for each group element and 2l² data bits per site. The barrier B is still Omega(n), since a nontrivial endpoint is nontrivial in some copy.

We recall the elementary protected-band argument of Wei, Han, Li and Liu [arXiv:2609.40220v1](https://arxiv.org/abs/2609.40220), Lemma 20, here in characteristic two with no illegal letters. Each term is the failure projector of a check. Each occurring syndrome subspace is a Pauli translate of the code, by expanding a nonzero map between the two subspaces in Paulis. For all syndromes of weight <=e_0 n draw the directed edges given by Paulis of weight <=u_0 n whose two endpoints are in the list. All edges have reverse edges. Fix small positive e_0,u_0 with (2e_0+u_0 Delta)n<B, where Delta bounds incidence. A closed walk has stabilizer product up to phase. Indeed each prefix has syndrome equal to the difference of its endpoints, of weight <=2e_0 n. Refining each edge into single-bit moves adds at most u_0 Delta n. A closed-walk label has zero syndrome and the barrier rules out a nontrivial logical endpoint. Choose paths in each connected component from an arbitrary root, identifying the root with the code by any Pauli. These paths identify every edge action with a scalar on the logical space by the closed-walk property and Pauli commutation. Expanding operators in Paulis proves the protected identity for compression to the **whole** low band. Its logical dimension is >=exp(rho n) and the protected support includes any a_0 n sites for a fixed a_0>0.

Conjugate the data checks by single-bit Hadamards as follows. In each copy choose a row basis of the X checks and put it in systematic form [I | A]. The uniform sum on this row space is a ground state by CSS orthogonality. Hadamards on the nonpivots give the full signed flat state with phase (-1)^(u^T A v) on the pivot and nonpivot bits u,v. This conjugation preserves locality, real rational projectors and the protected band.

Use l directed port colors, the Cayley permutations and their inverse directions given by the inverse-closed set. Each site has l incoming and l outgoing registers of q bits each. There is fixed vertex expansion with the set itself included, in both directions. Indeed for S of at most n/2 vertices apply the one-sided bound lambda_2<=2 sqrt(l-1) to the centered indicator. A possible bipartite eigenvalue -l is harmless for this upper estimate. At least (l-2 sqrt(l-1)) |S|/2 edges leave S. Each other vertex receives at most l of them. Thus one can use the path estimates of Anchors.md with an expansion factor greater than one and odd degree l. Substituting these fixed constants changes only the constants in those estimates.

Use a tensor of H-transformed Bell pairs between each outgoing and corresponding incoming register. For labels y,z of an edge the normalized amplitudes are 2^(-q)(-1)^(y dot z). The outgoing test for a character on z is its Hadamard conjugate on y. These pairs also have real rational projectors. The data and the entire port state together are now a signed flat state with a quadratic binary phase.

## 3. A flat local isometry with both Pauli signals

For arbitrary fixed K we construct a site encoding of the k=2l²+2l q stored bits into s physical bits. Let s=3h with h a large power of two, and set q=ceil((K+5)log_2 s). Thus s and k are even. Take 2s distinct q-bit vectors with first coordinate one and corresponding Walsh characters chi_a, indexed by the physical P_a=X_i,Z_i. Let F_a(t) in {+1,-1} be the majority of chi_a on the l incoming registers of the stored string t. Its mean is zero. In fact flipping first coordinates of all l incoming registers changes its sign. For a fixed incoming port z,

    E chi_b(z) F_a(t) = kappa [a=b],       kappa = binom(l-1,(l-1)/2)/2^(l-1).

This follows by conditioning on a tie among the remaining votes and by orthogonality of distinct characters.

We will give a partition of the whole physical cube into equal fibers labelled by t, with a binary sign H(x) on each physical string. Write t(x) for its fiber label. The isometry has columns

    J |t> = 2^(-(s-k)/2) sum_(x: t(x)=t) (-1)^H(x) |x>.

For every operator O supported on at most K physical bits, the required identity, with tau the normalized trace, is

    J* O J = tau(O) I + 2^(-r) sum_a tau(P_a O) diag(F_a),       r=2+log_2(2h).       (L1)

Both types of physical Pauli occur here. A linear function t(x) carrying a bit depending on x_i would generally lose the X_i signal. The construction uses different affine equations in different portions of the cube.

### 3.1. Select portions of the cube

Split into three groups of h coordinates. In each pick r binary linear parity rows supported in that group with every nonzero combination of weight >K. Independent uniform rows suffice since the failure probability is at most 2^r 2^(-h) sum_(j<=K) binom(h,j). Call the first parity in each group b_1,b_2,b_3. Use the following three disjoint cases.

* b_2=b_3=0 selects group 1.
* b_3=1 and b_1=0 selects group 2.
* b_1=b_2=1 selects group 3.

In each case take r-2 further parity rows of one of the other two groups to select one of the 2h choices of i and X or Z in the selected group. This creates exactly one branch per axis a. For each remaining first-parity triple take r-3 additional rows of the first group as a fallback index. Every branch B, including the fallback branches, fixes r independent parity rows, each nonzero combination having weight >K. There are 2^r branches of equal size. In an axis branch for i none of its selector equations uses coordinate i.

### 3.2. Label the strings in a branch

In an X_i branch choose k further linear equations on the s-1 bits other than i. Their right sides are the k bits of t. In a Z_i branch impose (-1)^x_i=F_a(t) and choose k-1 further equations excluding i. Their right sides encode the index of t in the corresponding sign class, in lexicographic order. The two sign classes have the same size. In a fallback branch choose k further equations on all s bits with right sides t.

For the parity rows of each branch, including its selector and the further equations but excluding the special single-bit constraint, require both of the following properties on the s-1 relevant coordinates, or all s in a fallback branch.

1. Every nonzero combination of the rows has weight >K.
2. The joint kernel contains no nonzero vector of weight <=K.

We choose all further rows and the frequencies by the common construction below. All sets S_(B,t) of solutions are affine spaces of size 2^(s-r-k). They partition the cube. In particular at fixed t all branches have the same squared amplitude. Both requirements concern the same parity matrix.

### 3.3. Cancel interference

Let R_B be the row span of all defining equations for S_(B,t), now including the Z_i constraint when present. Its dimension is r+k. Choose one frequency v_(B,t) of s bits per pair. In an X_i branch prescribe (-1)^(v_(B,t),i)=F_a(t). Require that for any two **different** pairs h_1=(B,t), h_2=(B',t') and any binary z of weight <=K,

    v_(h_1)+v_(h_2)+z is outside R_B+R_(B') .

Take H(x)=v_(B,t) dot x on S_(B,t). We explain the cancellation before specifying the two matrices.

For X^u Z^z with support <=K, a cross term between different indices is summed on the intersection of one affine set and a translate of the other. If nonempty the direction of the intersection has orthogonal space R_B+R_(B'). The summand is, up to constant phase, the character of frequency v_(h_1)+v_(h_2)+z. Thus the term vanishes. Within one index, u must lie in the direction of that affine space and z must lie in R_B. By the two distance properties the identity is the only possibility in a fallback branch. Besides identity, the only possibility in an X_i branch is X_i, with sign F_a(t). In a Z_i branch only Z_i remains besides identity, also with sign F_a(t). This proves (L1) by Pauli expansion, including the case of Y operators.

We use just two additional common binary matrices. Let D be a k-row matrix on all s bits. Require the kernel of its first k-1 rows to have minimum distance >K. Let W have r+k rows on s bits. Require that stacking all 3r original group rows, D and W gives independent rows whose joint span has minimum weight >K+2. Start with group rows having this stronger distance. A union bound on random D,W costs at most

    2^(-(k-1)) sum_(j=1..K) binom(s,j)
      + 2^(4r+2k-s) sum_(j=0..K+2) binom(s,j).

Use D punctured at i in an axis branch, omitting its last row in a Z_i branch. Use D unchanged in fallback branches. Indeed a small vector on the punctured coordinates in the kernel extends by a zero at i to a small vector in the kernel of the first k-1 rows. A low-weight row combination after puncturing would extend to a combination of the original rows of weight at most K+1. This supplies both distance properties. For the class index in a Z_i branch one can use the k-1 coordinates of the quotient by the string that flips the first bit of every incoming register. The two representatives of any quotient point have opposite signs. This is an equally valid indexing. Choose the frequency by multiplying the concatenated binary index (B,t) by W, changing only bit i if needed in an X_i branch. A forbidden frequency difference would give a nonzero combination involving W of weight <=K+2. Explicitly replace every punctured row by its full row, absorbing the discrepancy into the singleton at the marked coordinate of that branch. These discrepancies, the possible Z singletons and the frequency corrections are all supported on the same at most two coordinates. Their sum with z has weight at most K+2. The W multiplier is nonzero because the indices differ. Thus this implementation works simultaneously for every pair.

The columns are real rational, since s-k is even. Complete to a rational orthogonal gate by successive Householder reflections. At each step map the current unit column to its target using their difference as the normal, skipping matched columns. Previously matched columns are orthogonal to the normal. Use input pins on the s-k extra bits. All searches in this section are finite for fixed K. They can be run by increasing h and exhaustive search subject to the stated tests.

## 4. Applying the depth lower bound

Take K at least 4^d+2 and use the encoding of Section 3 on every site. Penalize the failed pins by one projector per site and the failed port states by one projector per edge. Conjugate these and the data terms by the orthogonal site gates. This gives the claimed H. In particular it has a fixed finite list of real rational local matrices up to wire names.

Here we check the exact hypotheses for the previous proofs. After pin compression (L1) is trivial on data and outgoing registers and diagonal in incoming labels. The incoming labels are independent uniform under the port tests. Applying (L1) to simple tensors and then expanding gives normalized trace for every operator O on at most K bits, even with an exterior spectator. For an edge i to j and the encoded outgoing observable Q at i given by the Hadamard conjugate of chi_a, one likewise gets

    <Q O> = 2^(-r) kappa tau(P_(j,a) O).                                    (L2)

Indeed Q preserves the pins so can be pulled to the left after compression. Its outgoing action is equivalent on the pair to the incoming character at j. At j use the tie computation above. The argument includes O acting also at i and is an operator identity on the unconstrained factors. It uses just the pins and incident port projectors for the participating sites. Projecting locally changes the expectations by at most a constant times the square root of their total expected failures, as in Anchors.md Section 2.

Thus (L2) supplies (A3) there with a positive constant. No property of the previous perturbed isometry beyond these trace and correlation identities enters Anchors.md Section 3. The data band in Section 2 supplies precisely a positive logical rate with protection on a_0 n sites. The bidirectional expansion gives (A4)-(A5), with modified constants. SwapPath.md Sections 2-4 therefore give (S7) for every Pauli missing a fraction f of the site cones, with auxiliary cut a fixed power of f times n. The change from one data bit to a fixed 2l² per site is included in a_0. External wires remain unrestricted.

Apply Accessible.md Sections 2-6. For fixed D,d the constants absorb the factor s from M=sn and give exponential suppression. For the common-cut version take f=4^(-s 2^d)/4 in (S7). This gives (F3) of FiniteTail.md. All remaining arguments there use only this estimate, a positive logical rate and bounded local coefficient sums. The state in the next section is in the ground space, so either low-band estimate bounds its squared fidelity. Even without including rotations in the proof one can absorb them by multiplying the probability by 2^R for rank R. Indeed their product after transport expands in at most 2^R orthogonal Paulis with coefficient squared norm one under normalized trace. Each Pauli can be included in the global Clifford. Apply Cauchy-Schwarz on the projected amplitudes, also for a projection tensored with identity on discarded wires.

## 5. Exactly one parallel layer

For a block take the quadratic flat state in Section 2 and apply J on each site. Its amplitude on x=(x_i) has sign

    (-1)^[ sum_i H(x_i) + quadratic( (t(x_i))_i ) ]

and magnitude exactly 2^(-sn/2). This follows from the partition, without summing interfering representations. The sign exponent is a sum of Boolean functions, each of at most two sites. Even a dense matrix A in the data phase gives at most O((sn)²) such functions, since the total number of stored bits is at most sn. There is no bounded-degree restriction on this phase description. It differs from the local check list.

For a Boolean function f on m bits expand it as a **real-valued** Walsh sum f(x)=sum_U c_U (-1)^(U dot x), where c_U is a multiple of 2^(-m). Start all outputs in plus states, then compute each required parity into its own zero wire by Clifford gates. Use a separate zero wire for a constant character if desired. For each occurrence apply diag(exp(i pi c_U),exp(-i pi c_U)) on its wire, in one layer. Uncompute every parity by Clifford gates. This implements exactly the desired sign (-1)^f including the constant phase. Multiplication handles all functions in the same layer. A block of M=sn qubits uses at most C 2^(2s) M² wires including output for an absolute C. This is quadratic for fixed d. The dense phase never enters the Hamiltonian description.

## 6. A single explicit state sequence

Index blocks by j>=1, using terminal bound d=j. Use the fixed binary code parameters in Section 2, and run the algorithms for the site data of Section 3 with K=4^j+2. Denote the resulting site size by s_j. All relevant local functions and their truth tables depend just on j and the fixed code parameters. The searches need no estimate of how large a block must be before the lower bound takes effect.

On N output bits take j<=floor(log_2 N). Run each finite site search for at most N Turing steps, omitting unsuccessful indices at this size. For each completed index allow a budget

    B_j = floor(N · 2^(-2s_j-j)).

Skip the block if no group order n has s_j n<=B_j. Use the largest fitting order otherwise. Fill unused qubits with plus states, and tensor all chosen block states. These rules always fit and use polynomial classical time. Very large exponents can be handled by testing against the bit length of N before shifting. For an included block s_j<=log_2 N. One can generate the checks, take systematic form and tabulate all at-most-two-site terms and their Walsh coefficients in polynomial time. The strongly explicit Cayley construction and fixed inner codes suffice. The phases need O(log N) bits of precision in their exact dyadic descriptions. The total width for the parallel preparation is at most

    N + C sum_j 2^(2s_j) B_j² <= N + C N² sum_j 2^(-2j) .

This proves the clean preparation and uniformity claims. The use of fixed finite constants in the code input is conventional. Alternatively one can enumerate the pairs of a depth and a power of two Q, running the same cutoff for the finite code search as well. Choose inner codes by the maximum minimum expansion rule and skip invalid small parameters. The construction of the phase state uses only the two orthogonal binary check spaces and the finite site tests. No expansion guarantee is needed to include a block. For each fixed depth at least one fixed Q gives the proved guarantee, and it alone suffices below.

For arbitrary fixed D,d choose one fixed index j>=d. Its search eventually completes and its output length is at least delta_j N for all sufficiently large N, for some delta_j>0, by bounded ratios of the group orders. Higher indices do not change its budget. The full fidelity projector is bounded above by the projector onto that single block state tensored with identity. Producing the marginal on that block is allowed by the unrestricted-width theorem since all other outputs can be discarded. In particular no independence of the attempted preparations of different blocks is assumed. If b_block,c_block are the block constants, take b=b_block delta_j and c=c_block delta_j. The bound b N then fits the block rank budget and the negative exponent has magnitude at least c N. It proves the stated separation on all sufficiently large N, with a state sequence independent of the lower-bound depths.

At fixed terminal d one can further use the explicit exp(-C 2^(6D)) rate in Accessible.md Section 6 on this same block. For some c_d>0 and sufficiently large N, if 2^(6D)<=c_d log N and R<=sqrt(N), the squared fidelity is <=exp(-sqrt(N)). Choose c_d to keep the rank allowance and the probability exponent above N^(2/3) in block units, absorbing fixed block ratios and prefactors. No common c_d over all d is used.

## 7. A fixed gate alphabet and robustness to phase errors

There is a variant of the explicit state sequence obtained with only **one fixed additional gate** beyond a finite Clifford set. It still has exponentially small squared fidelity against the hard class. Its computational probabilities are exactly uniform, with complex phases. A direct trace-distance estimate for the approximation would lose the exponential conclusion.

Let U_*=diag(exp(2 pi i sqrt(2)),exp(-2 pi i sqrt(2))). Use a convergent p/q' of sqrt(2) with N³<=q'<=3N³. These convergents have consecutive denominators related by q'_(j+1)=2 q'_j+q'_(j-1), gcd(p,q')=1 and error less than 1/(q')², as follows also from the powers of 1+sqrt(2). To approximate any normalized angle alpha modulo 1 choose 0<=h<q' so that h p is the closest residue to q' alpha modulo q'. Then h sqrt(2) differs from alpha modulo 1 by at most 3/(2q'). Use h copies of the same parity, one U_* on each, and uncompute the copies. The layer has width O(N^5), clean return and one fixed phase gate. All classical calculations use polynomial time.

Call the new state psi'_N. On the output alone it is obtained from psi_N by multiplying commuting rotations exp(i delta_j P_j) on Z-type Pauli words. The sum of absolute angle errors is O(1/N). The rotations together have a Pauli expansion of coefficient one-norm at most

    product_j (|cos(delta_j)|+|sin(delta_j)|) <= exp(sum_j |delta_j|).

Every output Pauli costs at most one extra terminal layer, which is allowed by the state separation at d+1. In a purification of any attempted preparation apply the triangle inequality to the vector of amplitudes remaining after testing against psi'_N. This costs the displayed factor in amplitude, keeping an exponential probability bound. The same proof works for any final linear combination of Paulis of subexponential coefficient one-norm producing a normalized target. In particular replacing the exponent 3 by any fixed exponent >1 in the approximation still works with the corresponding reduced width, even when the sum of angle errors diverges.

For the original signed state, computational sampling is uniform and its amplitudes are polynomial-time computable. A Pauli expectation can also be estimated from the sign ratio at a uniform string and its Pauli shift, with bounded variance. This illustrates the scope of the separation for local energy estimation. It makes no classical sampling lower bound.

## 8. Finite checks and formal status

The accompanying phase_separation.py, also stored in tm-notes at problems/quantum-pcp-conjecture/checks/phase_separation.py (93f74f5445461741), checks the common-matrix realization at K=2 on a site of 192 physical bits with 62 stored bits. In this finite test there are 3 ports per direction, q=10, 2 data bits, r=9 and 160 independent stacked rows. Distinct syndromes of all 18,529 errors of weight at most two certify distance at least five for each of the two tests. The 512 branches have rank 71. Checking the singleton and pair syndromes covers the 84,787,712 within-branch cases of a Pauli of weight <=2. The test also decodes 8,192 random strings covering every branch, checks 3,142 X signs and verifies 3,844 systematic Fourier amplitudes and 2,046 integer Walsh reconstructions. These are local algebra checks. The asymptotic parameters use the existence proof in Sections 2 and 3.

Claim.phaseSeparation and Claim.phaseHamiltonian in Statement.lean specify the mathematical targets. The targets require real amplitudes, signed flatness and dyadic phases. They do not encode uniformity or a bound on classical bit complexity. Their end-to-end proofs, the explicit uniform algorithm and the fixed-gate variant are paper results. Neither the declarations nor the finite checks constitute a Lean proof of the existence theorems.

## 9. Shorter existence proof for the state statement

If uniform classical construction and a local Hamiltonian are omitted, Claim.phaseSeparation itself has a proof independent of the small-set expansion theorem for quantum Tanner codes. Use two data bits per site. In F_2^(2n) choose a uniformly random nested pair U subset V of dimensions floor(n/2) and 2n-floor(n/2). Then U^perp and V have the same marginal distribution. For any nonzero vector the probability of membership in either is at most 2·2^(-floor(n/2)). The union bound over all strings of weight at most delta n tends to zero for sufficiently small constant delta>0, for example by the binomial entropy bound 2 H_2(delta/2)<1/2. Thus there are choices with both distances greater than delta n.

Uniform coset vectors of U inside V span a code of dimension >=2^n. Any Pauli with a nonzero bit shift of weight <=delta n sends this code to disjoint cosets outside V. For zero bit shift and nonzero phase label of weight <=delta n the character sums within each coset vanish by the distance of U^perp. Hence this exact code projection has the needed logical protection on delta n/2 sites. The uniform vector on U becomes signed flat after single-bit Hadamards on nonpivots as in Section 2.

Use the eleven independent permutations of Anchors.md Section 2, selected for both expansion directions, as ports. Apply Section 3 with k=2+22q. In PhaseBound.md take the exact code projection tensored with the auxiliary low band as Q0. The target state lies in Q0. The proof of (2) through (10) uses only the logical protection, dimension, auxiliary energy and port expansion. In the path length estimate use u=1.1 and l=11. Beginning with the projection onto Q0 itself therefore bounds squared fidelity. Use all large site counts and the same disjoint-block argument, without a time limit for finding the code and graph. This proves the purely existential dyadic-angle Lean specification on paper. The algorithmic and Hamiltonian conclusions in the main text use the different explicit input in Section 2.
