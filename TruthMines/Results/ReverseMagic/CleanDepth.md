# Any prescribed terminal depth with a local test on the discarded wires

Paper result of 26 December 2026. This complements Combined.md. The bound here tests O(N) external bits, regardless of the total workspace. Even a small positive density of failures in this test is permitted. The resulting condition includes clean workspace at arbitrary fixed terminal depth. It does not assume that the auxiliary wires start the terminal circuit clean.

## 1. Statement

Fix d>=0. Use the same family and all the resource allowances of Combined.md up to and including the intermediate rotation sequence. Replace its terminal stage by an arbitrary depth-d circuit M of one- and two-qubit gates on the whole width. Let S be the N physical system outputs. Form the structural backward cones R_i for each wire i through

    M* followed by a layer of arbitrary one-qubit Paulis followed by M.

Retain the wire itself in each cone, even for a gate which happens to factor. This incidence relation is symmetric by reflection. Put R(A) equal to the union of the R_i over i in A. With K=4^d, each R_i has size and participation at most K. Let E=R^3(S) minus S. These are external output wires, at most K^3 N of them. Let G_E count ones on E, in any individually chosen orthonormal bases.

There are positive constants epsilon,beta,c,B depending on d such that, for arbitrary finite width and transported binary dimension r<=beta N,

    Pr[ H_N <= epsilon N AND G_E <= epsilon N ]
        <= B exp[-c N / ((1+D) 2^(6D))].                              (C1)

Here H_N is the real rational frustration-free bounded-degree commuting-projector sum on the physical system alone. Its terms do not depend on M or the bases. The probability is the joint measurement probability of commuting observables. In particular (C1) applies if all the external bits are returned clean, or only the selected ones are. Other external wires can be discarded in any state. A sufficiently small mean of H_N+G_E implies the same bottom-depth lower bounds as in Combined.md. When the tail is empty use bounded support after pullback of each of O(N) terms, including the chosen basis tests.

Constants may be decreased and the site enlarged so that (C1) and the unconstrained-discard theorem of Combined.md hold on one and the same family. Terminal depth must be specified before choosing the family. For unrestricted discarding after two or more full-width layers the extra hypothesis is material. The SWAP witness of LastLayer.md shows why one cannot simply erase the test from this argument.

## 2. A local measure of change

Take the family with 24 Bell ports from Combined.md, writing N=s n. Use the copy lemma with patch bound k=2K and choose all parameters as there, with the additional requirements below. Use the same maximal white-noise marginal at t=0 and independent first variations. Let H_aux be the encoded pin and port sum. For one Pauli P just before the terminal circuit set W=M P M*. Allow arbitrary product bases on E. Conjugate W into these bases for the entire proof. It is still a Hermitian unitary with the same cones. Denote by J the inclusion setting all E bits to zero, with all other inputs free.

For an observable O on the system put

    T(O)=J* W* O W J.

This acts on system wires alone, since R(S) is contained in S union E. For system bit i use the three single-qubit Pauli axes P_i to define

    b_i = 1 - (1 + sum_{P_i=X_i,Y_i,Z_i} tau(P_i T(P_i))) / 4,         (C2)

with normalized trace tau. This is the probability of a failed Bell test on output i and its untouched reference in the following experiment. Start all physical system bits in individual Bell pairs with references. Start E in zero and take every other external wire as maximally mixed. Apply W and test all system-reference pairs in the Bell basis. Formula (C2) follows by expanding the Bell projector, transposing the reference Pauli in that expansion. In particular 0<=b_i<=1. Each b_i only uses the bounded cone R_i.

Fix any small eta,theta>0. We claim the uniform separation

    A + W* A W >= delta n I,    A=H_aux + G_E,                         (C3)

for all W with at least eta n indices i having b_i>=theta. It holds with delta=c_1 t^2 for all sufficiently small positive t and all sufficiently large sizes at the original algebraically independent parameters. The constants here do not depend on the workspace. We prove this before choosing theta and eta.

## 3. Clean compression is locally multiplicative to second order

Suppose (C3) fails along t tending to zero, with energies o(n t^2) on normalized input vectors psi, allowing purification. The test is a commuting sum on each side separately. Use a graph whose vertices are whole sites and individual external wires, with edges for incidence in R and for port pairs. Its degree is bounded in terms of s,d. At a typical site every individual input and output penalty in any prescribed fixed radius has expectation o(t^2). More precisely, choose a vanishing threshold multiplier slower than the ratio of the total expectation to n t^2, and count by bounded participation. All but o(n) roots have this property. The radius can be increased by any fixed amount before selecting roots. All the following estimates take place in these neighborhoods, with constants uniform in their finite size.

For every external wire j in R^2(S) near such a root, let p_j be its one projector. Then

    || p_j W J || = o(t)                                                (C4)

on the entire clean sector, not just the vector psi. To see this, project psi onto validity of the input site pins meeting R_j and onto zero on the external part of R_j. The required external bits lie in E. The projection changes the vector by o(t) in norm, by the union bound. After applying W the new vector still has p_j failure amplitude o(t). Normalize that input. Its marginal on the system part of R_j is bounded below by half the maximally mixed state for all small t, since |R_j|<=K and these marginals are prescribed. The local positive operator obtained by compressing W* p_j W against the zero bits therefore has trace o(t^2), with a factor bounded by 2^(K+1). Its norm is at most its trace. This proves (C4). The same proof gives the operator estimate for inputs that have only the external bits of R_j set to zero. Other wires are irrelevant.

For a contraction O on one or two system wires near the root the stronger statement is

    || (I-J J*) W* O W J || = o(t).                                    (C5)

Indeed only external j in the cone of O can be excited. For each such j insert, immediately between W* and O, the projection setting the external part of R_j to zero and its complement. On the zero part use the local version of (C4) and W*=W. The complement commutes with O and its norm on W J is o(t) by (C4) on the external bits of R_j, which lie within R^2(S). Sum the bounded number of failures. This explains the three iterations in the definition of E. In particular, for one- or two-qubit contractions O_1,O_2 as above,

    || T(O_1 O_2) - T(O_1) T(O_2) || = o(t^2).                          (C6)

The difference factors through I-J J*, using (C5) twice. For a one-qubit Pauli X and an anticommuting Pauli Z, T(Z)^2=I+o(t^2) and T(X)T(Z)+T(Z)T(X)=o(t^2) in operator norm. Cyclicity of normalized trace gives tau(T(X))=o(t^2). This step matters because a general unital completely positive map need not preserve normalized trace.

## 4. First-order constraints and the extensive separation

Compare the small output marginals on W psi to the input expectations on psi. For an X singleton or A_i B_j pair as in OutputLayers.md, replace the relevant external input bits by their projection onto zero and the input and output pins by their valid projections on the respective sides. Each expectation changes by o(t). The input side then evaluates T on the prescribed physical marginals. Equation (C6) lets us use products of singleton images for pairs. The constant term is o(t) for a singleton by the trace argument, and for a disjoint pair by factorization. The first-order term with the current T held fixed is exactly the prescribed comparison in the copy lemma.

Pass to limits of the local patterns, matrices and frames. Limit maps carry qubit generators to traceless Hermitian unitaries with the required commutation and anticommutation relations by (C6). Their patch size and participation are bounded by K. Thus on each inspected output site the limit map copies every qubit algebra to the same position in one input site, with the signs unchanged. On a whole site or two, products of any fixed number of generators are also copied. Indeed leakage in (C5) for a product is bounded by the sum of the individual leakages, by telescoping, with the number of factors bounded by 2s for Pauli words. The system cone uses only clean external bits. This gives comparison on the whole Bell test, which need not have small support within a site.

Consequently for each outgoing port edge from i to sigma_l i the images of its endpoints obey

    p(sigma_l i) = sigma_l p(i).

Otherwise the copied ports in the input belong to two different pure Bell pairs and their joint Bell test has expectation 1/4 rather than one. Here input and output port constraints have vanishing failure, and the site encoding at both ends tends to the same isometry. Include in the inspected radius the possible image sites and their port partners.

For clarity about uniformity, at finite t consider only the good sites above. Assign a site if every T(X_i),T(Z_i) is within 1/5 in operator norm of the corresponding generator at one candidate site, and otherwise leave it unassigned. Candidates lie in the union of the local cones. The assignment is unique and injective for small t, since images of distinct generators from different sites commute up to o(t^2) by (C5) and the product estimate, whereas the commutator at a colliding site has norm two. This remains true for two good sites far apart, using their two individual leakage estimates. The fraction unassigned, the fraction of assigned edges violating the port equation, and the fraction with copying error above any fixed positive tolerance all vanish. Otherwise a subsequence of bounded good neighborhoods realizing a failure would contradict the limiting conclusions. Complete the injection to a permutation. The 12 permutations of Combined.md then force only o(n) sites to move. In particular all but o(n) physical qubits have b_i tending to zero in the sense of every fixed threshold, by (C2) and (C6). This contradicts the hypothesis on b_i and proves (C3).

## 5. From few changed pairs to small Pauli tails

Let a_0 n be the linear support threshold of the protected data band. Choose eta<a_0/4 and lambda so small that K lambda<a_0/4. Consider the other case, in which fewer than eta n of the b_i are >=theta. We bound W on the input sector G_E<=lambda n. Here the argument uses the distribution of **all** Bell outcomes, rather than closeness of the full circuit to the identity.

It suffices to study Paulis supported on the backward cone of S union E through M, since the final projection pulls back to this cone. The support of W is then contained in its forward cone through M. Together with S and E, these use O(n) wires with a uniform constant. Ignore all other wires. Let b count the external wires retained outside E. For fixed computational string z on E of weight <=lambda n, let J_z insert that string. Expand as a rectangular map

    W J_z = sum_P P tensor A_(P,z),

where P runs through system Paulis and A_(P,z) maps b external input bits to all retained external outputs. Repeat the Bell experiment with z on E. By orthogonality of the system-reference Bell states, the probability of the complete Pauli outcome P is

    2^(-b) || A_(P,z) ||_HS^2.                                          (C7)

Outside the exceptional eta n positions and K lambda n positions whose cones contain flipped external bits, each failure has probability below theta. A set of outcomes with disjoint cones is independent, since the system pairs, fixed input bits and maximally mixed external bits form a product over the indicated blocks. The reference of each tested bit is fresh, and the cones include the bit itself. Color the remaining cones with at most K^2 colors as before. If more than a_0 n Bell tests fail, at least a_0 n/(2 K^2) failures occur in one color. A union bound over subsets gives

    Pr[ wt(P)>a_0 n ] <= 2^N theta^(a_0 n/(2 K^2)).                     (C8)

The bound counts subsets of all N positions, so no extra color factor is needed. For one z the operator norm of the sum of heavy terms is at most the sum of their coefficient Hilbert-Schmidt norms. By (C7), Cauchy-Schwarz and (C8), this is at most

    2^N 2^(b/2) [2^N theta^(a_0 n/(2 K^2))]^(1/2).

Summing over all allowed z costs at most 2^|E|. Both b and |E| are bounded by constants times n fixed before choosing theta. Take theta sufficiently small to make the resulting bound exp(-gamma n) with gamma>0. This works uniformly even when the actual inputs in the low band are entangled. The product experiment is only an identity for the coefficients of W.

## 6. Conclusion and a necessary amount of external randomness

With eta and theta now fixed choose t small and rationally perturb all parameters as in Combined.md. The penalties change by o(1) per term under sufficiently small perturbations and (C3) survives with reduced delta. The condition on b_i is independent of these parameters. Take lambda smaller if needed so lambda<delta/4. Use the tensor product, in the decoded frame, of the protected data band and the full sector A<=lambda n. It contains the simultaneous low event of (C1) for small epsilon. Operators on at most a_0 n physical qubits, with arbitrary action on external wires, compress to logical identity times an operator by taking matrix elements on the other factors.

In the few-change case the low-weight part of the expansion in Section 5 therefore has exactly this property, with exponentially small remainder. Hermitianize the two parts after compression if necessary. In the many-change case (C3) gives exponentially small overlap of the two auxiliary bands by the short imaginary-time estimate of Combined.md Section 8. The sums have O(n) total incident norm, bounded locality and bounded norm per wire. This proves the compressed-Pauli hypothesis for the pullback through M on O(n) wires. Apply Exponential.md and the support reduction of ManyStages.md. This proves (C1).

For the same family, the earlier combined proof uses separation for the same range of sufficiently small real t. Its own eta and theta can be chosen separately. Both separations persist at common rational parameters. This justifies simultaneous choice of the family.

As a corollary, fix D. If the low system event has probability exp(-o(N)) or greater, every product-basis measurement on E conditioned on that event has min-entropy Omega(N). Indeed any chosen string, even its entire Hamming ball of radius epsilon N, can be treated as the zero string by local basis choices in (C1). This is a bound on the outcome distribution. It does not assert a lower bound on the von Neumann entropy of the discarded state.
