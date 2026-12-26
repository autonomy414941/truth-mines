# One full-width layer followed by arbitrary prescribed output depth

Paper theorem, 2026-12-26. This strengthens the disjunction in LastLayer.md. It needs a different family with a constant number of extra Bell ports at each data site. The proof rules out permutations by testing these ports. It uses the local copy lemma of OutputLayers.md and the general probability estimate of Exponential.md. The new existence argument is on paper. Claim.finalStageBound in Statement.lean expresses the target directly.

## 1. Combined statement

For every fixed integer d >= 0 there is a family of bounded-degree, bounded-locality, frustration-free real rational commuting-projector Hamiltonians on unboundedly many physical output sizes N with Theta(N) terms and positive constants epsilon,beta,c,B. Allow

    zeros on any finite width
    -> arbitrary two-qubit depth D
    -> global Clifford
    -> arbitrarily many interleaved Clifford and Pauli rotation stages
       with transported binary span r <= beta N
    -> one arbitrary disjoint two-qubit layer on the whole width
    -> discard
    -> arbitrary two-qubit depth at most d on the outputs.

Both final stages are free of the span budget, and may both be used. The probability of measuring energy at most epsilon N is at most

    B exp(-c N / ((1+D) 2^(6D))).

The family and all constants may depend on d. The mean-energy improvement for empty transported tail in Exponential.md still applies. This is a statement about bounded-degree families. It leaves arbitrary final depth on the entire workspace and general polynomial-size preparation open.

Here is the proof. We only need the compressed-Pauli hypothesis of Exponential.md in the form

    Q' P Q' = I_log tensor M_P + R_P,   ||R_P|| <= exp(-gamma n).        (1)

The mixed form follows by the identical positive-product argument, cancelling the exact logical identity part and bounding the Hermitian remainder. Here n is the number of data qubits and the projection Q' includes the final operations by pulling the protected projection back through them. Enlarge the register under study to include the partners of all output wires in the matching. Gates entirely on other discarded wires can be ignored. Thus the register has size <=2N before the rotation-support reduction of ManyStages.md. The basis change compressing the transported axes acts only on the remaining discarded wires.

## 2. A bounded-degree consistency test for permutations

For all large n fix 12 permutations sigma_l of the n sites such that every permutation p moving m sites has

    sum_l #{i : p(sigma_l i) != sigma_l(p i)} >= m/12.                 (2)

For a proof, take the sigma_l independently uniform. For a given p select q=ceil(m/3) disjoint pairs (i,p i) on its nontrivial cycles, possible by taking alternate edges on each cycle and keeping enough. If there are fewer than m/12 failures in total, for each l more than 3q/4 of these pairs obey the equation. Choose a subset of ceil(3q/4) of them. Expose the two images of each successive selected pair, the first freely. The second is then prescribed, with conditional probability <=4/n for large n, since q<=ceil(n/3). There are at most 2^q choices. The failure probability for this p is <=[2^q (4/n)^(3q/4)]^12. The sum over m>=2 and at most n^m permutations at each m tends to zero, since q>=m/3. This proves (2). The argument needs existence only.

Each site stores one data qubit and 24 port qubits, one outgoing and one incoming per l. Connect outgoing (i,l) to incoming (sigma_l i,l) by a Bell pair |Phi+>. Each port is used exactly once, even when some endpoint pairs repeat or are loops. Its penalty I-|Phi+><Phi+| is a real rational projector.

Put h=2^d and k=2h^2. Choose s sufficiently large for the copy lemma of OutputLayers.md with this k. A real rational isometry J0 on the 25 stored qubits into s physical qubits has zero compression of every nonidentity Pauli through weight 2k+4. In the coset construction there take dim C0 even within two of s/2-13 and dim C1=dim C0+25. The probability that a fixed nonzero binary word belongs to C1 or to the dual of C0 is O(2^(-s/2+15)), so excluding all weights through 2k+4 is possible. The uniform superpositions on the 2^25 cosets are orthonormal and rational.

Use the original perturbation of OutputLayers.md with algebraically independent real x_P for all physical X_i and A_i B_j with A,B in {X,Z}, i<j, within each site. Put F=sum x_P P, v=sum x_P^2 and

    J_t = ((1-t^2 v) I + 2t F) J0 / (1+t^2 v).

Small physical marginals through size 2k are scalar on the encoded input and factor from any external register, exactly. For a physical observable O of this size on one or more valid sites, their expectation to first order is

    tau(O) + 4t sum_{z,P} x_P tau(P_z O) + O(t^2),                      (3)

where tau is normalized trace on the relevant registers and P_z acts in site z. Parameters are the same at every site. All bounded-support remainders are uniform. These statements follow by compression as in OutputLayers.md, also for the larger stored dimension.

Complete the isometry to a site orthogonal matrix E_t, using the stored bits and s-25 zero pins. A continuous completion near the limit is enough. More explicitly choose a rational orthogonal completion E0 by Householder reflections. The spaces J0 and F J0 are orthogonal and F J0 has Gram matrix v I. Rotate within each of the corresponding two-planes by cosine (1-t^2 v)/(1+t^2 v), sine 2t sqrt(v)/(1+t^2 v), fixing their orthogonal complement. This postcomposition of E0 is continuous and rational in t,x when expanded using the two frames. It is rational at rational parameters.

Let H_aux be the conjugate by the product of E_t of the sum of one penalty per site for any nonzero pin and one penalty per Bell pair. Write H for the sum of H_aux and the encoded data Hamiltonian of OutputLayers.md. All terms commute. We will first choose real parameters and later perturb them to rationals.

## 3. The central separation

Let U be an arbitrary depth-d circuit acting only on physical system qubits. The full-width layer conjugates a Pauli into a product V over cells. Each cell contains two system qubits, one system qubit alone, or one system qubit and an external qubit. On it V_e is identity or a traceless Hermitian unitary. Write

    W = U V U*.

These are exactly the conjugations needed for (1). Call a cell passive when its action on the system is identity tensor an external unitary, allowing a scalar phase. Use operator distance. For any fixed positive eta,theta, there exist arbitrarily small t>0 and delta>0 such that, uniformly in all sufficiently large n, all choices of U and V with at least eta n cells at distance >=theta from passive satisfy

    H_aux + W* H_aux W >= delta n I.                                    (4)

We prove the stronger lower bound c t^2 n for all sufficiently small t with the real parameters fixed. Suppose instead that along t tending to zero, in normalized states psi, the left side has expectation o(t^2 n). We take both input psi and output W psi; mixtures may be purified. The proof below uses only uniformly bounded neighborhoods. It first determines the permissible limiting actions in such neighborhoods, and then uses (2) on a simultaneous classical sample.

A neighborhood consists of entire sites, matching cells, and their external partners. Join sites linked by a gate of U, a matching cell or a Bell constraint. Degree is bounded solely in terms of s,d. At a uniform random root and in any fixed-radius neighborhood all pin and Bell failures before and after are o(t^2) with probability tending to one. For example declare a term bad at threshold t^2 times the square root of the total failure divided by n t^2, using any positive vanishing threshold multiplier if the total is zero. Count bad terms by Markov and use bounded degree. On such a neighborhood, projecting on all the needed valid pins and Bells and normalizing changes the state in trace norm by o(t). This follows from the union bound for commuting constraints and the pure-state trace distance formula.

Whenever we use local limits, take a subsequence with a fixed neighborhood pattern up to relabeling, converging gate matrices, local marginal states and local orthonormal frames. Also pass to fixed branches of any finite case distinctions. This is compactness on fixed finite-dimensional sets. Radii can be enlarged by any fixed amount in advance. In particular, all cones of U, the two endpoints of a port pair, the possible image sites below and their port partners are included. A radius 20(d+2) about the inspected site suffices. We give the passage from these limits to the random global sample explicitly in Section 7.

## 4. Two-qubit structure and compatible classical controls

Use local Pauli frames on a nonidentity crossing cell. It has the form

    V_e = f Z I + g I Z + c X X + b Y Y,
    c >= |b|,    f g = c b,    f^2+g^2+c^2+b^2 = 1.                    (5)

To see this, write its general traceless Hermitian Pauli expansion with local vectors a,a' and correlation matrix C. Squaring gives C a'=0, C^T a=0, cof(C)=a (a')^T and the squared norm condition. Rank three is impossible. At rank two, use left and right oriented singular frames with the last axes in the null directions. At rank one choose the nonzero singular directions as the X axes, and the last axes along any nonzero local vectors in their orthogonal planes. The rank-zero case is immediate. Proper rotations of frames are implemented by one-qubit unitaries.

Here and below trace out by normalized traces for densities written relative to normalized trace. For a crossing with external Pauli input and system identity, conjugation and tracing back to the external factor is diagonal in these frames. Its three eigenvalues on X,Y,Z are respectively

    f^2+c^2-g^2-b^2,   f^2+b^2-g^2-c^2,   lambda = f^2+g^2-c^2-b^2.

The transfer to the system alone has only the Z-to-Z entry gamma=4fg. Direct multiplication gives these formulas. In particular

    1-lambda^2 = 4 (f^2+g^2)(c^2+b^2),
    |gamma| <= 2 min(f^2+g^2,c^2+b^2) <= 1-lambda^2.                   (6)

The last inequality uses that the larger summand is at least one half. Consequently |gamma|/sqrt(1-lambda^2) <= sqrt(|gamma|), interpreting 0/0 as zero. A crossing with limiting gamma nonzero will be called a transfer cell. In this case all four coefficients in (5) have nonzero limits.

At each finite size choose all canonical frames globally, once, before sampling any controls or choosing a root. Fix the stated branch at every tie. On a convergent finite patch keep the branch tags constant along a subsequence. At a limiting tie with f=g=0 one has b=0, c=1, and either limiting prescription represents the same controlled channel with the corresponding measurement. At a tie with |f|=|g|>0 the cell is a transfer cell and will be excluded in the interior before any controlled-channel representation is used.

At finite t define one proxy system unitary for each classical control value chi in {+1,-1} on each crossing. Measure the external qubit in the displayed basis and use

    |f|>=|g|:    X basis,   L_chi=(f Z + chi c X)/sqrt(f^2+c^2),
    |f|< |g|:    Y basis,   L_chi=(g I + i chi c X)/sqrt(g^2+c^2).

Use the actual gate V_e on system-only cells and identity on identity cells. Denominators are at least 1/sqrt(2). These prescriptions give one simultaneous distribution on all control values omega by measuring the external register of the input. They are an analytic device and do not modify the preparation model. Write L_omega for the product of the system gates.

In the limit of a nontransfer crossing these formulas are exact controlled unitaries on the system, with orthogonal images of distinct controls on the external factor. Indeed b tends to zero since |b|<=c and c b=f g tends to zero. In the first case g tends to zero, giving control by X. In the second f tends to zero and Z sends the Y eigenvector of sign chi to that of sign -chi in the chosen phase convention, while X does so with coefficient i chi. Thus, after tracing the external factor, the limiting action is the corresponding classical mixture even when the input is entangled, using conditional system states in that case.

Every theta-far cell has a proxy bounded away from scalar on its system for every outcome. For the first case it is traceless. In the second, f^2<=|fg|<=c^2 and |b|<=c, so the distance to I tensor sign(g) Z is at most 3c+3c^2<=6c. Thus the X amplitude in the proxy is at least theta/6. A nontrivial system-only cell is already traceless. This argument also covers finite-t transfer cells.

## 5. First-order equations without an assumption on the external state

Take any set B of at most 2h cells in a good neighborhood. Its system qubits spread through U to at most 4h^2=2k qubits. Just before V, and just after V, the joint marginal on B of the system and the external partners therefore has the respective form

    (I+t K_B(t)) tensor A_t  + o(t),
    (I+t K_B(t)) tensor A'_t + o(t).                                   (7)

We use densities of normalized trace one. The same K_B(t) occurs on the two sides. It represents the derivative in (3) applied to the observables conjugated by U, holding U fixed at its current value. The error is uniform by bounded size and the local pin argument, and A_t,A'_t can be taken as the actual external marginals. Let K_B be the limiting derivative. The two states in (7) are related exactly by conjugation by V_B including the errors, since V is a product of cells.

Write A_t=sum_mu a_mu P_mu in the orthonormal external Pauli basis in (5), in normalized Hilbert-Schmidt norm. Use a fixed frame for identity cells. Projection of Ad(V_B)(I tensor A_t) orthogonally away from the external-only algebra has norm O(t), by (7). The squared norm is

    sum_mu |a_mu|^2 (1 - product_e lambda_{e,mu_e}^2) = O(t^2),           (8)

where the external-to-external eigenvalue of identity is one. This follows by subtracting the squared norm of the diagonal external projection from the full norm. In particular the limit A is uniform and independent on the external bits of transfer cells. Indeed on them all three traceless eigenvalues have modulus strictly below one.

Trace (7) to the system and compare first-order terms. Put

    Phi(K) = tau_ext[ V_B (K tensor A) V_B* ]

using limiting matrices. We obtain

    K_B = Phi(K_B) + C_B,                                              (9)

where C_B belongs to the span of nonempty products of Z's on transfer cells only. To verify this last restriction, a possible coefficient supported on nonempty T in the system-only marginal of Ad(V_B)(I tensor A_t) equals a_{Z_T} product_{e in T} gamma_e. All positions of T must be crossings in the same local frames. If some e in T has gamma_e tending to zero, (8) bounds |a_{Z_T}| sqrt(1-lambda_e^2) by O(t). Equation (6) then makes this coefficient o(t), including the case of exactly vanishing denominators. For the remaining terms the limit after division by t exists by (7) and (9). This controls even an arbitrarily slow approach of V_e to a controlled gate.

The map Phi is a mixture of product unitaries, by Section 4 for nontransfer cells using the actual limiting control probabilities. On each transfer system bit it acts independently by the Pauli mixture with weights g^2,c^2,b^2,f^2 on I,X,Y,Z respectively, all positive. This follows by tracing its independent uniform external bit. These mixtures preserve each subspace of operators of exact cell support, using the entire system part of each cell as one tensor factor with its identity and traceless subspaces.

Project (9) to a fixed nonempty cell support T. If not all of T are transfer cells, there is no correction. Equality of a vector to an average of unitary images of itself implies all images of positive probability fix the vector, by summing the squared differences. If T contains a transfer cell, varying its four Pauli choices independently forces that vector to vanish. If T consists exclusively of transfer cells, the channel is diagonal in Pauli coordinates and has modulus strictly below one on every nonidentity word. The correction is diagonal in Z, hence so is the solution. We have proved

* K_B commutes with Z on each transfer cell in B.
* When B contains no transfer cells, every proxy pattern of positive limiting probability preserves K_B by conjugation.

The latter assertion holds with exactly the same joint control distribution for all such B.

## 6. Local copies and exclusion of transfer

We recall exactly the consequence of the copy lemma in OutputLayers.md. For conjugation of a physical site's observables, suppose each qubit algebra has an image with patch size and participation at most k. Suppose the first variations (3) are preserved for X_i and for the four A_i B_j with disjoint image patches, A,B in {X,Z}. Then on the whole site the map copies each qubit to the same position in a single input site, with the signs of both axes preserved. This conclusion uses only tracelessness, multiplication, the commuting images of distinct qubit algebras, and the stated first-variation equations. It applies to limits.

For clarity, the coefficient field of the equations is generated by at most 2s 4^k numbers, even if the maps depend on the independent parameters. Thus their rank is <=2s 4^k by transcendence degree. Each row has at most 1+2k+4(2k)^2 nonzero entries. Taking a row basis, only O_k(s) distinct columns can fail to cancel. Apart from O_k(s) pairs, disjointness holds and the coefficient of each prescribed pair variable is one. Cauchy-Schwarz, varying the other axis, and squaring to identity then force the singleton copies on these pairs. A large connected component copies s-O_k(1) positions. For any remaining position use only its comparisons against those copies. The coefficient field now needs only 2·4^k generators, so the same rank argument forces that position to copy too. No step uses the number of qubits stored in the site.

In a limiting good neighborhood a transfer cell e in its interior is impossible. If one existed, put T=U Z_e U* on the physical system. For each physical singleton or pair observable used in the copy lemma, the pullback through U uses at most 2h cells. If these include e the first assertion of Section 5 says that conjugation by Z_e at the intermediate stage preserves its first variation. If not it is unchanged anyway. Thus the physical map T* (·) T satisfies the copy comparisons, with patch bounds <=k. Use this on all sites meeting the support of D_e=U X_e U*. Images of the copied site algebras must have distinct targets because they commute. Extend the partial injection to a permutation of a finite union of sites. Its permutation unitary S implements the same conjugation on the support of D_e, and hence S* D_e S=-D_e. This would conjugate S to -S by D_e, contradicting its strictly positive trace, the number of fixed computational strings. Only bounded neighborhoods were used.

It follows that on any fixed interior region in a good limiting neighborhood, all relevant crossing gates are controlled as above. Fix any pattern of external outcomes there of positive limiting probability. The second assertion of Section 5, applied to each set of at most 2h cells needed for a singleton or a pair, implies preservation of the first variations by the limiting physical map

    tau_omega(O) = (U L_omega U*)* O (U L_omega U*).

Its patch size and participation are <=2h^2=k. By the copy lemma this is a literal site copy on each inspected site. These maps are consistent on overlapping tests, since the same classical outcomes are used.

Here is the conditioning argument for a whole Bell cone. Include in a common finite neighborhood all its needed cells, their external controls, both system cones through U, the sites in the generator tests and all relevant partners. Keep the joint density matrix on all these system wires and the control wires along the convergent subsequence, in addition to every small marginal. This larger density matrix is used only for conditioning. We do not extend the small-patch factorization (7) to it. Let z range over patterns on the union of the bounded control sets, with limiting probabilities p_z. For p_z>0 each restricted pattern on a smaller comparison set has probability at least p_z. Apply the first-variation argument on those smaller sets separately. The resulting conclusion concerns the local map for the restricted pattern, so holds also for the map specified by z.

Because U acts only on system wires, its input-side inverse commutes with projection on any such external outcome. The conditional system density after that inverse is the inverse conjugation of the conditional input density on the needed enlarged cones. The exact limiting controlled representation on the cells of the Bell cone makes the outgoing failure probability a sum over z of p_z times the expectation of the conjugated failure projector in that conditional input. Extra controls outside the cone can be refined freely in this sum. Every summand is nonnegative and the sum vanishes, so each pattern of positive probability has zero failure. The identical argument for input constraints uses their commutation with the control measurement. This reasoning needs no lower bound on any global pattern probability.

Consider an outgoing Bell constraint of color l from i to j=sigma_l i, and denote the copied input sites by p(i),p(j). At the limit this constraint succeeds with probability one. To justify conditioning, take all cells in its backwards cone under the circuit, a fixed finite set. The limiting crossing gates give exactly an average of system transformations on conditional inputs on tracing those external wires, by Section 4. The input constraints on the possible image sites and their partners still succeed with certainty in each positive-probability outcome, since they are system constraints and the measurement is on external wires alone. Hence so does this output constraint. A literal copy of the entire physical site carries the Bell test to the very same decoded positions, since the limiting site encoding is identical at all sites. If the two ports in the image were not paired to each other they would have marginal I/4, giving success 1/4. This uses only the rank-one nature of the actual Bell pairs and is valid for entangled data. Thus necessarily

    p(sigma_l i)=sigma_l p(i).                                          (10)

## 7. One simultaneous permutation

At finite size draw omega as in Section 4. Assign a site i to a site j if every X and Z generator of i is carried by tau_omega within operator norm 1/5 of the corresponding generator at j. This is unique. The partial assignment is injective, since images of distinct sites commute while an X,Z pair at the same qubit has commutator of norm two, and the error in the commutator is at most 4/5. Complete to any permutation p_omega.

In more detail, fix a positive tolerance and a desired probability bound alpha>0 on the local event of nonassignment, excessive generator error or an inconsistent outgoing edge with both ends assigned. There are t_0,kappa>0 such that if 0<t<t_0 and the sum of input and output failures in the specified enlarged root neighborhood is <=kappa t^2, that probability is <=alpha. Otherwise take t and kappa tending to zero, relabel the bounded neighborhoods by a common finite index set and pass to a subsequence with fixed graph, gate support, port and branch data. All gates, canonical frames and the joint densities just described have convergent subsequences by finite-dimensional compactness. One bounded pattern with probability bounded below witnesses the event along a subsequence, contradicting the exact limiting conclusions. This formulation makes the constants uniform in the system size and the unused width.

The expected fraction of unassigned sites tends to zero. The same holds for outgoing edges with an unassigned endpoint or violating (10) on assigned endpoints, and for the expected fraction of assigned sites whose maximum generator error exceeds any fixed positive tolerance. Indeed, if one of these local events had probability bounded away from zero, choose good root neighborhoods with its conditional probability bounded away from zero. There are only finitely many control patterns inside the fixed radius, and all tests before completion depend only on them. Any possible assignment lies in the bounded backwards cone, since a generator outside the cone cannot be within 1/5 of the indicated image. Take a subsequence with a fixed positive-probability pattern realizing the event and pass to the local limits of Sections 5 and 6. The literal copy, zero limiting error and (10) contradict the event. This passage requires no exchange of the growing-system limit with an unbounded number of tests.

Thus (2) gives an expected o(n) moved sites after completion. In particular, for every fixed positive tolerance all but an expected o(n) sites have all generator images within tolerance of the identity action on their original positions.

On the other hand, on each of the >=eta n far cells and for every proxy pattern, some X or Z of its one or two system qubits changes by at least a fixed amount under proxy conjugation. This is compactness and the scalar commutant of the generators, using the uniform distance in Section 4. After conjugating by U this gives a witness on <=h physical qubits with the same norm change. If every physical generator there changed by at most a sufficiently small fixed tolerance, expansion of the witness in <=4^h Paulis and telescoping their products would contradict its change. A site is in the cones of only <=s h such witnesses, by the backwards cones of U and disjoint cells. Thus a positive fraction of sites have large error for every pattern. This contradiction proves (4).

Fix a sufficiently small t in (4). All local auxiliary projectors depend continuously on the common parameters. Perturb t and x_P to rationals, using the explicit completion in Section 2. The total perturbation of either sum in (4) is bounded by n times a quantity tending to zero, uniformly in W. Thus (4) persists with a smaller positive delta. Algebraic independence was used only to obtain the real-parameter bound.

## 8. Exponential compression and conclusion

Take the real binary data family of Wei, Han, Li and Liu as in OutputLayers.md. Write a0 n for its protected support threshold. Choose eta with 4 eta h < a0, then theta with 2^s theta^eta < 1. Apply (4). For a fixed sufficiently small lambda>0, take the protected projection Q to consist of the data low band tensored, in the encoded frame, with the entire band H_aux<=lambda n and with identity on the external wires. It contains the low band of H at small enough constant density. Every operator on <=a0 n system sites, with arbitrary external action, compresses to logical identity times an operator by taking matrix elements on all other factors.

If fewer than eta n cells are far, expand each remaining V_e as a passive unitary plus a norm <=theta error. Products with at most eta n errors touch at most 4 eta n system qubits before U, hence at most 4 eta h n system sites after U. They give the exact logical identity part. The other products have total norm <=2^(sn) theta^(eta n), exponentially small.

In the other case let A=H_aux, B=delta n I-W* H_aux W. We have B<=A by (4). Both have bounded support and bounded total incident norm per wire, with O(n) total term norm, ignoring unused wires. For small fixed y>0,

    ||exp(yB) exp(-yA)|| <= exp(C n y^2).

Indeed exp(tB) A exp(-tB)-A has norm O(nt) at small t. The j-fold commutator has norm <=C1 n C2^j j! since at each step only terms meeting a union of O(j+1) sites contribute, with total incident norm O(j+1). The left generator B-exp(tB) A exp(-tB) has Hermitian part bounded above by O(nt) I. Integrate the squared norm derivative. Consequently

    ||1_{B>=(delta-lambda)n} 1_{A<=lambda n}||
        <= exp[-y(delta-2lambda)n+C n y^2].

Choose lambda<delta/4 and y small. This bounds ||Q W Q|| by exp(-Omega(n)) without a commutativity assumption across the two sums. In particular no independence of the external controls at distinct sites was used.

These two cases give (1) after pulling Q back through the terminal matching and U. The size N=s n has constant s for fixed d. Exponential.md now gives the claimed measurement and mean bounds. Empty intermediate sequence gives the sharpened mean bound by bounded support of each pulled-back energy term. The three-wire swap obstruction in LastLayer.md remains a limitation for several unrestricted full-width layers.
