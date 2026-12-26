# Arbitrary fixed-depth gates on the entire output after the Clifford

Paper theorem, 2026-12-26. This uses the unrestricted-width estimate in Exponential.md. The new step is to keep its Pauli dichotomy after **all** output-only circuits of any prescribed fixed depth. Identity and contraction here are assertions on compressed operators, not only on diagonal expectations.

## Quantifiers and scope

For every fixed integer d>=0 there is a family of real rational frustration-free commuting-projector Hamiltonians of bounded degree and bounded locality, with N=s n binary qubits for a fixed s depending on d. For constants epsilon,beta,c>0 and C>=1 depending on the family, the probability of measuring energy <=epsilon n on any output of the following form is at most

    C exp(-c n/(2^(6D) (1+D))).

The preparation uses zeros on any finite width, arbitrary two-qubit depth D, an unrestricted global Clifford, any number of additional Pauli rotations interspersed with Cliffords with transported binary span dimension <=beta n, arbitrary discard down to the N system wires, and then **arbitrary two-qubit depth d on those N wires**. All matchings and gates in the last d layers may depend on the instance. No term in the angle or axis budget is charged for these final d layers. The same uniform probability bound holds for classical mixtures. Sufficiently small constant energy density therefore requires D >= (log2 n - log2 log2 n)/6 - O(1).

In particular the empty rotation sequence allows shallow, Clifford, shallow preparations, including an unrestricted discarded register at the intermediate cut. This is a quantified extension in the direction of Parham, arXiv:2504.19966, Open Problem 4. It is important that d is specified before the family is chosen. The last d layers do not interact with discarded or fresh ancillary wires. This theorem does not rule out the unrestricted second level of the hierarchy. Constants and locality can deteriorate very rapidly with d.

## Local marginals with independent first variations

Set h=2^d and k=h^2. Choose a sufficiently large constant s congruent to 2 modulo 4. A site is an ordered list of s qubits and carries one data qubit. There is a real rational isometry J0 from a qubit to a site for which every nonidentity Pauli on at most 2k+4 positions has zero compression. Indeed choose a random nested pair of binary linear codes C0 inside C1 of dimensions s/2-1,s/2. The union bound over the O(s^(2k+4)) nonzero words of bounded weight excludes them from both C1 and the dual of C0 with positive probability for large s. Use the two uniform coset vectors of C0 in C1. Nonzero X displacement of small weight separates the supports, and a nonzero small Z label sums to zero on either coset. The common normalization is rational since dim C0 is even.

Take a list of distinct Pauli words P consisting of X_i and all A_i B_j for 1<=i<j<=s and A,B in {X,Z}. Use real parameters x_P, set F=sum_P x_P P and v=sum_P x_P^2. With t small define

    J_t = ((1-t^2 v) I + 2t F) J0 / (1+t^2 v).

This is an isometry since J0* F J0=0 and J0* F^2 J0=v I. For every Pauli O supported on at most 2k positions the compression J_t* O J_t is scalar, obtained by taking the normalized trace of the conjugated expression before compression by J0. This follows termwise by the 2k+4 property. The scalar equals

    normalized_trace(O) + 4t sum_P x_P normalized_trace(P O) + O(t^2).

On any number of valid sites, in any entangled state of the data and external wires, this specifies the full marginal of any set of <=2k physical qubits. It is the product over sites of the respective marginals, because all the local compressions are scalar. In the first variation of any observable only singletons and pairs within one site contribute. The same parameter list is used at every site. In particular, qubit types are positions 1,...,s, repeated on all sites.

## A rigidity lemma for local maps

For a Hermitian unitary W obtained as U P U* with U of depth <=d on the system and P a Pauli, write tau(O)=W* O W. Each one-qubit algebra maps to a set of at most k qubits, with each physical input belonging to at most k such sets, by ordinary cones. The following argument also works for limits of such local maps on any fixed collection of outputs. The images of X and Z are Hermitian traceless unitaries, anticommute at the same output and commute at different outputs.

Consider one whole output site, with image supports R_i for its s positions. Assume that for each singleton X_i and each A_i B_j with R_i,R_j disjoint the first variation of the expectation agrees with that of its image under tau. The comparison uses valid input and output marginals and the same parameter list. The first variation here holds the map fixed. Take all x_P algebraically independent over the rationals for now.

**Claim.** For sufficiently large s depending only on k, tau on the entire site is the verbatim copy of its qubit algebras onto a single input site, preserving each position and Pauli sign.

Expand tau(A_i) in the Hermitian Pauli basis of R_i, with real coefficients. All images of X_i,Z_i together use at most M=2s 4^k real coefficients. The linear comparison equations on x have coefficients in the field generated by these M numbers. Their rank is at most M. Indeed, at rank q one can solve for q coordinates of x using all the others and these M coefficients, contradicting algebraic independence if q>M. Each row has at most B=1+2k+4(2k)^2 nonzero entries, since it sees only a set of <=2k qubits and its prescribed coordinate on the output. Consequently at most BM columns are nonzero anywhere, by taking a basis of rows. This argument allows the maps themselves to depend on x.

For disjoint R_i,R_j call the pair good if in all four comparisons the coefficient of its prescribed coordinate x_(A_i B_j) agrees exactly on both sides. Every other disjoint pair accounts for its own distinct nonzero column. At most s k^2 more pairs intersect. The number of pairs that are not good, including intersecting pairs, is therefore at most C_k s for C_k=2B 4^k+k^2.

For a good pair, the coefficient of x_(A_i B_j) on the image side, after cancelling the common 4, must be one. Both images are traceless and the two supports are disjoint. Hence only their one-qubit coefficients can contribute. Explicitly the coefficient is the sum over input sites z of

    [tau(A_i)]_(z,i,A) [tau(B_j)]_(z,j,B)
    + [tau(A_i)]_(z,j,B) [tau(B_j)]_(z,i,A),

where brackets are normalized Pauli coefficients. Each full coefficient vector has squared norm one. Equality in Cauchy-Schwarz forces tau(A_i) to use only singletons (z,i,A) or (z,j,B). Varying B leaves only (z,i,A). Since these commute on different sites, squaring the sum to identity forces at most one nonzero coefficient, equal to +1 or -1. The same holds for tau(B_j). All four equalities now require the same input site and the same sign for the two axes of both endpoints. The singleton X equation excludes minus since x_(X_i) is nonzero. Thus each good edge forces exact copying.

There is a vertex of good degree at least s-1-2C_k. Its connected component therefore copies at least s-2C_k positions to one input site z. For any remaining position i, consider just its comparisons with copied positions j having R_j disjoint from R_i. There are at least s-2C_k-k^2 such j. These equations have coefficient field generated by at most 2 4^k numbers, since the other images are now exact. Unless tau(A_i) is exactly A at (z,i) for both axes, one fixed A has coefficient there different from one. For each of these j choose B=X. The prescribed coordinate coefficient on the image side is exactly this same deficient coefficient, so there are at least s-2C_k-k^2 distinct nonzero columns. Choose s so this exceeds 2B 4^k. The preceding rank argument gives a contradiction. This proves the claim.

## Why a nontrivial Pauli forces local rejection

For each nonidentity position l of P, choose an anticommuting single-qubit Pauli there and conjugate it by U to obtain a unitary D_l on a set A_l of <=h qubits. Then tau(D_l)=-D_l. Take T_l to be all whole sites meeting A_l. Let N_l contain T_l and all sites meeting any R_i for output qubits of T_l. Write Pi_S for the projection requiring J_t validity at all sites in S.

For suitable fixed rational x,t and some zeta>0 independent of n,U,P,l, we have

    || Pi_(T_l) W Pi_(N_l) ||^2 <= 1-zeta.                      (1)

To prove this first use the algebraically independent x above. Suppose along a sequence t going to zero the supremum over all instances of the left side is one for each t. Pick input vectors valid on N_l with failure probability o(t^2). Then each comparison of singleton or disjoint-pair expectations on any output site in T_l differs by o(t) from its prescribed value, by normalizing the successful projection (trace distance at most twice the square root of failure). The required input observables are supported on valid sites. Both zeroth-order terms vanish identically: singleton images are traceless and disjoint-pair images factor into traceless operators. The first-order expansion is uniform in the maps on these bounded supports. No differentiability of the maps is required.

There are only finitely many support and type patterns up to relabeling sites: |T_l|<=h and |N_l|<=h(1+s k). Pass to a subsequence with fixed pattern and converging local images and D_l. Dividing by 4t and taking the limit gives exactly the comparisons in the claim. Every site in T_l must copy onto an input site. The copies are injective, since coincident images of distinct output qubit algebras would violate commutation. In particular the action on A_l extends to a permutation of a finite set of qubits, by completing the injection on the union of its domain and image. Its permutation unitary S satisfies S* D_l S=-D_l in the limit, since tau is multiplicative and the limiting D_l is still unitary. This is impossible. Conjugation by D_l would send S to -S, whereas the trace of a qubit permutation is the positive number of fixed binary strings.

Thus a sufficiently small nonzero t works. Inequality (1) persists with smaller zeta under a small perturbation of x,t since both projections have bounded support, uniformly in W. We may choose rational parameters, yielding a real rational J. This existence argument can also be made into finite search. For each of the finitely many local patterns, impose the polynomial relations on the images (Hermitian traceless involutions, Pauli relations, disjoint-site commutations), the unitary D_l relation and the exact marginal comparisons using J. The same compactness proof rules out all such solutions for small t. In testing patterns include commutations between every pair of distinct qubit algebras and require the prescribed cone incidence bounds. The sets are compact and real algebraic in bounded matrix entries, so testing emptiness for rational parameters by real quantifier elimination terminates. No efficiency in d is needed.

## From a local failure to the exponential dichotomy

Use the real binary Hamiltonian of Wei, Han, Li and Liu, arXiv:2609.40220v1 Eq. (134), Corollary 18 and Theorem 19. In extensive units on n binary data qubits its low spectral band of energy <=b0 n has a protected logical factor of dimension at least two for all operators supported on <=a0 n data qubits, for fixed a0,b0>0. The input terms are real rational commuting projections. Choose a real rational orthogonal completion E of J with J|x>=E|x,0...0>. This can be done by rational Householder reflections taking the two standard vectors to the two rational orthonormal columns successively. Add one penalty per site for any nonzero pin among the s-1 pins. Conjugate the data and pin sum by E sitewise. This preserves commutativity, rationality and frustration freeness with fixed locality and degree for fixed d. Let Q project onto the encoded tensor product of the data band and the space with at most floor(lambda n) defective pin sites. This includes the whole sufficiently low spectral band for any fixed lambda>0. Compression of every operator supported on <=a0 n sites is identity on the logical factor tensored with some operator, by taking pin matrix elements.

For system Paulis P of weight <=a0 n/h, W=U P U* has support on at most a0 n sites. For higher weight there are at least a0 n/h witnesses D_l. Both the size of N_l and the number of l using any fixed site are bounded in terms of h,k,s. Indeed each qubit is in at most h forward cones A_l, and each R_i has size and participation at most k. For a given site, the direct contribution is <=s h, and inclusion via R_i adds at most s k times s h. Greedy selection yields at least c1 n pairwise disjoint N_l for some c1>0.

Split the low pin space into sectors by the set of defective sites. For any pair of sectors, take at most 2 lambda n witnesses out of the disjoint selection whose neighborhoods meet either defect set. On each remaining neighborhood the input and output validity projections of (1) are required. The positive operators

    Pi_(N_l) W* Pi_(T_l) W Pi_(N_l)

are supported on the pairwise disjoint N_l, and their product equals the analogous expression for the unions. Each has norm at most 1-zeta. Thus the block between these two sectors has norm at most (1-zeta)^((c1-2 lambda)n/2), even after dropping all data restrictions. Summing the blocks costs at most exp(2 n H(lambda)), with binary entropy in nats. Choose fixed lambda small enough. Then ||Q W Q||<=exp(-gamma n) for some gamma>0 uniformly in U and all remaining P.

Equivalently U* Q U has the Pauli dichotomy of Exponential.md with the same constants for every depth-d U. Apply that theorem to the pre-U state. The conversion between 1+log L and 1+D is by a fixed factor. A sufficiently low mean energy forces constant probability in the spectral band by Markov. The same family also inherits the ordinary forward lower bound from the cited binary family by constant-depth site decoding.

The two-body reduction with ancillary gadgets is not invoked in this proof. Its discarded wires are harmless in the reverse-only bound of Exponential.md. An argument that moved an arbitrary final U through that decoding would need to address extra interactions with the discarded wires.
