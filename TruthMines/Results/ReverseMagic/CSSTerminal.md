# Full terminal gates on an edge-disjoint bipartite XX,ZZ family

Paper theorem, 26 December 2026. Use the real system from Combined.md and CleanDepth.md, the local square construction of CSSConstruction.md, and the probability estimate of Exponential.md. We only use real inputs here. There is no claim of QMA hardness.

## 1. Statement in unweighted two-body units

For any preassigned nonnegative integer d, there are rational 0<a<b<min(3a/2,1/4+a/2), positive c,B,beta, and an unbounded family of **field-free, unweighted, bounded-occurrence two-body pure XX and ZZ costs** on a common bipartition of N qubits. The two colors have disjoint endpoint pairs. Repeated clauses of the same color, including opposite signs, are permitted. The Hamiltonian is the average of Theta(N) costs (I-P_e)/2 with signed P_e. Its ground energy is at most a.

Prepare from zeros on any finite width, using arbitrary depth D of disjoint one- and two-qubit gates followed by a global Clifford and a sequence of interleaved Clifford and rotation stages of transported binary dimension at most beta N. The probability of measuring cost at most b is at most

    B exp[-c N / ((1+D) 2^(6D))]                                        (1)

for each of these two terminal options on the same family.

* Apply an arbitrary disjoint one- and two-qubit layer on the full width and discard freely. A whole layer may couple each physical output to an entangled external partner.
* Discard freely down to the N physical simulator qubits, then apply arbitrary depth at most d on all of them. These layers may mix all data, mediator and reference bits. More generally allow any number of additional wires in this terminal circuit if they are returned to zero. In the latter case (1) even holds for the joint event of low energy and at most a sufficiently small positive constant times N failures to return, on these additional wires.

A sufficiently small positive density above the completeness bound therefore needs initial depth at least (log2 N-log2 log2 N)/6-O(1), or (log2 N)/6-O(1) without the rotation sequence. Here for the version with a joint return test, require clean return or sufficiently small mean return error too. The two options are alternatives. Simultaneous unrestricted matching and further arbitrary simulator-output depth are not proved. Section 6 gives a two-layer counterexample to a direct compression proof of that extension.

## 2. Keep a number penalty at every square

Write n for the number of physical output qubits of the real target H_* of Combined.md and CleanDepth.md, before the simulator is built. In this note the target energy is extensive. Take epsilon>0 small enough for both of those results, including the approximate return test. Let zeta>0 be much smaller than epsilon. All simulation constants are fixed independently of n.

For one square write G=L^2 D |1><1| - L B X, D>=I, [D,B]=0, F=B^2/D, R=B/D and V=(-R,L I) as in CSSConstruction.md. The equality G+F I=V* D V+F |1><1| implies, for each fixed positive prefactor alpha and L^2>=2/alpha,

    alpha(G+F I) >= |1><1| - (2 ||R||^2/L^2) I.                         (2)

In fact for a pair (u,v) one has L^2 ||v||^2 <= 2||-Ru+Lv||^2 + 2||R||^2 ||u||^2. This proves (2) on the full space, also in the exchanged mediator frame.

Apply the three rounds successively, with the scale of each new round chosen after the older rounds. Telescope the operator inequalities by substituting each simulated sum for its predecessor. The old number penalties stay on the lower-bound side, tensored by identity, whether or not the corresponding fields are themselves simulated in later rounds. All coefficients come from fixed finite rational lists within each round, since one may keep the bounded list of monomials per original projector without collecting cancellations. The positive prefactors of a round and its number of gadgets per target qubit are fixed before choosing that round's L. Thus we can pay total error at most zeta n in (2) and also at most zeta n in the completeness direction of CSSConstruction.md.

After the three rounds, in extensive target units including all scalar adjustments, the fieldful Hamiltonian A obeys

    A >= H_* + G_med - zeta n I,       lambda_min(A) <= zeta n,           (3)

where G_med counts excited mediator bits in their respective longitudinal frames. Each mediator is counted once. There are no additional gadget wires. Rationality of the target holds because the proof uses the real ternary family and rational parameters in the site construction. The variable d does not grow with n.

## 3. The four global frames

Use distinct bipartite ferromagnetic reference expanders for X and Z. Each reference qubit is used only in its prescribed basis. One opposite-side port per field suffices. Distribute ports on the two sides and choose sizes linear in n with enough spare capacity. In a joint reference sector r, let g record the two majority signs with fixed tie-breaking, and let k_r count the total minority bits. A product F_g of uniform flips in conjugate bases on all nonreference wires corrects both majorities. Internal pairs are invariant and there are at most four frames, up to phase.

Minority field ports change the sum by at most C k_r I in norm, for a fixed C in extensive target units. The ferromagnetic penalties can be chosen so the expansion bound pays at least (C+1) k_r. Write A_r for the resulting extensive sum including scalar adjustments on this sector. We have

    A_r >= F_g* (H_* + G_med) F_g + k_r I - zeta n I.                    (4)

The all-aligned sector still attains energy <=zeta n. On the full space put

    B_g = F_g* (H_* + G_med) F_g + G_ref,g,

where G_ref,g counts disagreements with the two fixed signs g in the designated reference bases. On the r sector with majorities g it equals the first two terms in (4). We impose no global majority operation on the preparation circuit.

## 4. Spectral transfer and circuit quantifiers

Choose zeta<epsilon/16. For each r, apply the short imaginary-time estimate of Combined.md Section 8 to A_r and B_g restricted to r. The local norm, degree and total term bounds O(n) are uniform, including the k_r scalar. Write A_all for the full adjusted simulator. With P=1[A_all<=epsilon n/2], Q_g=1[B_g<=epsilon n] and D_g the projection onto reference sectors of majorities g,

    ||(I-Q_g) P D_g|| <= exp(-gamma n)                                   (5)

for some gamma>0. This is a direct sum over orthogonal sectors, so their exponential number costs no factor. One need not commute the two different Hamiltonians. Indeed on each sector the product of exponentials has norm <=exp((zeta y+C' y^2)n) by (4) at small y>0, while inserting the two spectral cuts gains exp(-epsilon y n/2). Both spectral projections commute with D_g.

For a prepared vector psi, use the adjoint of (5) to get

    ||P psi||^2 <= sum_g ( ||Q_g psi|| + exp(-gamma n) )^2.              (6)

This pays for four frames only. In the first terminal option relax Q_g to the low target band on the n data outputs, conjugated by the data part of F_g. The other qubits are freely discarded. The product flips are absorbed into the final matching by left multiplication on its affected gates, adding singleton gates on unmatched outputs. The first option now follows from the unrestricted-discard matching theorem. One may also use up to d further layers on the n target outputs alone by the combined theorem, or arbitrary unitaries on wires disjoint from those n outputs after the matching, if desired.

For the second option Q_g imposes both low target energy and a bound epsilon n on the total number of incorrectly prepared simulator auxiliaries. In the frame g these are local product tests on every mediator and reference bit. In applying CleanDepth.md to the n data outputs we can relax to just the required subset E, since the missing tests are nonnegative commuting summands. The global flips on the data outputs can be incorporated into the last layer, permitting terminal depth at most max(1,d). The other frame corrections are absorbed into the local measurement bases. Wires already discarded before this stage are idle and outside E. With additional terminal scratch wires include their return test, decreasing the simulator threshold to, for example, epsilon n/4 and using the intermediate cut epsilon n/2 in (5). Require at most epsilon n/2 scratch failures. All these tests commute with the system energy measurement. Apply the joint estimate of CleanDepth.md. This argument does not assume product inputs to the terminal circuit.

The constants of the target can be fixed with d replaced by max(d,1) in advance. Only fixed factors in exponents and thresholds change since N=Theta(n). For the mean bound with an empty intermediate sequence one can reason directly from (4). Use the following unconditional form of the estimate. The proof for an empty intermediate sequence in Exponential.md uses the threshold u=A h. Every deleted Pauli coefficient is <=exp(-A), so the change in mean of the normalized simulator sum, including any relevant O(n) scratch tests, is arbitrarily small. Use one common subspace twirl for the O(n)-wire backward cone of all simulator outputs and the union of the finitely many scratch subsets E. On the twirled preparation, apply (5)-(6) and the vacuum proof for the twirled probability directly to each target projection at u=A h. Only the moment bound mu<=16 u m for the common retained label space is used at this last step. The proof of the vacuum bound works on the enlarged O(n) register for every projection with the compressed-Pauli hypothesis, tensored by identity on its unused factors. Thus its exponential parameter is n/L^6, with no J cost and no need to transfer individual conditional means. A sufficiently small original mean would instead give constant twirled probability by Markov applied after shifting the adjusted sum by zeta n I. This proves the no-log mean conclusion.

## 5. Fixing units without unconstrained padding wires

Clear denominators once and implement signed two-body interactions with parallel unit clauses. Take a common integer scale M>0 so the raw unnormalized clause sum is M A_all + h_n I with integer h_n of magnitude O(n). Pick an integer C with C n>=h_n and positive C. Add C n-h_n opposite-sign pairs of clauses on existing reference edges. They sum to that many identities. Choose an integer C' so the final number C'n is larger than this new count for every n and so (C+M epsilon/4)/C'<1/2. Fill the remainder with additional satisfiable ferromagnetic clauses on the same reference expanders. They vanish on the aligned completeness sector and only strengthen (4). These additions can be spread with bounded multiplicity over Theta(n) existing edges, preserving bounded occurrence and the common bipartition. They introduce no new wires. Reuse A_all for the adjusted sum including this nonnegative padding.

Choose rational constants zeta and epsilon small enough with zeta<epsilon/16, and enlarge C if needed so C>M epsilon. Take

    a=(C+M epsilon/8)/C',       b=(C+M epsilon/4)/C'.

Then a<b<1/2 and b<3a/2, b<1/4+a/2 after enlarging C' if necessary. Completeness follows from the aligned sector. The event of energy <=b lies at the smaller cut used above. Mean energy <= (a+b)/2 forces a positive probability of this event by (4) and the lower bound -zeta n, and likewise on the common twirl after choosing A large. This gives the claimed mean thresholds. No spectral gap amplification or decision hardness follows.

## 6. An obstruction to combining the two options

A pairwise exchange can already occur in the compressed-Pauli method with two full-width layers, even if the last layer uses only the system and clean auxiliary outputs. Put F=SWAP times CZ. It is a traceless Hermitian involution on two qubits, so a conjugate of a one-qubit Z by a two-qubit unitary. Encode |x> as |x,x> using a zero auxiliary and a CNOT. On two such repetition pairs the product of two parallel F gates, pairing corresponding coordinates, exchanges the encoded qubits exactly since the phase (-1)^(xy) occurs twice. A CNOT on the first pair at the end returns its second bit to zero.

In detail let U be CNOT on the system and its clean auxiliary only. Let V be the product of these two F gates with an external repetition pair. The depth-two terminal circuit consists of a matching diagonalizing the F factors in the required direction and then U. Its conjugated Pauli is U V U*. On |x,0> |y,y> it produces |y,0> |x,x>. Repeating across all sites permits a discarded copy of the code and gives norm-one compression, with distance at least 1/2 from every logical identity tensor an operator by testing distinct logical inputs. This is an obstruction to one proof, not a preparation, and it respects the approximate return test on the clean auxiliary subset. The freely discarded repetition pairs are outside that subset.
