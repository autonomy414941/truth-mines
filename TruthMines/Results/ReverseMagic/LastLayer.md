# One full final two-qubit layer including arbitrary entangled workspace

Paper theorem. In OutputLayers.md replace the last system-only circuit by **one arbitrary layer of disjoint two-qubit gates on the full width, before discard**. The statement and exponential probability bound still hold, for an appropriate real rational family. This uses no clean-ancilla assumption. The single layer may couple every single output wire to a different wire that is subsequently discarded. The family can simultaneously satisfy the system-only result for a preassigned d. This does not allow two or more arbitrary final layers on the full width.

## Choice of local marginals

Use the same site construction with s large, starting with zero compression of all nonidentity Paulis up to weight max(2k,4)+8. Allow arbitrary small real perturbations using every real symmetric nonidentity Pauli of weight at most four (even number of Y letters). In the formula for J in OutputLayers.md absorb t into the coefficients; F is now the resulting real linear combination and v is the sum of squared coefficients. The isometry formula is ((1-v) I+2F) J0/(1+v). On up to max(2k,4) qubits the local compressions remain exactly scalar. This also means that the marginals are product with **any external register**, even if that register is entangled with the encoded data. Test against an arbitrary operator on the register to see this.

Write rho_E for the prescribed physical marginal on positions E of one site. Require all marginals on up to four positions to have full rank, and all one-qubit marginals to have simple spectrum. For any two disjoint sets E,F of one or two positions each require

    rho_E,   D_E(F)=Tr_F[ rho_(E union F) (I tensor rho_F) ]

to have only scalar common commutant. In particular for one position the two positive definite matrices do not commute.

Here is a justification that these simultaneous conditions can be imposed. The Jacobian at zero of all real Pauli expectations of weights 1 to 4 with respect to the corresponding coefficients is four times identity. All odd-Y expectations vanish. The image thus contains an open neighborhood of the maximally mixed data in the space of consistent real marginals, parametrized by these Pauli coordinates. Each commutant condition is nonvanishing of a minor of the two-commutator map at maximal rank modulo scalars. It is feasible individually arbitrarily close to the center. On E,F take positive diagonal density matrices A,B close to uniform with distinct entries. Perturb A tensor B by a sufficiently small multiple of M tensor N, with M real symmetric having zero diagonal and all off-diagonal entries nonzero, N traceless diagonal with Tr(BN) nonzero. The marginals are unchanged and D_E(F) has all off-diagonal entries nonzero in the eigenbasis of A. This witnesses the required minor. Extend to the remaining positions by tensoring maximally mixed states. The finitely many nonzero polynomial conditions (after clearing positive denominators) therefore hold on a dense open set of parameters. Positivity holds near the origin. Take rational parameters there. This can also preserve (1) of OutputLayers.md, an open condition obtained at an arbitrarily small parameter value.

We use cells consisting of one final system qubit with one external partner, two system qubits, or one system qubit alone. Ignore gates entirely outside the system. Conjugating a Pauli by this layer gives a tensor product W of cell operators W_e. Each W_e is either the identity or a traceless Hermitian unitary. A cell is called passive if it is identity on its system part tensored with an arbitrary unitary on its external part, allowing scalar phases.

## A two-qubit algebra fact

Let W_e be a traceless Hermitian unitary on a system qubit and an external qubit. Suppose it intertwines two pairs of positive tensor products

    W_e (A_i tensor B_i) W_e* = A_i tensor B_i',       i=1,2,

where A_1,A_2 are positive definite and do not commute. The B_i are positive definite on the same nonzero support, and similarly B_i' on another common support, with zero extensions. Then W_e is passive.

For support of rank one, W_e maps the two-dimensional input support to the output one. Its induced system unitary must commute with both A_i by taking traces to cancel the scalar factors. It is scalar. In a basis starting with the input external vector the block first column is (a I,b I) with a real. Hermiticity fixes the first row. If b is nonzero unitarity forces the other diagonal block to be -a I. If b=0, then a=+1 or -1 and trace zero forces the same conclusion.

For full support take logarithms, remove scalar parts, and identify traceless Hermitian two-by-two matrices with real vectors using the three Paulis. Thus W_e intertwines the two sums

    a_i . sigma tensor I + I tensor b_i . sigma
    a_i . sigma tensor I + I tensor b_i' . sigma .

The a_i are linearly independent since the A_i do not commute. Here lowercase b_i are vectors from logarithms. Taking traces of squares for arbitrary real linear combinations shows that the b and b' pairs have the same Gram matrix. If the a and b Gram matrices differ, an open set of combinations has |a| different from |b|. For each such combination the spectrum of the sum determines its first summand by functional calculus: at the eigenvalues plus or minus |a| plus or minus |b| the sign of the first contribution is unambiguous. This includes b=0. Hence W_e commutes with two independent first summands, giving passivity.

In the remaining case a,b,b' all have the same Gram matrix. Two independent vectors can be mapped to either other pair by rotations, implemented by single-qubit unitaries. Changing the external input and output bases separately, the intertwiner commutes with both collective spin components and therefore with all three by commutation. Such an operator is a linear combination of identity and swap: the symmetric triplet and antisymmetric singlet are inequivalent irreducibles (equivalently diagonalize collective Z and use the collective raising and lowering matrices). Thus

    W_e = (I tensor V) (a I + b Swap) (I tensor Z)

with V,Z unitaries and complex scalars a,b. If b is nonzero, Hermiticity of the two off-diagonal system blocks gives

    b V |1><0| Z = conjugate(b) Z* |1><0| V*,

and the transposed-index analogue. These force Z V diagonal. Comparing the difference of the two diagonal system blocks gives b V diag(1,-1) Z Hermitian. In detail, for Z V=diag(z0,z1) the off-diagonal condition is b z0=conjugate(b z1) and the diagonal difference makes both b z0 and b z1 real. Thus Z V is scalar. Up to conjugation and phase W_e is a combination of I and Swap. A Hermitian unitary there has equal eigenvalue on the symmetric triplet, so its trace cannot be zero. Therefore b=0, proving the fact.

## Why local success forces passivity

Take a system cell e. For each position in it consider also all cells f meeting its site, and demand input and output validity on every site containing a system qubit of these cells. Only a bounded number of sites is involved. Suppose that a unit vector on this locally valid input is mapped to a locally valid output. On any one or two of the cells before and after W the reduced state factors as the prescribed system marginal times an external state, since the system part has at most four qubits. W acts separately on cells.

In addition to the marginal itself use the operation on a joint density matrix R of cells e,f

    D_e(f)=Tr_f[ R (I tensor R_f) ].

This transforms by conjugation by W_e alone. On tensor products of the system and external states it factors into their corresponding D matrices. Each external D is positive definite on the support of the external marginal of e and zero elsewhere. Indeed on the support of R_f its restriction has a strictly positive least eigenvalue, so the partial trace is bounded below by that eigenvalue times R_e and above by its largest eigenvalue times R_e. With no external wire this factor is just a positive scalar. The system factors are the same for input and output. Marginals from different sites simply multiply, and irrelevant factors from other sites contribute positive scalars.

* If e has one system qubit and an external partner, choose f containing a different position of its site. The system factors for the marginal and D are the two noncommuting matrices above, up to positive scalars. Apply the two-qubit fact. A singleton with no partner is even simpler: its unitary commutes with both matrices.
* If both qubits of e are in one site, choose f containing another position there. W_e commutes with both system factors, since scalar multipliers cancel by traces. The common commutant condition forces a scalar.
* If e joins sites at positions i and j of different types, W_e commutes with rho_i tensor rho_j. We choose the one-qubit marginal spectra at different positions to be distinct, an additional generic condition by the same argument. The product has simple spectrum, so W_e is diagonal in its product basis. Taking f meeting another position on the first site gives D with a nonzero off-diagonal entry on the first qubit and strictly positive diagonal entries on the second. Therefore the diagonal entries of W_e agree along the first coordinate. A second comparison on the other site forces agreement along the other coordinate.
* If the positions in different sites have the same type, the product spectrum has just one double eigenvalue. The vectors 00 and 11 in the common eigenbasis are eigenvectors of W_e. If another cell f also meets both sites then its D has a nonzero 00-to-11 entry and nonzero entries from 00 to the middle two-dimensional space. Thus the two extreme eigenvalues of W_e coincide and that eigenvalue has multiplicity at least three. This contradicts the traceless Hermitian unitary condition for a nonidentity cell. If no f meets both sites, use a comparison on the first site to force 10 to have the eigenvalue of 00 and 01 that of 11; the other site forces the complementary equalities. Again W_e is scalar.

Thus every cell e exhibiting perfect local success is passive. These conclusions allow completely arbitrary entanglement of the external qubits with one another.

## Uniform error and the probability bound

Restrict attention to the B0 register of system qubits and their external partners, at most 2 s n qubits. Let Q be the protected site projection of OutputLayers.md, extended by identity on these partners. For fixed small theta>0, a cell at operator distance >=theta from the passive set gives a uniform local failure bound as in (1) of OutputLayers.md. Indeed take T_e to be all the sites just compared, and N_e to include T_e, the sites of all gate partners of their physical wires, and all external partners needed to pull back the test. Require validity only on the system sites; include the external partners in support accounting. Norm one for the product of the output validity test, W and the input test would give the forbidden simultaneous success. The finite list of patterns and compact unitary sets give uniform strict loss. These sets have bounded size and participation even at unlimited ambient width, since each system qubit has only one partner.

Take a fixed small eta>0 with 4 eta<a0 in the notation of OutputLayers.md. If at least eta n cells have distance >=theta from passive, the disjoint-neighborhood and defect-sector argument there gives ||Q W Q||<=exp(-gamma n), choosing the allowed defect density sufficiently small after theta. Otherwise keep those exceptional cells intact. Expand every other cell as a passive unitary plus an operator of norm <=theta. Terms with at most eta n error factors touch at most 4 eta n system sites, irrespective of how many external wires occur. They have exact identity action on the logical factor after compression, by expansion in matrix units on the partners. The total norm of all remaining terms is bounded by

    2^(s n) theta^(eta n),

exponentially small for a sufficiently small fixed theta. This choice does not depend on the eventual defect density.

Thus, for the final layer U, the projection U* Q U has the following uniform property. Every compressed B0 Pauli is identity on the logical factor tensored with some operator, plus an error of norm <=exp(-gamma' n). This suffices in Exponential.md: the identity part cancels exactly, and the weighted positive-product estimate applies to the remaining operator with precisely the same bound. More explicitly one sandwiches by the sqrt(B_I) on the discarded register, which leaves the logical factor untouched; the discarded coefficient between these square roots is a contraction.

Move the earlier Clifford and rotation tail to normal form relative to B0. The Clifford compressing its discarded coordinates acts only outside B0. The B0 size is linear, and the passive additional coordinates are left inside the twirl. Exponential.md now gives the stated result, including arbitrary discard after the last layer. Taking U to be identity, or acting only on output wires, is allowed. For the simultaneous system-only depth d conclusion use the encoding parameters that also retain (1) of OutputLayers.md.

## A 70-qubit site suffices for the full-width final layer alone

For this application only, the compressed marginals need at most four qubits. Use s=70 and the binary coset construction of OutputLayers.md with distance through weight eight. The exact union bound is

    (sum_{i=1}^8 binom(70,i)) (2^35 + 2^36 - 2) / (2^70-1) < 0.942.

The uniform cosets of dimension 34 have rational normalization. In the formula for J_t take only a two-body perturbation

    F = sum_{i=1}^70 100 i Z_i + sum_{i != j} X_i Z_j.

Equivalently exchange X and Z on every physical qubit. This is a real isometry for rational t and the compressed marginals through size four are exactly scalar. Here is why all the needed strict conditions hold simultaneously for sufficiently small positive t.

For disjoint position sets E,G of sizes one or two let F_E,F_G be the restrictions retaining words entirely inside each set, and d_E=2^|E|, d_G=2^|G|. Expanding the marginal,

    d_E rho_E = I + 4t F_E + O(t^2).
    d_E d_G (D_E(G) - rho_E/d_G) =
       16 t^2 (tr_norm(F_G^2) I + (sum_{j in G} 100 j) sum_{i in E} X_i) + O(t^3).

The second line is the normalized G trace of the first-order joint perturbation times the first-order G perturbation. The second-order G correction alone has zero trace, and the term with a uniform G marginal is subtracted exactly. Here tr_norm means normalized trace. The one-qubit eigenvalues are distinct and separate different position types at first order. For two positions F_E is diagonal with gaps >=200 before adding an operator of norm at most two. Each normalized eigenvector after adding it can be phased to be within 0.02 in Euclidean norm of the corresponding computational vector: project the eigenvalue equation onto the complementary coordinates, using separation at least 198. Thus in this eigenbasis sum_{i in E} X_i retains a nonzero entry on every edge of the binary cube, since the matrix norm is at most two and the change per entry is at most 0.08. The same assertion is immediate on one position. The eigenbasis of rho_E converges to this basis as t tends to zero from above. Hence D_E(G) connects the entire simple eigenbasis of rho_E for all sufficiently small t. This proves the commutant condition. Full rank follows from closeness to uniform. There are finitely many choices, so a single rational t suffices.

## A precise obstruction to arbitrary additional full-width layers

On three wires a,b,c, let B be a Bell-basis change mapping 11 to the antisymmetric singlet on a,b and the other three basis vectors to the symmetric triplet. Let T be Toffoli controlled by a,b targeting c. Then

    (B T) Z_c (B T)* = Swap_(a,b) Z_c.

Indeed T Z_c T*=CZ_(a,b) Z_c and B CZ B*=Swap. A three-qubit unitary of this form has a fixed finite synthesis into two-qubit gates. Apply it in parallel with a the system, b a copy in the discarded register and c another set of discarded wires. The product of the Z_c is conjugated to the full system-copy swap times these Z_c. Its compression to Q on the system and identity on discarded wires has norm one. On vectors with the copy in a fixed valid logical basis state and c all zero, the expectations are one for the matching system state and zero for an orthogonal logical state with the same other factors. The compressed operator has distance at least 1/2 from every operator acting as identity on the protected logical factor. This disproves the required dichotomy for this proof method with unrestricted constant-depth final interactions with the discarded wires. It does not exhibit a low-energy preparation.
