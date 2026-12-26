# Exact gate arity between two global Cliffords, with arbitrary discarded space

Paper proof, 26 December 2026. This removes the single-qubit restriction in Hoggar.md for exact preparation, including arbitrary garbage. It gives a uniform approximate obstruction as well when the garbage has bounded stabilizer nullity. The approximation gap in the latter statement can depend on the target and on the nullity bound. The statement does not require a circuit depth bound on either Clifford. One application gives an explicit state on k bits that requires an individual gate of arity at least k/4-O(1) if a single parallel stage of arbitrary gates is used between the Cliffords.

## 1. Setup and theorem

Fix any pure k-qubit target f, d=2^k, with no vanishing Pauli expectation. Set

    a_x=<f,P_x f>,                   r=max_{x≠0} |a_x|.

Take an arbitrary pure W-qubit state χ and a Clifford C with Cχ=f tensor γ, for some unit garbage vector γ. Divide the W wires before C into ordered blocks, of dimensions q_i=2^(b_i). Assume that on **each prefix** of these blocks the reduction of χ is a normalized projection Π_i/D_i of rank D_i. The empty prefix has D_0=1. Then for some i with D_i<q_i D_{i-1},

    r q_i D_i / D_{i-1} >= 1.                                               (P1)

In particular some q_i² r >= 1. If χ is obtained from a stabilizer state by a tensor product of arbitrary block unitaries, every prefix is flat and its rank is a power of two. This follows from averaging the subgroup supported on the prefix before the block unitaries. Thus some q_i² r >= 2. With maximum block size b, every such preparation requires

    4^b >= 2/r.                                                            (P2)

In this statement the final Clifford can permute the outputs arbitrarily and the initial stabilizer state can entangle all blocks. There is no bound on W. In particular with all three-qubit Hoggar expectations away from identity of modulus 1/3, a single-qubit stage is impossible. See Hoggar.md for a quantitative approximate version for that case.

## 2. A projection and its encoded Choi state

For clarity use R for a prefix and S for the preceding prefix, writing q for the intervening block dimension. Consider the isometry

    L h = C* (h tensor γ),

and let E_R denote its channel onto R. Put ρ_R=E_R(|f><f|), τ_R=E_R(I/d). Let ω_R be the normalized Choi density of E_R, using the normalized maximally entangled input and an untouched d-dimensional reference. The ordinary signed Pauli convention gives

    C P C* = s(P) P_{x(P)} tensor P_{y(P)},      s(P) in {1,-1}

for any Pauli on R, extended by identity elsewhere. Its pullback by L is s(P)<γ,P_{y(P)}γ> P_{x(P)}. Split Π_R=D_R ρ_R into components B_x according to x(P) in its Pauli expansion. Thus every B_x is Hermitian. Then

    A = D_R τ_R = B_0,
    M = d D_R ω_R = sum_x (B_x/a_x) tensor P_x^T.                           (P3)

These identities follow by comparing all Pauli coefficients. In particular the channel is constant on normalized inputs if and only if every nonzero-label component vanishes. The map retaining just label zero is orthogonal projection of operator space onto the commutant of the restrictions of the pulled-back output Paulis, equivalently the average of conjugations by those restrictions. Each such restriction is itself a tensor product of Paulis. The projected matrix A is an average of conjugates of Π_R. Consequently 0<=A<=I and its support contains the range of Π_R. Projecting Π_R²=Π_R to label zero yields

    sum_{x≠0} B_x² = A-A²,                                                  (P4)

since the labels add and have exponent two. These facts hold with arbitrary entanglement of the extra wires.

## 3. The first nonconstant prefix

The empty channel is constant, and the full channel is an isometry acting on at least two dimensions. Choose the first nonconstant prefix R. Then

    d D_S ω_S = Π_S tensor I.

For a positive matrix Y on an arbitrary space times a q-dimensional register,

    Y <= q (Tr_last Y) tensor I_q.

To see this, write Y as a Gram matrix of q column blocks and apply vector Cauchy-Schwarz to the sum of the q images. Bounding the block diagonal by its sum gives the displayed inequality. Apply this to ω_R and put K=q D_R/D_S. Then 0<=M<=K I. Also D_R<=q D_S since the range of Π_R lies inside the range of Π_S tensor identity. We have K>=1 by rank of the partial trace or directly by (P3) and the previous prefix.

For the case D_R=q D_S, Π_R=Π_S tensor I and its Pauli expansion involves only label zero by the constancy of E_S. This contradicts the choice of R. Thus the rank inequality is strict. Taking the normalized reference trace of M²<=K M and using (P3)-(P4) gives

    A² + (A-A²)/r² <= sum_x B_x²/a_x² <= K A.                              (P5)

Suppose K r<1. Then r<1 and every positive eigenvalue of A is at least

    h=(1-K r²)/(1-r²)>0.

Write T for the support projection of A. It contains Π_R, and h T<=A. Since Tr A=Tr Π_R, equality of T to Π_R would imply A=Π_R and hence constancy. Therefore T-Π_R is a nonzero projection. Its partial trace over the q-dimensional block has norm at least 1/q. Indeed it dominates the reduction of any unit vector in the difference, with trace one and rank at most q. On the other hand, both A and Π_R have partial trace (D_R/D_S) Π_S by constancy on S. Therefore

    1/q <= ||Tr_last(T-Π_R)|| <= (1/h-1) D_R/D_S.

Equivalently K(1-h)>=h, or K²r²>=1. This is the required contradiction. It proves (P1), and the power-of-two rank step proves (P2).

The two constraints in (P5) and the last partial trace comparison are both needed. A bound on the rank just from a trace can be ineffective when D_R is unbounded.

## 4. An explicit polynomial-size upper bound with more alternations

Here is one family with 1/(4d) <= |a_x| <= 5/sqrt(d) for every nonzero label. Use k>=5 and d=2^k. Identify the k-bit strings with the finite field of order d, and use the absolute trace tr. Put

    g(z)=(-1)^tr(z^7),      c=(-1+3i)/5,
    u=i+(i-1)c/d,          f(z)=(u g(z)+c 1[z=0])/sqrt(d).

The amplitudes lie in Q(i,sqrt(2)). Start on the uniform state, put the phase (4+3i)/5 at zero, apply the phase i to the uniform vector and identity on its orthogonal complement, then apply g diagonally. The calculation of the amplitudes gives precisely this f, in particular normalization. The second gate is the selective phase at zero conjugated by Hadamards.

To implement either selective phase, write t=ceil(log₂(k+1)). On a register of t plus states imprint exp(2 pi i |z| y/2^t) at integer y and Hamming weight |z|. Use the product over all data-bit and y-bit pairs. Each controlled phase is a combination of single-bit and parity phases by 2ab=a+b-(a xor b). Compute all parities by Clifford gates into distinct ancillas and apply all phases in parallel. The plus-state amplitude on the t bits is now exactly zero unless z=0. Apply the desired phase to the plus state by Hadamards and a selective phase at zero. On t bits the latter has a Walsh expansion with O(k) terms, hence costs another single parallel layer of one-bit phases between Clifford gates. Undo the imprint, using one more layer. This restores all ancillas. Finally tr(z^7) is a binary polynomial of degree at most three since the powers one, two and four are binary linear maps. Its O(k³) monomials can all be phased in one additional layer by the constant-size Walsh expansions. Thus seven parallel one-bit layers separated by Clifford gates suffice, with polynomial total size and clean ancillas. Field arithmetic can use any fixed choice of an irreducible degree-k binary polynomial.

For the Pauli bound write c/u=v+i w. Directly,

    |u|²=1-8/(5d)+4/(5d²),    v=(3-2/d)/(5|u|²),    w=(1-2/d)/(5|u|²).

In particular 0.55<v<0.65 and 0.15<w<0.25. If the binary shift is zero, the normalized Pauli numerator in units |u|²/d for a nontrivial character is 2v+v²+w². For a nonzero shift h the unperturbed numerator is an integer of modulus at most 4 sqrt(d). Indeed the trace of z^7+(z+h)^7 plus a linear trace character reduces to degree five with nonzero leading coefficient h², after replacing even powers using Frobenius. Use the additive character bound as in [Wan and Wang, Eq. (1)](https://www.math.uci.edu/~dwan/IndexChar.pdf). If the character is positive on h, the integer is even by pairing z and z+h, and the changes at these two exceptional points add ±2v. The absolute value is at least 0.7. If negative, the original sum cancels and the two changes give modulus 2w. Any overall Pauli phase is irrelevant. Since d>=32 these bounds imply the claimed interval.

By (P2) even allowing an arbitrary discarded output, a single parallel stage between two Cliffords must have a gate on at least

    k/4 - (1/2) log₂(5/2)

qubits for exact preparation. In particular this separates one fixed-width parallel stage from seven one-qubit stages in exact preparation with polynomial clean upper-bound size. It does not give a lower bound on the number of stages beyond one.

## 5. Robustness for bounded stabilizer nullity of the unused output

For fixed k, f, b with 4^b r<2, and any fixed h, there is a positive distance to all states f tensor γ produced at the output by the two Cliffords and parallel b-bit stage, provided γ has stabilizer nullity <=h. This includes the usual clean-workspace case at every finite width. Here nullity on a qubits is a minus the number of independent stabilizers. Equivalently require that some Clifford on those unused wires maps the ideal γ to at most h active bits tensored with zeros. No exact return of the actual circuit output is assumed. The statement concerns the joint distance to that ideal product.

Suppose there is a converging family of counterexamples at varying widths. Absorb the final garbage-only Clifford, adding zero wires if necessary. By compactness of the unit sphere on h bits and a subsequence we may assume that the ideal target on k+h bits is one fixed pure vector F=f tensor γ₀, with all remaining ideal bits zero. Pull that ideal state back through the final Clifford for each width. Its distance from the actual pre-Clifford state tends to zero.

Every reduction of any Clifford image of F tensor zeros has one of finitely many spectral lists up to tensoring with a normalized identity and a pure state. To verify this, consider Paulis supported on that reduction. The labels whose images on the zero register use only I and Z are a linear space. The kernel of projection onto labels on the k+h active bits is a commuting subgroup with prescribed signs, and commutes with that entire space. Put its independent generators onto single-bit Z axes with positive signs by a local Clifford on the reduction. Those qubits are now pinned. After dropping them, the remaining labels span dimension at most 2(k+h). A second Clifford puts them on at most 2(k+h) qubits by bringing anticommuting pairs and then commuting generators to coordinate axes. Their expectation list takes values in the finite set of signed expectations of F or zero. The other bits are maximally mixed by Pauli expansion. This proves the assertion, with zero padding of eigenvalue lists understood.

Each actual reduction for a union of blocks has flat nonzero spectrum and power-of-two rank. If a spectral list σ from the finite collection has positive entries s_j, tensoring with a normalized identity of size L, a power of two, replaces each by L copies of s_j/L. Its trace-norm distance from any normalized rank-D projection is at least

    sum_j min(s_j, |s_j - L/D|).

Indeed the sum of absolute differences of the ordered eigenvalues is at most the trace norm of the difference, by eigenvalue majorization, and each positive entry must be matched to either zero or 1/D. The ratio L/D is a power of two. A positive spectral list which is not a flat list of dyadic rank therefore has a strictly positive uniform lower bound in this display, since powers of two are discrete away from zero. Finiteness gives one bound for all such lists and widths.

Partial trace is contractive in trace norm. Hence eventually every pulled-back ideal prefix has exactly flat spectrum of power-of-two rank, simultaneously on all prefixes. Apply (P1) and its power-of-two consequence to that **ideal** state with exactly the first k output bits equal to f. This contradicts 4^b r<2 and proves the distance assertion.

Only this approximation step needs a restriction on the garbage. Neither the proof of (P1) nor the exact single-stage lower bound uses such a restriction.

## 6. Checks

The accompanying arity.py uses integer Walsh transforms for all nonidentity labels at k=5 through k=11. Across these examples min |a_x| d is at least 0.375 and max |a_x| sqrt(d) is below 4.05. It also verifies the amplitude construction, algebraic degree and exact zero selection by the small register, and compares 72 first nonconstant prefixes on small Clifford isometries, including eight with flat marginals where the inequality applies. See hoggar.py for the Choi identity with varying subsets and the shift inequality. The tests and the analytic arguments are independent. This is a paper theorem.
