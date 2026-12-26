# A three-qubit obstruction to one parallel layer of arbitrary one-qubit gates between two Cliffords

Paper proof, 26 December 2026.

## 1. Statement and scope

Let f be the three-qubit Hoggar fiducial

    f = (-1+2i, 1, 1, 1, 1, 1, 1, 1) / sqrt(12).

Take any finite number W>=3 of qubits, a pure stabilizer state on them, any tensor product of arbitrary one-qubit unitaries, and then any global Clifford. On **any** three retained qubits the resulting density ρ satisfies

    <f, ρ f> <= 1 - 10^(-13).                                               (H1)

This includes convex mixtures and unrestricted final discard. The stabilizer preparation is itself an arbitrary first global Clifford from zeros. In particular the commuting, frustration-free, degree-one Hamiltonian on N=3n qubits consisting of a copy of I-|f><f| on each disjoint triple has expected energy at least 10^(-13) n in this model. The projectors have rational real and imaginary parts. The input and output Cliffords may both entangle all n blocks and all extra wires. No bound on the number, synthesis costs or angles of the one-qubit gates is used.

The point of (H1) is the positive distance independent of width, even for a single target. In the other direction, f is available by a fixed ordinary circuit of one- and two-qubit gates. The single-qubit restriction within the parallel layer matters. This is a result about a submodel of the second level in [Parham, arXiv:2504.19966v2](https://arxiv.org/abs/2504.19966). It does not handle an arbitrary depth-D middle circuit. It is a mean-energy obstruction. Section 8 proves that an unrestricted-width exponential spectral conclusion in this particular circuit model would be false for every Hamiltonian.

Use positive-phase Hermitian Pauli representatives I,X,Y,Z and their tensor products. Their labels are binary vectors with two coordinates per qubit, addition representing multiplication modulo phase. Write a_x=<f,P_x f>. Then

    a_0=1,                |a_x|=1/3  for every x≠0.                          (H2)

For completeness, multiply the amplitudes by sqrt(12). For a pure nonzero character the constant part sums to zero, and the replacement at zero contributes 4. For a shift u≠0 and no character, the other six entries contribute 6 and the two exceptional entries sum to -2. With a nonzero character v the constant sum vanishes. The changes at positions 0,u have sum (-2+2i)+(-1)^(u dot v)(-2-2i) up to conjugation, of modulus 4. The Pauli phase does not affect this modulus. These elementary values are the only properties of the fiducial we use.

## 2. Simultaneous control on all subsystems

Let χ be the state just before the last Clifford C. Suppose for a contradiction that

    ||χ - χ'|| <= δ=10^(-6),     χ'=C* (f tensor γ)

for some unit vector γ on W-3 qubits. This would hold if (H1) failed, by normalizing the projection onto f, since 2-2 sqrt(p)<=2(1-p). Write

    C P C* = s(P) P_{x(P)} tensor P_{y(P)},    s(P) in {1,-1},
    b_y = <γ,P_y γ>,     u_P=<χ,P χ>,     u'_P=<χ',P χ'>=s(P)a_{x(P)} b_{y(P)}.

Both label maps are binary linear. All subsets R below refer to the register immediately before C. Let A_R be all unsigned Pauli labels on R, with identity outside. Denote by T_R the signed stabilizers of the state **before** the one-qubit layer supported on R, let t_R=|T_R|, D_R=2^|R|/t_R. The reduced density of χ is ρ_R=Π_R/D_R with Π_R an orthogonal projector of rank D_R. Indeed the pre-layer reduced density is the normalized sum over T_R and the layer restricts by conjugation. Thus sum_{P in A_R} u_P²=t_R. Put

    w_R = (1/t_R) sum_{P in A_R, x(P)≠0} u_P²,       B_R = sum_{P in A_R} b_{y(P)}².

Use ||M||_{2,D}=(Tr M* M /D)^(1/2), with D a specified rank parameter even on a larger space. If ρ'_R is the corresponding reduction of χ', then uniformly for **all** R,

    ||D_R ρ'_R - Π_R||_{2,D_R} <= 4 δ.                                      (H3)

In fact we may and do choose γ by normalized projection in the assumed violation of (H1). Flatten the two pure vectors as matrices with row side R. The first matrix has operator norm 1/sqrt(D_R). To get the second, apply the pulled-back projection onto f and divide by the passing norm. The projection has Pauli coefficient one-norm (1+63/3)/8=11/4. Each word acts on the flattening by left and right unitaries. Thus the second operator norm is <=3/sqrt(D_R), while the two matrices differ in Frobenius norm by <=δ. Compare their products with their adjoints to get (H3).

By Pauli orthogonality (H3) bounds the Euclidean difference of u and u' restricted to A_R by 4δ sqrt(t_R). Divide each coefficient by a_{x(P)}. The resulting squared norms divided by t_R are 1+8w_R and B_R/t_R respectively. For any subset of these coefficients their normalized squared sums differ by at most 12δ(6+12δ). In particular, with E=1/5000,

    | B_R/t_R - (1+8w_R) | <= E.                                            (H4)

The same error E suffices on any selection of labels even with denominator t_R/2.

The other key fact is the exact shift inequality on the garbage. For every additive subspace V of physical labels and any label h,

    sum_{P in V} b_{y(P)+y(h)}² <= sum_{P in V} b_{y(P)}².                    (H5)

Indeed b_z² is the expectation of P_z tensor its complex conjugate on γ tensor its complex conjugate. These doubled Paulis form an ordinary representation of the label group. The subgroup average is a projection, and multiplying it by a commuting involution cannot increase it as a quadratic form. The formula counts any kernel multiplicity.

## 3. A minimal subsystem has only one local stabilizer axis per site

Take R inclusion-minimal with B_R/t_R >= 1+α for α=1/100. Such an R exists since the empty ratio is one and the full ratio is eight, by Pauli orthogonality for γ and bijectivity of the full label change. Define

    β_-=(α-E)/8,      β_+=(α+E)/8.

By (H4), w_R>=β_-, whereas every proper subset has w<β_+. At j in R write S=R without j. The projection of T_R to binary labels at j has dimension q_j in {0,1,2}. Thus t_R=2^(q_j) t_S. By (H5) applied to each of the four cosets of A_S in A_R, B_R<=4 B_S. Minimality excludes q_j=2.

We may delete all sites with q_j=0. This preserves T_R, ignoring identity letters, and preserves w_R by the expression for ρ_R. The remaining set is nonempty. It still has w_R>=β_- and every proper subset has w<β_+. From now on only these w bounds are needed. At every remaining site q_j=1. Hence the stabilizer labels form a binary linear code L on R with no unused coordinate, taking either identity or a single fixed local axis at each site. After the layer this axis becomes a traceless Hermitian involution n_j, a real unit combination of X,Y,Z. Generator signs are retained independently. In particular the Pauli coefficient squares u_P²/t_R have a simple probability law.

* Choose c uniformly in L.
* For each c_j=1 independently sample a letter h with probability the squared h coefficient of n_j. For c_j=0 take identity.

Different codewords have different supports, and each nonidentity local factor is traceless. This proves the law by expanding the stabilizer sum. Equivalently sample the letters h_j at all sites in advance. Then w_R is the probability that

    F(c) = sum_j c_j x_j(h_j)

is nonzero, where x_j is the restriction of x to one site. For fixed letters F is a linear map on L.

For each j group the probabilities according to the **output** label x_j(h), and let 1-d_j be the largest group probability. We can arrange that this whole group is one letter with that probability. If x_j has rank two the three images are distinct. If it has rank zero, rotate n_j onto an axis. If it has rank one, rotate about the nonidentity axis of the kernel to concentrate its orthogonal-plane component into one of the other two Paulis. All these rotations commute with the pulled-back output algebra, since their generators have output label zero. Thus they preserve the premise with γ changed by a unitary, leave the stabilizer counts unchanged, and preserve the w values. For the last fact they mix only coefficients with the same output label on every affected subset. Estimates (H3)-(H5) remain valid. Call the most likely resulting letter H_j and set p_j=1-d_j>=1/3. Resolve any ties arbitrarily.

## 4. A single independent check is impossible

If L has dimension one its nonzero word uses every site. For any j the other sites S have t_S=1 and w_S=0. Restrict (H4) in its subset form to labels having letter H_j at j. By (H5) their sum of b² is at most B_S<=1+E. Therefore

    p_j (1+8 q) <= 1+2E,

where q is the probability that the sum of the output labels of the full word is nonzero, conditional on taking H_j at j. If there is a different site i, then q>=d_i by conditioning on all the other letters except i. Take j with smallest d_j and i different with largest d_i, including the case of equal values. Then (8/3)d_i<=d_j+2E and d_i<=6E/5. This gives

    w_R <= (d_j+p_j q)/2 <= (d_j+(d_j+2E)/8)/2 < β_-,

a contradiction.

If R has one site, the nonidentity coefficient squares sum to one. If x_j has rank zero then w_R=0. At rank two the scaled sum over these three letters in (H4) is 9, whereas the corresponding sum of b² is at most 3. At rank one, write v for the sum of the two squares with nonzero output label. The scaled sum is 1+8v. All three garbage words pairwise anticommute, since the three physical words do and their output restrictions commute. Their squared expectations sum to at most one. Indeed a real combination of these three involutions squares to its squared Euclidean coefficient norm times identity. Use the expectation vector itself as coefficients. Thus 8v<=E and w_R=v/2<β_-. This disposes of the one-dimensional case.

## 5. Local deviations cannot accumulate invisibly

Suppose L has dimension at least two. Choose i,j whose coordinate functions on L are independent. Let q_ab denote the probability that F(c) is nonzero conditional on c_i=a,c_j=b. Then q_00+q_01 and q_00+q_10 are each at most 2β_+, by the estimates for the two proper subsets. In fact conditioning on one bit being zero gives exactly the law for the subgroup supported off that bit. Also q_11<=q_01+q_10. To see this use the same random letters and sum two independent uniform codewords in fibers 01 and 10. Their sum is uniform in fiber 11. Linearity proves the bound. Hence

    β_- <= w_R <= 2β_+.

On drawing only the letters, the chance that F is a nonzero map is at most 2w_R, since a nonzero linear map fails to vanish on at least half its domain. Each d_j<=2w_R by fixing all other letters, since the j-th coordinate function is nonzero. Write F as a sum of independent random elements of Hom(L,F₂^6), one for each site. The j-th has a dominant value of probability 1-d_j. For any binary character of this space let e_j be the probability that the j-th contribution has character different from that of its dominant value. Then e_j<=d_j<1/2 and

    1-4w_R <= |E character(F)| = product_j (1-2e_j) <= exp(-2 sum_j e_j).

Average the resulting bound on sum e_j over uniform characters. The average of e_j is d_j/2, since each distinct value differs from the dominant one in a nonzero group element. It follows that

    sum_j d_j <= -log(1-4w_R) < 0.011.                                     (H6)

For the numerical inequality use -log(1-u)<=u/(1-u) and 4w_R<=8β_+=0.0102. Simultaneous dominant choices occur with probability at least 1-sum d_j, greater than 2w_R. They must therefore give the zero map. In particular every product of the H_j specified by a codeword has output label zero. Also w_R<=sum d_j.

## 6. A small rotation of a code projection

Let Π be the sign-space projection from the same code and signs as Π_R but with each local n_j replaced by the signed Pauli along its dominant coefficient. The sign makes the inner product nonnegative. Its Pauli expansion has only output label zero. It is diagonal in a product basis and has the same rank D=D_R. There is a rotation

    Π_R = exp(iG) Π exp(-iG),     G=sum_j θ_j K_j,
    θ_j=arcsin(sqrt(d_j))/2,        r=sum_j θ_j²,

where K_j is a one-site Hermitian unitary perpendicular to H_j when θ_j is nonzero. Use the axis perpendicular to the plane of the two directions, with sign chosen for the desired rotation. A site with d_j=0 is omitted in G. Every Pauli component used in G has nonzero output label. At rank one this follows from concentrating the plane component in Section 3, so the required rotation axis is the other plane Pauli. Rank zero sites have no rotation. Rank two sites have no nonidentity kernel. From (H6) and sqrt(d_j)/2<=θ_j<=sqrt(d_j),

    0.0003 < β_-/4 <= r < 0.011.                                           (H7)

Each K_j is off-diagonal in the chosen basis at j and anticommutes with some stabilizer of Π. Thus Π G Π=0. In the trace against Π all monomials with any letter occurring an odd number of times give zero. The commuting terms of G satisfy

    Tr(Π G²)/D = r,           Tr(Π G⁴)/D <= 3r².

Consequently, writing Π^c=I-Π,

    ||Π_R - Π - i[G,Π]||_{2,D} <= 4r,         ||Π^c G Π||_{2,D}=sqrt(r).     (H8)

For the first inequality expand by Taylor with integral remainder through the first derivative. The second derivative at any time is a unitary conjugate of -[G,[G,Π]]. The two outer products G²Π and ΠG² have normalized norm <=sqrt(3) r. The middle product GΠG also does by Tr(ΠG²ΠG²)<=Tr(ΠG⁴). The integral costs one half. In addition

    Tr(Π^c ρ_R) <= r,

by ||(exp(iG)-I)Π||_{2,D}² <= Tr(ΠG²)/D via the real scalar bound |exp(it)-1|<=|t|.

## 7. A positive Choi matrix gives a contradiction

Form the linear map on matrices on R specified on its Pauli basis by

    J(P) = P tensor P_{x(P)}^T / a_{x(P)}.

Transpose is in the computational basis of the three-qubit reference. In the normalized norms from D to 8D, this map preserves the norm of combinations of words with output label zero and triples the norm on the span with nonzero output labels. The two parts stay orthogonal. Also it commutes with left or right multiplication by Π, using Π tensor I on the reference extension. Indeed multiplication by an output-zero word leaves x(P) unchanged. Write Π and Π^c for the extended projections as well.

The crucial positive operator is

    M=J(D ρ'_R) = (1/t_R) sum_{P in A_R} s(P) b_{y(P)} P tensor P_{x(P)}^T.

To see positivity, consider the isometry h -> C* (h tensor γ). Apply it to half of a normalized maximally entangled state of dimension eight, and trace out all physical sites outside R. Its density matrix is M/(8D). This follows by testing each physical P, whose pullback through the isometry is s(P) b_{y(P)} P_{x(P)}. The physical marginal is the reduced state for a maximally mixed output input. In particular

    Tr(Π^c M)/(8D) = Tr(Π^c ρ'_R) <= (sqrt(r)+δ)²,                         (H9)

since Π^c has output label zero and the two original pure vectors differ by <=δ.

Write X=ΠMΠ, Y=Π^c MΠ^c, Z=Π^c MΠ. All norms on these blocks below are ||·||_{2,8D}. By (H3), (H8) and the norm action of J,

    ||X-Π|| <= a,      ||Y|| <= a,     ||Z|| >= 3 sqrt(r) - a,
    a=12r+12δ.

Indeed the linear term i[G,Π] is off-diagonal across the two spaces and has only nonzero output labels. By positivity, Z=Y^(1/2) V X^(1/2) for a contraction V. For example factor M as a Gram matrix and use the polar decompositions of the two sets of columns. Therefore

    ||Z||² <= Tr(Y)/(8D) + ||Y|| ||X-Π|| <= (sqrt(r)+δ)² + a².

The first inequality expands Tr(V* Y V X) about X=Π and applies Hilbert-Schmidt Cauchy-Schwarz to the remainder. By (H7), a/sqrt(r) < 1.27 and δ/sqrt(r)<0.001. This would force

    (3-1.27)² <= (1.001)² + 1.27²,

which is false. This proves (H1).

## 8. A converse for testing just the ground eigenspace

The model at unrestricted width contains every Clifford image of an arbitrary flat phase state on N bits with the ancillas returned to zero. Indeed for any real list of phases expand the list itself in the binary Walsh characters. Start on plus states, compute each desired parity into its own zero by CNOTs, apply one layer of phase rotations and uncompute before the last Clifford. This uses at most 2^N additional qubits. Here exponential width is allowed.

For **any** target unit vector ψ on N qubits such a preparation attains squared overlap at least

    (2^N+1)/(2·2^N).

For clarity put d=2^N and choose a random Clifford basis. Write p_z for the squared coefficients of ψ in the basis. The expected collision sum is 2/(d+1). In fact by binary Parseval it is 1/d times the sum of squared expectations of the d diagonal Pauli words in that basis. Identity contributes one, and each other word is uniform up to sign on the d²-1 nonidentity words by Clifford transitivity. Their squared expectations sum to d-1 by purity. Take a basis with collision sum no larger than its mean. Matching the phases of ψ gives squared overlap (sum sqrt(p_z))²/d. Hölder applied to sum p_z gives (sum sqrt(p_z))² sum p_z²>=1. This proves the claim.

Choosing any normalized ground state for ψ shows that a spectral test with even **zero** energy slack above the minimum can always pass with probability at least one half if exponential width is allowed. Thus the mean in (H1) and the exponential spectral estimates for other models address distinct questions. A further quantitative consequence is that for target f^tensor n a constant success probability for the exact ground projection and a strictly positive mean density obstruction coexist. Even at polynomial width one cannot have a uniform exp(-Ω(N)) upper bound on the exact ground probability for the disjoint-triples example. Split the triples into batches covering at most floor(log₂ N) physical qubits, with O(N/log N) batches. Apply the constant-overlap construction independently in parallel to each batch. The overall width is O(N²), and the joint probability is at least exp(-O(N/log N)). The same argument works with any batch size growing without bound, with the corresponding width cost. No logarithmic lower bound in the arbitrary middle-depth model or computational hardness follows from this argument.

## 9. Relation to other preparation orders

Taking a direct sum on disjoint wires with the Hamiltonian of PhaseSeparation.md for a fixed terminal depth gives one bounded-degree commuting family on which either of two preparations has a positive mean-energy density lower bound. The first is arbitrary initial fixed depth, global Clifford and prescribed final depth, including unrestricted discard and the stated extra rank allowance. The second is a global Clifford, a full layer of arbitrary one-qubit gates and a second global Clifford with unrestricted discard. Use comparable output lengths. Discarding the other block is allowed in both lower bounds, regardless of the entanglement between blocks. For the first class the constants depend on the depth bounds. The second class has the explicit gap (H1). For state preparation one may use the single sequence in PhaseSeparation.md and append copies of f on a constant fraction of the bits. This excludes high fidelity in either model, with the stated different guarantees. The two independent obstructions do not cover a multi-layer entangling circuit between the two Cliffords.

The one-site layer is crucial to the support identity for t_R, to the reduction to one axis, and to the fourth-moment argument. The conclusion includes arbitrary Clifford conjugates of a transversal tensor product, even with an entangled stabilizer input. It is independent of any norm bound on a synthesis of such a conjugated layer. This is a paper proof. No family claim in Lean is asserted here.


## 10. Checks

The script hoggar.py checks all 64 unnormalized Pauli expectations using integral complex coordinates, the numerical thresholds by rational arithmetic, and the shift bound in 2,480 cases. On 15 random circuits it checks 280 reduced states and computes 245 Choi matrices two ways, by direct partial trace of a reference state and by dividing the coefficients of the projected input as in Section 7. The largest Frobenius discrepancy was below 10^(-14). On 180 rotated sign spaces it checks the independent-fiber estimates, the character bound, the second and fourth moments, the leakage inequality and the Taylor remainder. These finite checks do not certify the theorem at unbounded width.
