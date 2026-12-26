# Arbitrary prescribed terminal depth on the whole width, with free discard

Paper theorem, 26 December 2026. This supersedes the two-color argument in Anchors.md. The extra wires can supply an entangled code block. The compression estimate therefore has a hypothesis on an auxiliary Pauli word. A random average on a positive test supplies the hypothesis. To handle arbitrary depth we propagate one external cutoff through a continuous exchange with a fresh copy. No simultaneous diagonalization of the external effects is needed.

## 1. Statement and dependencies

For each fixed d >= 0 there exists a family on unboundedly many sizes N, made of Theta(N) real rational commuting projectors of bounded locality and bounded degree, with ground energy zero. Choose the family before b. For each fixed positive integer b there are constants epsilon,beta,c>0 and B>=1 with the following property.

* Start in zeros at any finite width W>=N. Use either an arbitrary two-qubit circuit of depth <=b at W<=bN, or a product of arbitrary pure states of disjoint blocks of <=b qubits at **unrestricted** W.
* Use a global Clifford and any sequence of Cliffords and Pauli rotations of transported binary axis dimension <=beta N.
* Apply arbitrary depth <=d of disjoint one- and two-qubit gates on **all W wires**, then discard all but the N outputs, with arbitrary wiring throughout.

The probability of measuring total energy <=epsilon N is at most B exp(-c N). This is Claim.sandwichBound in Statement.lean. Mixtures over allowed preparations are covered by linearity. No return measurement or promise on the external wires is imposed. The constants can depend on b,d. No single choice uniform in these two parameters is asserted.

Read Sections 2 and 3 of Anchors.md with U=I and the whole terminal circuit as M. Use K=4^d+2, enlarging it if necessary, then choose the site size s as there and write N=s n. The data space protected on a_0 n sites is the full low band in Wei, Han, Li and Liu, arXiv:2609.40220v1, Theorem 19, with positive logical rate from Eq. (150). Take A to be the encoded auxiliary sum. For a Hermitian Pauli P just before M put V=M P M*. It is a Hermitian involution. A site is fixed if P misses its backward cone under M. Fix a word with at least f n fixed sites, 0<f<=1. Only the estimate for this word uses this condition. The cone of a single output under conjugation by V has size and participation at most 4^d. Thus (A1)-(A5) apply verbatim with the new K.

## 2. External energy of a word

For a physical bit i and R in {X,Y,Z} define

    L_iR=[V,R_i],    D_iR=L_iR* L_iR=2I-R_i V R_i V-V R_i V R_i,
    B_iR=tau_sys(D_iR),    B=sum_(i,R) B_iR.

Here tau_sys is normalized partial trace, and we extend exterior operators by identity as needed. For each i let J_i contain i and the full cone used for V R_i V. It has at most K wires and bounded participation. D_iR is supported there. By pinching on its system wires,

    0 <= D_iR <= 4^K B_iR.                                                 (S2)

Indeed for a positive block matrix on a system of dimension q and the exterior the matrix is at most q times its block diagonal, and each diagonal entry is at most q times the normalized partial trace. We have 0<=B<=12N I, with bounded incidence and O(n) total term norm, irrespective of W.

Fix any small theta_0>0. There are c_0,p>0 independent of f such that

    A + V A V >= c_0 f^p (B - theta_0 n I/2).                              (S3)

In the notation of Anchors.md Section 3, Tr(sigma B) is the sum of the squares b(R_i)^2. The terms for Y are bounded by twice the sum for X,Z by the product rule and system unitary invariance. Thus (A5) bounds this trace by C eta n + C_eta f^(-C_0) sqrt(n e). Choose eta so that the first summand is at most theta_0 n/8. If the trace is greater than theta_0 n/4 then e>=c f^p n with p=2C_0 independent of theta_0. Otherwise Tr(omega B)<=2 Tr(sigma B)<=theta_0 n/2. Use 2e=Tr(omega(A+VAV)) and the norm bound for B to conclude.

We also need the following second comparison with a constant C_1 independent of theta_0 and f:

    V B V <= C_1 B.                                                        (S4)

For any product Pauli T on the system part of J_i and unit vector x,

    ||L_iR T V x|| <= ||L_iR V T x|| + 2 ||[T,V] x||
                    = ||L_iR T x|| + 2 ||[T,V] x||.

The equality uses V L_iR=-L_iR V. The first term is at most 2^K sqrt(<B_iR>_x) by (S2). Expand the second commutator by the product rule. All products on its right are system Paulis commuting with every B_jR', so the same bound holds term by term. Squaring costs a constant depending only on K, giving at most C sum_(j in J_i intersect system,R') <B_jR'>_x. Averaging the left square over all T gives exactly <V B_iR V>_x. Sum over i,R and use bounded participation. The operators B_iR need not commute. Also V B V is a bounded-locality sum of total norm O(n) and bounded incident norm, since V acts on each local summand through bounded cones.

## 3. Two spectral comparisons

Let Q_0 be the protected data band tensored in the encoded frame with the auxiliary band A<=lambda_0 n, extended by identity on the exterior. Set lambda_0=c_1 f^p with c_1 small enough for the data cut and c_1<c_0 theta_0/8. Choose theta>0 first, small as in Section 4, then theta_0>0 with C_1 theta_0<theta/2. Write

    F_in=1[B<=theta_0 n],       F=1[B<=theta n].

Both commute with Q_0. We claim

    ||Q_0 V (I-F_in) Q_0|| <= exp(-c_2 f^(2p) n),
    ||(I-F) V F_in||        <= exp(-c_3 n).                               (S5)

In each case use the following local comparison. For sums G<=H of bounded locality, O(n) total term norm and bounded incident norm, the commutator expansion gives ||exp(yG) exp(-yH)||<=exp(C n y^2) for small y>=0. Indeed each successive commutator increases the support of a term by a bounded amount, so the j-th iterated commutator of H with G has norm at most C n C'^j j!. Thus exp(yG) H exp(-yG)-H has norm O(ny). The left logarithmic derivative of the product has Hermitian part at most O(ny) I. Integrating squared norms proves the comparison. Inserting the G band >=h and the H band <=l bounds the norm of their product by exp(-y(h-l)+C n y^2).

Split off the scalar shift in G before counting incidences. It has zero commutators. For the other terms, if each support has at most k_0 wires and incident norm is at most J_0, the next commutator in a length-j sequence costs at most 2 k_0 J_0 (j+1). All constants can be chosen uniformly in 0<f<=1, since f^p<=1. Take y<=1/(2C') in the comparison above. The data and auxiliary tests in Q_0 commute with A by the decoded tensor product, and with B because B acts only on the exterior.

For the first inequality take G=c_0 f^p (B-theta_0 n I/2)-A and H=VAV, ordered by (S3). The projection (I-F_in)Q_0 lies above (c_0 theta_0 f^p/2-lambda_0)n for G, and V Q_0 V lies below lambda_0 n for H. Use y a small constant times f^p, and take adjoints as necessary. For the second use G=V B V and H=C_1 B by (S4), with cuts theta n,C_1 theta_0 n and small fixed y. All constants are uniform in the unused width. In particular this second comparison has no small factor f in its exponent.

## 4. A continuous path separating the physical system

Append N dummy qubits, distinct from the external wires. Let S_i exchange system qubit i with its dummy, set S=sum_i S_i and R(t)=exp(itS). Extend all earlier operators by identity on the dummy. Define

    V_t=R(t) V R(t)*,    D_t=S-V_t S V_t=R(t)(S-V S V)R(t)*.

Then V_0=V and V_T for T=pi/2 acts only on the dummy and exterior, since the exchanges commute and exponentiate to i S_i at T. Differentiation gives V_t'=i D_t V_t. Each D_t is a sum of N Hermitian terms. Each term touches at most K physical qubits, even after conjugation by the partial exchanges. Furthermore

    ||D_t||<=2N,          ||D_t F||<=C_2 sqrt(theta) n.                   (S6)

Indeed S_i - V S_i V=V[V,S_i]. The expansion 2 S_i=I+X_i X_i'+Y_i Y_i'+Z_i Z_i' and (S2) imply that the sum over i of the squared norms of these terms on any vector x is at most C <x,Bx>. Apply Cauchy-Schwarz to the N terms. The same estimate holds after R(t), which commutes with B. This proves (S6), with C_2 independent of the cutoffs.

By (S5) and commutation of R(t) with the exterior cutoffs,

    ||(I-F) V_t F_in|| <= exp(-c_3 n)       for every t.

Project the actual path once on each side. Set Y(t)=F V_t F_in and G(t)=i F D_t F. Then G(t) is skew-Hermitian and

    Y'(t)=G(t)Y(t)+E(t),       ||E(t)||<=2N exp(-c_3 n).

Here E(t)=i F D_t (I-F) V_t F_in. This uses the actual leakage along the path, without multiplying independent noncommuting spectral cuts. In particular the small leakage will not be charged once per term of an absolute-value series.

Set m=floor(a_0 n/(2K)), g=C_2 sqrt(theta) n. Define Z_0(t)=Y(T) and Z_(j+1)(t)=-integral_t^T G(u) Z_j(u) du. We have ||Z_j(t)||<=(g(T-t))^j/j!. The difference X=Y-sum_(j=0)^m Z_j has X(T)=0 and

    X'=G X + E + G Z_m.

A skew-Hermitian generator preserves norms in the homogeneous equation. More directly, differentiate sqrt(||X(t)x||^2+delta^2) on a fixed unit vector x, bound the absolute derivative by ||E||+g||Z_m|| and let delta decrease to zero. Thus

    ||X(0)|| <= 2NT exp(-c_3 n) + (gT)^(m+1)/(m+1)!.

Choose theta so small that e C_2 sqrt(theta) T < a_0/(4K), using Euler's e. For n>=2K/a_0 we have m>=1 and m+1>a_0 n/(2K). By the elementary factorial lower bound the last term is at most (e g T/(m+1))^(m+1)<=2^(-(m+1)). Smaller sizes are covered by increasing B. This error is exp(-Omega(n)). In this argument theta_0 is chosen only after theta, and no comparison of c_3 to C_2 sqrt(theta) is needed.

Y(T) acts only on dummy and exterior. Each term of G(t) uses at most K physical qubits and may act arbitrarily on the dummy and exterior, since F acts on the exterior alone. By induction and closure of a finite-dimensional linear subspace under integration, Z_j(0) lies in the span of operators touching at most Kj physical qubits with arbitrary other action. Hence every term up to j=m compresses under Q_0 to identity on the protected logical factor tensored with an operator on the rest. No bound on the sum of the coefficients in this span is needed.

Since V F_in differs from Y(0) by at most exp(-c_3 n), inserting the first estimate of (S5) and taking a fixed dummy matrix element proves

    Q_0 V Q_0 = I_log tensor T_P + E_P,
    ||E_P|| <= C exp(-c f^(2p) n).                                         (S7)

The total energy band <=lambda_0 n is contained in Q_0 by positivity in the decoded tensor product. Constants in (S7) and in lambda_0 are independent of f. This proves precisely the anchored compression (A8) needed for the probability bound.

## 5. From words to preparations

Use Anchors.md Section 6 with b_0=2^d s, the bound on the backward cone of one site through M. For clarity the channel draws k sites independently and twirls by a uniform Pauli on the union of their cones. A word missing a fraction x of sites is multiplied by x^k, and the identity operation costs at most 4^(b_0 k) as a reciprocal probability. Applying (S7) when x>=f and using x^k<=f^k otherwise gives (A9). All subsequent estimates through (A11) use only this norm bound, the protected logical rate and the initial circuit bound. For each fixed initial depth D and width ratio w, the cut, allowed rank density and exponential rate are positive. For D fixed and w large these constants are at least exp(-C_D sqrt(w(1+log w))).

For the unrestricted product-of-blocks case use Anchors.md Section 7 with the backward cone of the N outputs now of size <=2^d N. Keep it and at most r further wires for the transported axes. Restricting a circuit to this backward cone means deleting gates outside the successive causal cones, keeping every input of every retained gate. Postponed changes of basis act on discarded wires before the terminal circuit and do not affect the desired marginal. The resulting register has size <=2^d N+r. Thus the active block argument and (A12) give a mixture at width <=C_b A' N for the twirled state, with multiplicative comparison cost exp(O(N exp(-A'/2))) after a square root. Here A' is the twirl parameter, unrelated to the auxiliary sum A. The rate from the last paragraph dominates this loss for sufficiently large fixed A'. Then choose the rank density and energy cut accordingly. This closes both cases of Section 1.

## 6. Simple bipartite two-body consequence and order of quantifiers

In this section the graph family depends on both d and the chosen block-size bound. For fixed d and **bounded block size**, the same unrestricted-width conclusion holds at a pair of rational thresholds strictly inside the triangle for field-free signed XX and ZZ costs on simple bounded-degree bipartite graphs. Use the family of Section 1 for terminal depth d+1. First fix its block size bound and positive threshold. Choose the simulation constants in CSSConstruction.md, CSSTerminal.md and SimpleCSS.md afterwards. These proofs need only the real rational finite lists of local terms, bounded incidence and zero ground energy. The present site isometry and Bell and pin tests have these properties.

In the four-frame spectral comparison (5)-(6) of CSSTerminal.md, drop every auxiliary test on the comparison side. Each remaining event is low energy on the target wires after a product Pauli correction, costing at most one extra depth layer. All other simulator and external wires can be discarded. Use Section 1 with unrestricted width. Since the final number of vertices is between fixed multiples of the target size, decrease the allowed rank density and the exponential rate by fixed factors. The completeness and soundness cuts are the constants a,b' of SimpleCSS.md, with 0<a<b'<min(3a/2,1/4+a/2) and b'<1/2. Here soundness concerns a measurement on the stated class of preparations, not a decision problem.

For general initial bounded depth with a linear width bound, the width ratio would change by the gadget overhead, which itself depends on the target threshold. The above reasoning alone does not give that version on the simple graph. Nor does the theorem provide a common energy cut for all terminal depths or resolve the quantum PCP or general NLSS conjecture.

## 7. Checked integration lemma

SwapIntegral.lean and SwapStability.lean verify the support growth and the integrated error bound in Section 4 in operator norm. Exchange.approximate works on an arbitrary complete real Hilbert space. On complex spaces use the real scalar restriction. Reverse time by setting u=T-t. Use A(u)=-i F D_(T-u) F, Y(u)=F V_(T-u) F_in and the closed real operator subspace S_j spanned by complex-linear words touching at most Kj physical qubits, with arbitrary dummy and exterior action. In finite dimension these subspaces are closed, including when the exterior dimension grows. Their monotonicity and the support condition A(u) S_j contained in S_(j+1) are immediate from the tensor supports. Multiplication by a complex scalar is allowed in this real subspace by including all complex-linear words.

The theorem gives one and the same operator approximant in S_m for all input vectors, with norm error at most delta T + (gT)^(m+1) ||Y(0)||/(m+1)!. The proof uses the Picard iterates and differentiates a regularized vector norm. The pinching, spectral and code-family applications here are paper proofs.
