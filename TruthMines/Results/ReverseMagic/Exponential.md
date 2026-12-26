# Exponential suppression at unrestricted width by local Pauli twirls

Paper theorem, 2026-12-26. This strengthens the depth and tail bounds of README.md and ManyStages.md. It also applies to low-energy measurement probabilities when the protected subspace contains a whole low-energy band. Every constant is independent of the discarded width, which is arbitrary and finite.

Let Q be a protected projection on a register B0 of size N=O(n), with at least two logical states. Require the additive compression estimate for every Hermitian B0 Pauli P, in the identification of the range of Q with the logical factor tensored with the auxiliary factor,

    Q P Q = I_log tensor M_P + E_P,     ||E_P|| <= exp(-gamma n),       gamma>0 fixed.

The two operators M_P and E_P can be chosen Hermitian by taking Hermitian parts. No weight cutoff is required. For a pulled-back projection through a terminal circuit, B0 includes every terminal partner or scratch wire needed by the projection. They remain in B through the entire proof. They need not be in the physical output, and the only discard used in this proof is outside B0. Tensoring Q with the identity on additional B wires preserves the estimate since the additional Pauli has norm one. Let psi be the output of

    zeros -> depth D arbitrary two-qubit circuit V -> Clifford C -> R -> discard.

Here R acts on B of b<=a n qubits containing the system, and conjugation by R sends each B Pauli to a linear combination of at most exp(delta n) Paulis, where delta>0 is sufficiently small. The initial and discarded widths can exceed every function of n. As in ManyStages.md, a multistage tail with transported binary span dimension r<=delta n/log 2 meets these hypotheses after an irrelevant Clifford on the discarded wires, enlarging a by a constant. Write L=2^D and J=1+log L (natural log). Then some constants c>0 and C0>=1 depending only on a,gamma suffice for

    p = Tr(Q psi) <= C0 exp(-c n/(L^6 J)).

Here psi denotes the system density matrix after discard. For sufficiently small mean energy density p is at least 1/2. Thus either r is linear or L^6 J = Omega(n), giving logarithmic depth even with a sufficiently small positive linear budget of independent transported axes. For fixed D this is an exponential probability bound. The proof permits an arbitrary R subject only to the one-directional expansion condition above.

## 1. Local geometry and a choice of subspace

Use the B label space G over F2, dimension m=2b. Pull P_g on B back through C to a tensor Pauli T_g on all wires. The label map is linear. Write phi=V|0>, rho for the B marginal after C, F_j for the forward cone of input bit j through V, and rho_j for the F_j marginal of phi. The projection H_j=V |1><1|_j V* on F_j annihilates rho_j. Write

    mu_j(g)=Tr(H_j T_g rho_j T_g*),    mu(g)=sum_j mu_j(g),

using restrictions within local formulas. The backward cones of the F_j through V have size and participation at most L^2 each, so h=L^4 colors suffice to make them disjoint within a color. In particular the joint phi marginal on the F_j of any one color is a product, by pulling back local observables. Idling wires cause no problem.

For S a subspace of G, let sigma_j(S) be rho_j twirled over the local restrictions of T_s for s in S. Define

    d_j(g|S)=1-Tr(sqrt(sigma_j(S)) T_g sqrt(sigma_j(S)) T_g*),
    d(g|S)=sum_j d_j(g|S).

This is constant on cosets of S. It is a weighted sum of binary linear tests on G/S. Indeed, expand each square root in orthonormal Hermitian Paulis for the trace inner product. The squared real coefficients sum to one and are supported on labels commuting with the restrictions of S. A coefficient contributes twice its square times the indicator that its Pauli anticommutes with T_g. Sum the weights over j and discard the zero form.

Fix A>1, a large constant to be chosen later, and u=A h J. Start at S=0. Whenever an extension S' of relative dimension k>0 has

    average over g in S' of d(g|S) <= u k,

replace S by S'. Stop after at most m steps. Record the subspaces S_i. We will use two consequences.

First, for every g in the final S,

    mu(g) <= 16 u m.

Here is an orthogonal-increments argument avoiding a factor L in this estimate. Fix j. In the real Hilbert space of Hermitian matrices with trace inner product put x_i=sqrt(sigma_j(S_i)). Let E_i be the local twirl over S_i, an orthogonal projection onto the invariant matrices. Its range decreases with i. For each step set

    y_i=x_i-E_(i+1) x_i,     z_i=x_(i+1)-E_(i+1) x_i.

The y_i are pairwise orthogonal and orthogonal to the final x_f. Each z_i is positive semidefinite: the average of the conjugate squares dominates the square of the average, so use operator monotonicity of the square root. Write Y=sum y_i, Z=sum z_i. Since x_0-x_f=Y-Z and all x_i have squared norm one,

    ||x_0-x_f||_2^2 = 2 <x_0,Y-Z> <= 2 <x_0-x_f,Y> <= 2 ||x_0-x_f||_2 ||Y||_2.

The length-independent estimate from the orthogonal decomposition is also proved in Increments.lean. The squared norm of Y is the sum of the squared norms of y_i. Each such squared norm is 1-<x_i,E_(i+1) x_i>, precisely the average of d_j(g|S_i) over S_(i+1). The final square root is invariant under T_g for g in S. The squared distance between x_0 and its T_g conjugate is therefore at most four times the squared distance to x_f. It bounds mu_j(g) since H_j is a projection annihilating x_0. Summing over patches and steps proves the claim.

Second, for any y>=0 and q=dim(G/S),

    sum over cosets g+S of exp(-y d(g|S)) <= (1+exp(-2u y))^q.

A direct proof uses just greedy elimination and the tangent line to exp. Write w_i for the weights of binary forms f_i on G/S. Put D(x)=sum_i w_i [f_i(x)=1]=d(x|S). By the stopping condition, on every k-dimensional subspace the total weight of the forms nonzero there is at least 2u k, since each nonzero form has mean 1/2. Take costs

    c_i = sum_x exp(-y D(x)) [f_i(x)=1].

There is a basis B of the dual selected among these forms with 2u sum_{i in B} c_i <= sum_i w_i c_i. For a direct induction at dimension q, choose a minimum-cost nonzero form at cost c, subtract c from the costs of all nonzero forms, and pass to its kernel. Coverage persists on the kernel, and the subtracted cost on the weighted side is at least 2u q c, enough to pay for adding c back on q selected forms. The kernel basis together with the first form is a basis. For H(x)=sum_{i in B} [f_i(x)=1], apply

    exp(-2u y H(x)) >= exp(-y D(x)) (1+y (D(x)-2u H(x))).

The correction term sums to a nonnegative quantity by the cost inequality. Since B evaluates bijectively onto the q-bit strings the displayed partition bound follows. The proof includes dimension zero. BinaryLaplace.lean proves this bound directly, including the greedy comparison on every translated domain.

## 2. Suppression of a whole Fourier coset

Let rho_C be the Pauli expansion of rho restricted to a coset C=g+S. We claim

    ||rho_C||_1 <= exp(-d(g|S)/(2h)).

For a contraction U on B, its coset projection U_C is a contraction, by averaging Pauli conjugations from the symplectic orthogonal of S with the character of g. The projection is self-adjoint for the trace pairing. Thus it suffices to bound the modulus of the phi expectation of C_cliff* U_C C_cliff, where C_cliff denotes the initial Clifford. This operator is T_g W with W a contraction in the linear span of T_s for s in S.

Choose a color with sum of d_j at least d/h. On its disjoint patches F_j take the algebra of operators commuting with all local S restrictions independently, tensoring with identity elsewhere. The contraction W commutes with this algebra. The restrictions of phi and T_g* phi to the algebra are represented by the product states

    alpha = tensor_j sigma_j(S),    beta = tensor_j T_g* sigma_j(S) T_g.

For any positive invertible X in the algebra, Cauchy-Schwarz gives

    2 |<T_g* phi, W phi>| <= Tr(alpha X) + Tr(beta X^(-1)).

Indeed insert X^(-1/2) on the first vector and X^(1/2) on the second. The infimum on the right is at most twice ||sqrt(alpha) sqrt(beta)||_1. For invertible alpha,beta use X=alpha^(-1/2) sqrt(sqrt(alpha) beta sqrt(alpha)) alpha^(-1/2), which belongs to the algebra. For singular matrices add a positive scalar times the identity to both and take the limit. Finally Schatten Holder with exponents 4,2,4 applied to alpha^(1/4), alpha^(1/4) beta^(1/4), beta^(1/4) bounds this trace norm by sqrt(Tr(sqrt(alpha) sqrt(beta))). This is the product of sqrt(1-d_j), proving the claim. No factor for the size of S occurs.

For any effect 0<=F<=I on B put p_S=Tr(F rho_S), with rho_S the zero coset. The character averaging formula for rho_C also gives |Tr(F rho_C)|<=p_S since every unweighted summand is nonnegative. Taking geometric means and summing yields

    Tr(F rho) <= sqrt(p_S) (1+exp(-u/(2h)))^q.                 (1)

In particular this holds for F=R* (Q tensor I) R. No sparse expansion of F and no lower bound on p are required.

## 3. Vacuum test on the projected state

Purify the projection onto S using the Clifford implementation in ManyStages.md. After symplectic elimination retain full pairs, retain the target of a CNOT copying a single Z coordinate, and use half of a fresh Bell pair for each missing pair. Every B Pauli pulled back through the new Clifford is T_s for some s in S times a Pauli acting on at most 2b fresh zero inputs. For a copy, Z pulls back to the product of the source and target Z and X to the target X. Hence the total mean excitation of every orbit element is at most

    K=K0 A n L^4 J,

where K0 depends only on a. The same h colors work, adding the fresh bits as independent singleton patches. The Clifford and R can have arbitrary depth. Let xi be the full purified output, U its unitary preparation, G0 the input count of ones and Z=U G0 U*. With E_tw denoting expectation after a full B Pauli twirl of xi,

    E_tw exp(y Z) <= exp(2 y K)    for 0<=y<=1/h.

Indeed the twirl commutes with conjugation by R, so the color argument of README.md applies before R. Inside a color, the independent Bernoulli variables have moment generating functions bounded by the corresponding Poisson ones. Holder across colors costs the factor h in the allowed range of y.

Write P=p_S. For P>0 use xi_0=Q xi/sqrt(P) and xi_1 its cyclic shift in an eigenbasis of the logical marginal, as in README.md. The expectations of the unique vacuum projection of Z on these vectors are exactly P and zero. In particular the second statement follows from orthogonality to xi_0 and membership in Q. The positive-product proof there gives

    |diff(Z^l)| <= (2/P) exp(-(gamma-delta)n) 4^(L l) E_tw Z^l.

In detail, for a positive ordered product Y write Y=sum_P P tensor B_P across B and the remaining wires. The contribution of I_log tensor M_P cancels because the two vectors have the same joint nonlogical marginal. With eta=exp(-gamma n) we have -eta I<=E_P<=eta I and -B_I<=B_P<=B_I. Hence -eta I tensor B_I<=E_P tensor B_P<=eta I tensor B_I, by taking the two signed tensor products and averaging. The external marginal of either vector is dominated by the original external marginal sigma divided by P, as each is obtained from xi by a B contraction divided by sqrt(P). The letter P here denotes probability in the denominator. Thus the error from a label in the difference is at most 2 eta Tr(sigma B_I)/P, equal to (2 eta/P) E_tw Y. One must keep this ordered product's actual weight until summing all labels and tuples.

Each ordered product of l input bit projections before R has at most 4^(L l) Pauli terms after V and C, and conjugation by R costs at most exp(delta n) further labels. This uses just the forward expansion of conjugation. For any positive operator Y on the full space both vector expectations are bounded by (4^b/P) E_tw Y, by expanding the B contraction in Paulis and applying Cauchy-Schwarz.

### Integer filter and choice of parameters

Set T=100(K+(b+1)h). For any integer 1<=k<=T/2 there is a real polynomial f of degree t<=C1 sqrt(T k), equal to one at zero, with absolute value at most exp(-4k) at integers from 1 through floor(T), and with coefficient sum weighted at T at most exp(C2 t). To see this start from the product of 1-x/i for i from 1 to k. For every j>=0 with v=2^j k<=T/2 multiply by

    T_m((T+v-2x)/(T-v)) / T_m((T+v)/(T-v)),
    m=ceil(6k sqrt(T/v)),

where T_m is the Chebyshev polynomial. This factor has absolute value <=1 on [0,T] and <=2 exp(-12k) on [v,T]. At an integer x>k use the largest included j with v<=x. Then x<=4v, the initial product has magnitude binom(x-1,k)<=(4e 2^j)^k and the first j+1 factors provide the required suppression. The degree bound follows by geometric summation. All roots are positive, so the weighted absolute coefficient sum equals f(-T). The initial product costs at most (2eT/k)^k and each other factor at most 14^m. Since t>=6 sqrt(T k), these give the claimed estimate.

Choose delta<=gamma/4 and k=floor(c0 n/(A L^6 J)) with c0>0 sufficiently small, independently of A>=1. For k>=1,

    Lt <= C3 sqrt(c0) n,     t<=T/(2h),     k<=c0 n.

Suppose P>=exp(-k). For 0<=l<=t use x^l<=T^l exp(tx/T) on x>=0 in the moment bound. It follows that

    |diff(f(Z))| <= (2/P) exp(-(gamma-delta)n + (log 4)Lt + C2 t + 2tK/T).

For x>T the polynomial is bounded in modulus by exp(C2 t+x/(2h)), since (x/T)^t<=exp(tx/T). On either vector the contribution there in absolute value is at most

    (4^b/P) exp(C2 t-T/(2h)+2K/h).

Both estimates are o(exp(-k)), uniformly for sufficiently small c0. For the second estimate use T/(2h)=50(K/h+b+1) and K/h>=K0 n. The vacuum difference and the approximation on the remaining integers instead give a difference at least P-2 exp(-4k)-o(exp(-k)), a contradiction. Thus P<exp(-k) for sufficiently large n when k>=1.

Finally (1) gives log p <= -k/2 + 2a n exp(-A J/2). Take A so large that

    2a exp(-A J/2) <= c0/(4 A L^6 J)     for every L>=1.

Such a choice exists because J=1+log L. This proves the result with c=c0/(4A), increasing C0 to absorb floors and bounded n. The proof works unchanged for an ensemble with common resource bounds by averaging the final inequality.

## 4. Consequences

For the operator-sound code application (README.md), this bounds the probability of Q. It implies the mean-energy statement there, since Q has probability at least 1/2 at sufficiently small energy density. Operator soundness alone does not assert spectral inclusion. To bound actual energy-measurement probabilities, use the real rational family of Wei, Han, Li and Liu, arXiv:2609.40220v1 Eq. (134), Corollary 18 and Theorem 19. Their protected low data band supplies the logical factor for linear support. Add the independent pins, cut their count at a small linear threshold, then conjugate by the site encoding E. The product projection contains the entire sufficiently low spectral band since the two pre-encoding sums commute. The large-weight estimate of README.md is unchanged. Consequently the theorem bounds the probability of measuring any energy in that band.

For fixed D and sufficiently small delta, a normalized coherent sum of preparations of this class on a common register needs exponential coefficient one-norm to reach constant probability in the protected band. Indeed the projected norm is subadditive. This does not assert a cardinality lower bound in the presence of ill-conditioned cancellations. With an explicit branch register, conditioning on an event of probability exp(-o(n)) also cannot give constant success if the unconditioned circuit is in the stated class and conditioning acts only on the discarded wires.

### Sharper mean-energy statement in the absence of a dense tail

When there is no intermediate rotation tail, the lower bound at positive energy density is L^6 >= c' n, without J. The same holds if the normalized Hamiltonian pulled back to B through R has Pauli coefficient one-norm bounded by a constant. Indeed set u=A h, dropping J throughout the construction. Every nonzero coset now has d(g|S)>2u by applying the stopping condition to a one-dimensional extension. Every deleted Pauli expectation is therefore <=exp(-A) in modulus, by the coset trace-norm estimate. The change in normalized energy is arbitrarily small for a fixed choice of A. Low original energy implies p_S>=1/2. The integer vacuum test gives a contradiction whenever n/L^6 is sufficiently large. Both final-stage models satisfy the coefficient assumption when the intermediate tail is empty, since a fixed-depth pullback leaves each local term on bounded support. The same argument works with a bounded one-norm for the pulled-back energy following the local reference decoder of the real two-body simulation.
