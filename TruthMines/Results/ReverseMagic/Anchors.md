# Two full-width terminal layers with unrestricted discard

Paper theorem, 26 December 2026. This addresses the encoded exchange in SimpleCSS.md. A system Pauli transported through two full-width layers need not compress to a logical identity on a low-energy band. The proof only requires this for words missing a positive fraction of the backward cones of the sites. We arrange this by a random Pauli average on the comparison polynomial, without imposing a return test or a condition on the actual output state.

## 1. Statements

Fix d >= 0. There is one bounded-degree, bounded-locality, frustration-free family of real rational commuting-projector sums on unboundedly many physical qubit counts N, with Theta(N) terms. It has the following two properties. In each part the constants may depend on the fixed preparation bounds as well as d.

* Fix an initial depth bound D and a constant w >= 1. At any width W between N and wN, start at zeros, use arbitrary two-qubit depth D, a global Clifford, and an arbitrary sequence of Clifford and Pauli rotations of transported binary span dimension r <= beta N. Finish with TWO arbitrary disjoint two-qubit layers in succession on all wires, discard, then arbitrary two-qubit depth d on the outputs. For some beta, epsilon, c > 0, measuring total energy <= epsilon N has probability <= exp(-c N) for all sufficiently large sizes.
* Instead of the depth and width restrictions in the first part, take an arbitrary product over disjoint blocks of bounded size l, each in an arbitrary pure state, at any finite width. Use the same subsequent stages, including both full-width layers. There are again constants beta, epsilon, c > 0 giving the same conclusion. This includes an arbitrary first matching with no bound on total width.

The statements allow arbitrary connectivity and branchwise mixtures. There is no test of any discarded wire. We do not assert here that the energy density cut is uniform in D,w or l. Beyond the block-product case the first statement uses the width restriction. The earlier theorem allowing one full-width layer handles arbitrary width with growing initial depth. The family here can be chosen before D,w,l and uses fixed-rational conditional correlations in place of algebraic independence.

## 2. A family with readable correlations and maximally mixed small marginals

Take n data qubits in the positive-rate, linear-barrier family from Wei et al., arXiv:2609.40220v1, Theorem 19 and Eq. (150), along the unpadded subsequence. Here n is twice the ternary block length, since one ternary coordinate is embedded in a pair of data qubits. Its linear low band contains a tensor factor of dimension at least exp(rho n), rho>0, protected from every operator on at most a_0 n data sites. Decrease a_0 if needed. Use n sites of s physical qubits each, N=sn.

Use Delta=11 independent permutations of the sites as directed edges, fixing a choice with the following expansion in both directions. Each set of size m<=n/2, together with its out-neighbors, has size at least 1.1m. For existence, a failure for a fixed size fits all images into a set of size b=floor(1.1m). A union bound costs at most

    binom(n,m) binom(n,b) (b/n)^(11m)
        <= [e^2.1 1.1^11 (m/n)^8.9]^m.

This also covers b=m (including 1<=m<=9), since containing the images in the original m vertices is one of the counted pairs. In detail use binom(n,t)<=(e n/t)^t, m<=b<=1.1m and e n/m>=1. For m<=n/2 the bracket is at most e^2.1 1.1^11 / 2^8.9 < 0.06. Summing is justified by domination by the geometric sequence 0.06^m and pointwise convergence to zero. Repeat for the reversed graph. Parallel arrows and loops use separate ports.

Set h=2^d and choose a fixed K bounding the size and participation of any cone under a depth-(2d+4) circuit, with room for one more wire. For example K=2^(2d+4)+2 works for the singletons used below. Put q=1+ceil(log_2(2s)). Each site stores one data bit and Delta incoming and Delta outgoing registers of q qubits. For each edge prepare q Bell pairs between its outgoing and incoming registers. Choose s large enough for a real rational isometry J0 of the 1+2 Delta q stored qubits into s qubits with

    J0* O J0 = tau(O) I       for every O on at most K+2 physical bits.       (A1)

Here tau is normalized trace. Use uniform coset vectors for nested binary codes with dimension difference 1+2 Delta q and lower dimension even within two of s/2-(1+2 Delta q)/2. A union bound excludes all nonzero weights <= K+2 in the upper code and in the dual of the lower code, since the stored dimension is O(log s). This gives (A1) and rationality.

Index the 2s physical generators X_j,Z_j by a. Choose distinct q-bit vectors with first coordinate 1 and let chi_a be their real Walsh characters. For each a let F_a be the diagonal sign of the majority of chi_a on the Delta incoming registers. For independent uniform incoming labels the signs have zero means and are pairwise independent. For any incoming register l,

    E chi_a(z_l) F_b = kappa [a=b],     kappa = binom(10,5)/2^10,
    E chi_a(z_l) F_b F_c = 0.                                              (A2)

The first formula conditions on a tie among the other ten votes. For the second flip the first coordinate of all labels. Write P_a for the physical generator. Choose t=1/(4s), v=2s, u=(1-t²v)/(1+t²v), z=2t/(1+t²v), and set

    J = u J0 + z sum_a P_a J0 F_a.

This is an isometry by (A1), orthogonality of distinct errors, and u²+vz²=1. Complete it to a real rational orthogonal matrix E by successive rational Householder reflections. Penalize nonzero pins by one projector per site and each failed Bell pair by one projector. Conjugate these and the data terms by the site encodings E. Write A for the encoded auxiliary sum. All desired structural assertions follow from the decoded tensor product.

On the exact auxiliary space all small marginals on at most K physical bits are maximally mixed and independent of every external system. Indeed (A1) makes the compression diagonal in the incoming labels, trivial on outgoing registers and data. Averaging those labels eliminates the linear and off-diagonal quadratic terms, with the diagonal ones returning the normalized trace. The labels are independent across the incoming halves, even for a loop.

For an edge i -> j of color l, let Q be the encoded outgoing character chi_a at i (on all s physical bits if necessary). For every O on at most K physical bits, even touching i,

    <Q O> = lambda tau(P_(j,a) O),     lambda=2uz kappa>0.                   (A3)

This is an operator identity after compression to the valid auxiliary space. One can include an arbitrary external factor in O, taking the system trace only. Indeed the encoded outgoing character preserves the pins, so it factors on the left of the small compression. A Bell pair multiplies the incoming diagonal average by the matching character on j. Now use (A2) and cyclicity of trace. For O on multiple sites, expand in simple tensors. The same identities hold under just the pin and incident Bell tests needed on the touched sites and the outgoing source. If the sum of failures of these constantly many tests is e, normalized projection changes expectations of contractions by at most 2 sqrt(e). Replacing the resulting external marginal by the original one costs at most another 2 sqrt(e). For e>=1 the bound holds trivially.

## 3. Propagation from untouched sites

Let U be the output-only circuit, M the two full layers, and W0=M P M* for an arbitrary Hermitian Pauli P. Put V=U W0 U*, leaving the external wires alone in U. Thus V is a Hermitian involution. Call a site fixed if P is identity on its entire backward cone under U M. All its physical operators then commute with V. Suppose at least f n sites are fixed, where 0<f<=1. This is a condition on a Pauli word, not on the actual preparation.

For a state omega put omega'=(omega+V omega V)/2, sigma=its external marginal and e=Tr(A omega'). Define

    b(T)² = Tr[(tau_sys tensor sigma) [V,T]*[V,T]],
    d_i = max_a b(P_(i,a)).

Here tau_sys denotes the normalized identity state and the norm is unchanged by multiplying the commutator on either side by system unitaries. A system operator on a bounded number of bits has b bounded by a constant times the sum of d_i there, by Pauli expansion, Y=iXZ and the product rule for commutators. For the actual state omega', the corresponding commutator norm is at most a constant multiple of b for all bounded-support system unitaries T under discussion. In fact the squared commutator is supported in the cones of T and its own support. On any a-bit system patch and the entire exterior the density is <=2^(2a) tau_patch tensor sigma. This follows by pinching the patch into basis coordinates, using the dimension as the pinching factor and bounding every diagonal block by sigma. The patch for Q can have up to s K system bits since Q may use the whole site. This larger pinching cost 4^(s K) occurs only in the norm comparison. The limit K in (A3) applies to the other observable R or V R V.

Use (A3) on Q and R=P_(j,a) at an edge i -> j. The symmetrization is essential. Invariance of omega' under the involution gives

    Tr omega' [V,Q]*[V,R] = 2 Tr omega' (Q R - Q V R V).

The real part of the right side is lambda b(R)² up to O(sqrt(e_j)), by (A3) on R and on V R V. Here e_j counts the local failures required for this edge and label. Only K physical bits besides Q occur. Thus Cauchy-Schwarz and the preceding domination give

    lambda b(R)² <= C d_i b(R) + C sqrt(e_j).

Taking maxima, enlarging e_j to include all incoming edges and labels, and using Young's inequality yields

    d_j² <= C d_i² + C sqrt(e_j),       sum_j e_j <= C e.                   (A4)

All constants depend only on the fixed site and terminal parameters. For a precise count take one union of tests for R and V R V per edge and label. Include pins and all incident pair tests of the source, target and sites met by the system part of the singleton cone. A fixed site occurs as source or target in at most 4s Delta experiments. Each of its s bits belongs to at most K singleton cones by reverse propagation, with at most two choices of axis and Delta incoming edges per singleton. Thus at most 2s Delta (K+2) experiments use a given site. A pin has one endpoint and a pair test at most two. This gives sum_j e_j <= 4s Delta (K+2) e, including loops and arbitrary external partners. An additive first-order bound on b(Q) alone would lose a square root at each propagation step.

Start at the fixed sites, where d_i=0. Given any fixed eta>0, after R<=C_eta (1+log(1/f)) steps all but eta n sites can be reached, using forward expansion to half the sites and reverse expansion on the complement thereafter. For each reached site choose one path of length <=R. Iterating (A4), a fixed error can occur on at most (Delta+1)^(R+1) chosen paths. More precisely, take R at most 2+log_(1.1)(1/f)+log_(1.1)(1/eta), by rounding the two stages up. Paths can be chosen simple. Iterating with one fixed C>=1 and bounding the number of possible path endpoints downstream costs at most (C(Delta+1))^(R+1) times sum_j sqrt(e_j). Thus the power C_0 of 1/f below depends only on the fixed site and circuit constants, independently of eta. Cauchy-Schwarz therefore gives

    sum_i d_i² <= 4 eta n + C_eta f^(-C_0) sqrt(n e).                    (A5)

This estimate is uniform over all terminal wiring, choices of P and arbitrary entanglement with discarded wires.

## 4. Two colors and two sides of the compression

Contract the last matching of M into cells of one or two wires. The first matching links these cells in a graph of maximum degree two. Its components are paths and cycles, including isolated and doubled edges. Partition each component into intervals. Use one interval if there are at most three cells. Otherwise use 2 floor(length/4) consecutive intervals of at least two cells, assigning up to three extra cells to the first. Color these intervals alternately red and blue. Each interval has at most ten wires. The closed radius-one neighborhoods of different intervals of the same color are disjoint. The action of W0 pulls each interval's observables back inside its closed neighborhood, since the inner matching conjugates P to a product on disjoint pairs.

For every interval containing system wires let B_i be the positive external effect of at least one failed Bell test on those wires in the following experiment. Prepare the system in Bell pairs with independent references, apply W0 with any external input, then test the pairs. Empty intervals have zero effect. The single-bit failure expectation is the sum over its X,Y,Z of the squared commutator norms in the state tau_sys tensor sigma, divided by eight. These are b(U P_j U*)² in the notation of Section 3. Each conjugate uses at most h system bits with participation at most h. A union bound over the bits in each interval and (A5) imply for the sum B over either color

    Tr(sigma B) <= C eta n + C_eta f^(-C_0) sqrt(n e).

For an arbitrary fixed theta>0, choose eta small enough. Since B<=sn I, for constants c_0,p>0 we obtain the operator inequality

    A + V A V >= c_0 f^p (B - theta n I / 2).                               (A6)

Indeed either Tr(sigma B)<=theta n/4 or e>=c f^p n. Here sigma came from omega', so Tr(omega B)<=2 Tr(sigma B) by positivity, and 2e=Tr(omega(A+VAV)). This accounts for the symmetrization in (A6).

In the Pauli expansion W0=sum_P P tensor C_P on system and exterior, each C_P is Hermitian. For every set J of intervals of one color,

    sum_{P failing on all J} C_P* C_P = product_{i in J} B_i.              (A7)

Failing means nonidentity somewhere in the indicated system interval. Its probabilities are exactly squared norms of the corresponding expansion coefficients, since the Pauli images of Bell pairs are orthonormal. The pullbacks of the tests have disjoint neighborhoods within one color. Taking the partial expectation on product Bell pairs thus gives the product of local effects on disjoint external sets. No assumption on the actual exterior state is used.

Write F_R,F_B for the external projections onto sum of red, respectively blue, effects <= theta n. They need not commute with one another. They commute with all system operators. On F_B, if P fails on j>=q_0 n blue intervals, (A7) and arithmetic-geometric mean give

    ||C_P F_B|| <= (theta/q_0)^(q_0 n/2)       when theta<q_0.

For red use ||F_R C_P|| and Hermiticity. Take q_0 small with 20 h q_0 < a_0 and theta so small that multiplying this estimate by 4^(sn) still gives exp(-Omega(n)). Consequently in F_R W0 F_B we may discard all words except those with fewer than q_0 n failures in each color, with exponentially small operator error. The retained terms touch fewer than 20 q_0 n system bits before U, hence fewer than a_0 n sites after it. Using opposite sides for the two colors avoids composing incompatible conditioning operations.


## 5. The anchored compression estimate

Use the tensor product, in the encoded frame, of the protected data band and A<=lambda_0 n, with identity on the exterior. Write Q0 for this projection. Take lambda_0=c_1 f^p with c_1 sufficiently small. For either color define G=c_0 f^p (B-theta n I/2)-A. By (A6), G<=V A V. The range of (I-F)Q0 is in the G band >=(c_0 theta f^p/2-lambda_0)n. The range of V Q0 V lies in the V A V band <=lambda_0 n. The short imaginary-time comparison of Combined.md Section 8 gives

    || Q0 V (I-F) Q0 || <= exp(-c_2 f^(2p) n).

For clarity, ||exp(yG) exp(-y V A V)||<=exp(C n y²) at small positive y by the commutator series. Both sums have O(n) total term norm and bounded locality and incidence even on the exterior. This remains true at any width, since only intervals with system wires count. Take y a small constant times f^p. The adjoint estimate holds since V is Hermitian. We can thus insert F_R on the left and F_B on the right between the Q0 projections at twice the indicated error. For example Q0 F_R V (I-F_B) Q0=F_R Q0 V (I-F_B) Q0.

Section 4 and protection of the data factor yield, in the low-band identification,

    Q0 V Q0 = I_log tensor T + E,
    ||E|| <= C exp(-c_3 f^b n),        b=2p.                               (A8)

Every retained term acts only on the indicated system sites and arbitrarily on the exterior, so the protected-factor statement follows by matrix elements on the other factors. Choose c_1 also below the data cut. The entire spectral band of total energy <=lambda_0 n is then contained in Q0. Constants in (A8) and the exponent b do not depend on f. Crucially this statement is restricted to Paulis fixing at least f n sites. A partial exchange around a collection of omitted sites cannot be assumed to satisfy (A8) with a fixed cut as f tends to zero.

## 6. Twirl the filter, without changing the preparation

Let Z be the input count of ones conjugated through the preparation up to the input of M. Write Q for Q0 pulled back through U M. All Paulis below live just before M. For k>=1 draw k independent uniform sites with replacement. Twirl on the union of their backward cones through U M by uniformly random Paulis, and average over the sites. Denote this unital, trace-preserving channel by D_k. A word having fraction x of sites fixed by the cone criterion is multiplied by x^k. The identity conjugation has probability at least 4^(-b_0 k) with b_0=4hs. Thus for every word P, after the protected identification,

    Q D_k(P) Q = I_log tensor T_P + E_P,
    ||E_P|| <= C exp(-c_3 f^b n) + f^k.                                    (A9)

For x<f take T_P=0. The twirl is applied to a test operator. No changed state is required to satisfy the low-energy constraints.

Write W for total width and assume W<=w N. Put H=1+log w, L=2^D. For some a>0 take v_0=a n/H so that the rank of 1[Z<v_0] is <=exp(rho n/2). Indeed use exp(v_0 log(e W/v_0)) as in WidthProfile.md. Decrease a to ensure v_0<=W/2. Let l>=1 and t=2l. Use the squared Chebyshev polynomial of WidthProfile.md Section 2 with T=W and v=v_0. Thus F(0)=1, F>=0, the absolute coefficient sum weighted at W is <=14^t and

    0<=F(Z)<=1[Z<v_0]+4 exp(-c_4 t/sqrt(w H)) I,   c_4>0.

Write xi for the prepared vector before M, P0=||Q xi||², and assume P0>0. Form the orthonormal frame xi_j by cyclic shifts of the logical density eigenbasis of xi_0=Q xi/sqrt(P0). All have the same joint nonlogical marginal. The expectation of D_k(F(Z)) on xi_0 is at least 4^(-b_0 k) P0 by positivity and the vacuum eigenvector xi. By averaging the trace on the frame, some other xi_j has expectation at most 2 exp(-rho n/2)+4 exp(-c_4 t/sqrt(w H)). The rank estimate is applied before twirling, using trace preservation.

Each ordered product in Z^i has Pauli expansion one-norm at most 4^(Li) 2^r. Before the Clifford it is a contraction on at most Li wires. The transported span gives at most 2^r output terms per Pauli under conjugation by the intermediate sequence, each coefficient bounded by one. There are W^i ordered products. Thus (A9) gives

    4^(-b_0 k) P0 <= 2 exp(-rho n/2) + 4 exp(-c_4 t/sqrt(w H))
        + 2 · 14^t 4^(Lt) 2^r [C exp(-c_3 f^b n)+f^k].                    (A10)

No factor for the size of the set of wire subsets is paid. This is the reason for randomizing the test and comparing the entire logical frame.

Here are uniform choices for the dependence on w,L. Put J=sqrt(w H). Take k=ceil(c_5 t/J) with c_5 small relative to c_4/(b_0 log 4), and choose

    f=exp(-C_6 L J),   t=2 floor(c_7 f^b n/L),   r<=c_7 f^b n.

Take C_6 large enough that k log(1/f) exceeds t log 14 + Lt log 4 + r log 2 + 2c_4 t/J whenever c_7 f^b n/L>=2. Then take c_7 small enough that c_3 f^b n exceeds the same expression, and rho n/2 >= 2c_4 t/J. It follows that for constants c,C>0 the probability of energy <=c f^p n is at most

    C exp(-c f^b n/(L J)).                                                 (A11)

Bounded values of f^b n/L are absorbed into C. This proves the first theorem for fixed D,w. In particular, for a fixed initial depth and w<=A (A large) all three density, span and probability-rate constants can be taken at least exp(-C' sqrt(A(1+log A))). This quantitative dependence will be useful below.

## 7. Removing the width bound for block products

Take an arbitrary product on disjoint blocks of size at most l. First retain only the backward cone of the output through M, of size <=4N. By the discarded-coordinate compression of ManyStages.md the transported rotations can be confined to this cone and at most r further wires, absorbing a Clifford on the discarded part just before M. Any irrelevant matching gates outside the causal subcircuit may be deleted. Write B for the register of b'<=4N+r wires and let rho be its marginal just after the global Clifford.

For clarity the following use of the twirl in Exponential.md has one patch for each original input block, with pure state phi_j and excitation test I-|phi_j><phi_j|. For each B label g write T_g for the Clifford pullback and

    mu_j(g)=1-|<phi_j,T_(g,j) phi_j>|².

The patches are disjoint, so all use one color. Both lemmas in Sections 1-2 of Exponential.md apply without change. In the first proof the only requirement on the excitation projection is that it annihilate the input square root. For any A>1 they give a label subspace S and the zero-coset projection rho_S satisfying

    max_{g in S} sum_j mu_j(g) <= 32 A b',
    Tr(F rho) <= sqrt(Tr(F rho_S)) exp(2 b' exp(-A/2))                      (A12)

for every effect F on B. Use u=A in those lemmas.

Call a block active if the restrictions of T_g, g in S, have a noncommuting pair. Then the mean of mu_j over S is at least 1/2. Indeed the Pauli twirl of the pure state commutes with two anticommuting involutions. Its eigenvalues have even multiplicity, so its maximum eigenvalue is at most 1/2. Its overlap with the original pure state is the mean survival probability. Thus at most 64 A b' blocks are active.

Use the coherent Clifford realization of rho_S from Exponential.md Section 3. Every B Pauli now pulls back to a T_s for s in S times a Pauli on the fresh stabilizer inputs. On every inactive original block all such restrictions commute. Measuring in a common stabilizer basis of those words does not affect the marginal on B. The conditional original input is the unchanged product of active blocks times a stabilizer on every other wire.

Here is an explicit width argument for each conditional preparation. The restrictions of the 2b' pulled-back generators to the stabilizer part span a space of dimension <=2b'. Symplectic elimination on this part alone confines them to <=2b' qubits. Their joint reduced stabilizer state is a mixture of pure stabilizers by extending its commuting group. Each component uses only the active inputs and these <=2b' wires. The generator images still realize the exact B commutation form, including signs. Extend the corresponding symplectic frame to a Clifford on the retained wires. They already contain at least b' wires, since they realize b' symplectic pairs. This produces the same B marginal after averaging the components. All subsequent operations on B can be restored, including the causal subcircuit of the two full layers. Every retained gate has both of its inputs in the previous causal cone.

This gives a convex combination of preparations at width <=C_l A N, with initial depth bounded in terms of l alone. A fixed number of qubits permits exact preparation by finitely many arbitrary two-qubit gates, uniformly in the state, and the stabilizer preparation can be absorbed into the global Clifford. Apply the first theorem to each component, with w=C_l A. The rate in (A11) is at least exp(-C_l' sqrt(A(1+log A))) for sufficiently large A. It thus dominates any fixed multiple of exp(-A/2) by taking A large. For r<=N and then for a sufficiently small positive linear span bound, (A12) proves the second assertion.

The width argument uses the block-product hypothesis. General bounded-depth circuits have overlapping cones; treating their entire interaction components as bounded blocks would be incorrect. The anchored estimate uses a cut depending on the fixed fraction f. In particular (A11) alone gives no constant-density result at unbounded w or growing D. These restrictions are separate from the one-layer result in Combined.md.
