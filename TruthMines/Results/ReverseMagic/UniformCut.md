# A common energy-density cut for all bounded initial depths

Paper proof, 26 December 2026. This addresses the dependence on D of the cut in Accessible.md. The terminal circuit acts on the entire width. The new argument is qualitative in D. It uses only fixed-order moments in an unbounded-size limit. It gives a common positive energy density in exchange for giving up the linear rotation budget and exponential probability estimate of that note.

## 1. The theorem

Fix a nonnegative integer d. There are a real rational frustration-free commuting-projector family H_N and a constant e>0, both chosen before D, with bounded locality, bounded incidence and Theta(N) terms on unboundedly many qubit counts N. For every fixed D, all sufficiently large members of this same family satisfy

    <H_N> >= e N.                                                             (U1)

The inputs are zeros on any finite width. Apply arbitrary depth D, an unrestricted global Clifford, arbitrary depth d on the entire width, then discard freely down to N outputs. Both bounded-depth circuits have disjoint one- and two-qubit gates per layer and arbitrary connectivity. Mixtures are allowed.

There is also one family of simple bipartite unweighted field-free signed XX and ZZ graphs of bounded degree and linear edge count, with fixed rational

    0<a<b<min(3a/2, 1/4+a/2),    b<1/2,

chosen before D. Its ground energy in average clause units is at most a, and every preparation in the same model has mean cost at least b at all sufficiently large sizes for each fixed D. The construction uses two additional layers for coherent local reference corrections in the proof. The physical graph is chosen with that allowance before D.

Equivalently, depth before the Clifford must go to infinity at a sufficiently low fixed energy density even with the prescribed terminal depth on all wires. The threshold for sufficiently large sizes can depend on D. The choice of family and gap can depend on d. This result by itself gives no asymptotic rate of growth of D. In particular it is not an exclusion for a family chosen before both depths. No decision complexity conclusion is drawn.

## 2. Inputs from the code and from the circuit

Use exactly the construction of Anchors.md Sections 2-3 and SwapPath.md Sections 1-4. The data input at size n is the unpadded family in Wei, Han, Li and Liu, arXiv:2609.40220v1, Corollary 18, Theorem 19 and Eq. (150). There are s physical bits at each site and N=sn. Keep the union B of the backward cones of the physical outputs through the terminal circuit. Write q=s 2^d, so |B|<=qn and each site has at most q backward wires. In this note let

    pi=4^(-q),      f=pi/4.

Retain exactly the gates met in a backward traversal from the physical outputs, as in Accessible.md Section 2. This causal subcircuit is a unitary on B. For every output operator it gives the same pullback as the original circuit, tensored by the identity off B. At each layer the omitted gates are disjoint from the current support. This remains true even if those gates touched B at a time when their wires were outside the current support. Pull back the protected projection by this subcircuit and call the resulting operator on B alone Q. Apply (S7) to this same subcircuit. It acts only on B, contains the band of energy <=lambda n for a fixed lambda>0, and has a logical factor of dimension R>=exp(rho n) for fixed rho>0. Whenever a B Pauli label misses more than f n site cones, (S7) says on Q that

    Q W Q = I_log tensor T_W + E_W,     ||E_W|| <= C exp(-gamma n).          (U2)

Here lambda and gamma are positive constants because f was fixed before D. Use the same bound for scalar phases times such Paulis. All other wires can be retained outside B with arbitrary correlations.

Suppose for a fixed D there are arbitrarily large sizes and pure preparations at sufficiently small mean energy. We allow a preliminary **change of Clifford**. The terms pulled back through the terminal circuit have bounded support and Pauli coefficient one-norm bounded by a constant depending on the family and d. Thus the sum of these one-norms is at most c_0 n. Before the terminal circuit, keep the binary span of all B labels of expectation modulus at least tau>0, and project the marginal onto this span by a Pauli twirl. The change of mean is at most c_0 tau n. Use the coherent Clifford implementation with fresh zero inputs of ManyStages.md Section 1. For fixed tau the new unitary U=C V still consists of depth D, including idle wires, and a Clifford. Write

    phi=U|0>,      p=<phi,Q phi>,       theta=Q phi/sqrt(p).

Choose the proposed threshold in (U1) and tau so small that p>=1-delta, with delta=pi/32. This uses the band inclusion and positivity. The threshold is positive and independent of D.

Write G for the input number of ones and Z=U G U*. For the full Pauli twirl on B use notation E_tw in the state phi. For constants K_0,h depending on D and the fixed parameters, uniformly in the width,

    E_tw Z <= K_0 n,        E_tw exp(y Z) <= exp(2 y K_0 n) (0<=y<=1/h).    (U3)

For clarity, each high-expectation label has mean excitation <=2 L^4 log(1/tau), L=2^D. Color the input tests by disjoint doubled cones within each color, using at most L^4 colors. The survival probability of all tests is at least tau². The Bernoulli tests within any color are independent, proving the mean bound. Use a basis of at most 2|B| such labels and the added fresh-wire generators of the coherent twirl, which cost O(1) each. For each input test its failure probability under a product of basis Paulis is bounded by twice the sum of the local affinity defects of those basis elements, as justified just below. This yields an O_D(n) total. The exponential bound follows by the same coloring and Holder, with h=L^4. One can also use the orthogonal-increments construction of Exponential.md, choosing the constant there large enough to make the local energy change small.

Here are details avoiding a per-test subadditivity assumption on excitation probabilities. On each forward patch let rho_i be the original marginal after V. In the Hilbert-Schmidt norm the distance between sqrt(rho_i) and its Pauli conjugate is sqrt(2d_i), using d_i(g|0) of Exponential.md. It obeys the triangle inequality under composition. Alternatively d_i is a nonnegative weighted sum of binary linear tests and is subadditive without a square root. The failure probability of the original input test after a Pauli is <=2 d_i by the squared distance, since that test kills sqrt(rho_i). For a single high-expectation generator, the same color independence and trace-norm fidelity of the reduced products imply sum_i d_i <= 2 L^4 log(1/tau). Indeed the squared global overlap is at most the product of the local affinities on every color by partial trace and the Schatten inequality in Exponential.md Section 2. The same estimate with the extra O(n) allowance for fresh inputs applies to all generators. This proves (U3).

Use the logical average sigma obtained by applying the R² logical Weyl unitaries to theta and averaging their densities. Each averaged vector and theta is a B contraction on phi divided by sqrt(p). All have identical joint nonlogical marginal on Q. By Accessible.md Sections 2-4 there exists v>0 depending on D such that for every B unitary M,

    Tr(sigma M* 1[Z < v n] M) <= exp(-rho n/2)/p.                           (U4)

In fact (V2)-(V4) suffice. Take y<=min(1,1/h) small and then v small so that 2yK_0+v log(4^L/y)<rho/2. No assumption of a linear width is involved.

## 3. Small components with summable weights

Let Z_i be the individual terms of Z, and write Y_u for the B Pauli components of Z_i, where u=(i,alpha). Thus Y_u is a single Hermitian B Pauli times a Hermitian operator on the rest. Set D_i equal to the identity component, and w_i=<phi,D_i phi>. We have

    0<=D_i<=I,   -D_i<=Y_u<=D_i,   Y_u²<=D_i,    sum_i w_i<=K_0 n.           (U5)

The order bound follows by twirling Z_i with the binary character, grouping positive and negative summands. If -D<=Y<=D<=I then Y=D^(1/2) T D^(1/2) for a Hermitian contraction T, by restriction to the support, so Y²<=D.

There are at most 4^L components for each i, by the Pauli expansion on the forward cone F_i through V. In the frame just before C, all components for i are supported on F_i. Indeed twirling with a character uses only Pauli conjugations in this frame. The same holds for D_i. Join two input indices if their backward cones from F_i through V intersect, counting equality as joined. This gives bounded degree depending on D only. Operators from disjoint components of this graph commute, and expectations on phi factor across such components, by conjugating back through V.

Choose a fixed c>=4^L K_0+1. Give column u weight nu_n(u)=w_i/(cn), padding by a dummy of observable zero to a probability distribution. For functions H on the columns use

    A_n(H)=(cn)^(-1) sum_u H(u) Y_u,          A_n(1)=Z/(cn).

Terms with zero weight are kept in the sum. The following facts hold for each fixed order t and uniformly over bounded column coefficients of modulus at most one. They apply to theta, sigma and phi.

* For tuples of t pairwise nonadjacent indices, the magnitude of the expectation of the ordered product of Y's is at most p^(-1) times the product of the w_i. If the product B label misses more than f n site cones, the difference between its expectations on theta and sigma is bounded by 2C exp(-gamma n)/p times this product.
* The sum of the absolute expectations for all remaining tuples, divided by (cn)^t, is O_t(1/n), even when the total number of indices is unbounded relative to n.

For the first bound the product lies between plus and minus the product of the D_i, by commutation across indices. This last product acts only on the exterior, and its phi expectation factors. Write the product as W tensor E with W the Hermitian Pauli representative of the B label. The B factors can anticommute even when the full operators commute. Include their product phase, possibly i or -i, in E. The product is Hermitian, so E is Hermitian as well. Restriction to a W eigenspace gives the same domination for E. In (U2) both terms may be taken Hermitian by taking Hermitian parts. The part proportional to I_log in (U2) has equal expectations, and the error costs at most the stated amount by tensor order and exterior domination. This proves the first fact.

For the second, group positions by connected components in the tuple. A singleton contributes w_i. In each nonsingleton group use the leftmost and rightmost factors as endpoints, with all interior factors contractions. Moving different groups past each other and using Cauchy-Schwarz gives the bound

    p^(-1) product_singletons w_i product_nonsingletons sqrt(w_left w_right).

Indeed the commuting singletons together are bounded on both sides by the product D of their D_i. Use D^(1/2) on the two sides with an intervening contraction. The endpoint squared norms are bounded using (U5). The resulting products of D_i, one endpoint per component and all singletons, commute with the B contraction and have factored phi expectations. In each connected group the total of its weights over assignments is O_t(n), since sqrt(w_i w_j)<=(w_i+w_j)/2 and after fixing one endpoint there are boundedly many extensions. This also covers repeated indices and arbitrarily many zero weights. For at least one adjacency the number of groups is at most t-1. This proves the assertion.

Consequently for products of the A_n, every interchange of factors costs o(1) in these moments. On phi the moments factor up to o(1), by the same argument and the independence on separated indices. For the scalar products of single expectations the discarded tuples obey the same estimate. All constants at a fixed order may depend on D. There is no exchange of a growing order with the size limit.

## 4. Compactness of the sign matrix and the moments

Take a random row r by choosing a uniform site followed by a uniform Pauli M_r on its backward cone. For each column let X_n(u,r) in {+1,-1} denote the conjugation sign of Y_u by M_r, using +1 on the dummy. For any tuple,

    K_{n,t}(u_1,...,u_t) = E_r product_j X_n(u_j,r)

is exactly the fraction of site cones missed by the product label. Every such K is nonnegative. At least a fraction pi of the rows are identically one, because the identity Pauli is available on each cone.

Here are details of the limit construction. All column and row L² spaces use their indicated probability laws. Refine nested finite partitions of the columns so at level l the matrix X_{n,l} of cell averages in u satisfies

    ||X_n-X_{n,l}||_(L²(rows) -> L²(columns)) <= 2^(-l).                   (U6)

The numbers of cells at each level are bounded independently of n. In fact if the target eta is missed, choose a real row function g of L² norm one witnessing the failure. Quantize X_n g, whose values lie in [-1,1], into intervals of length eta/2 and refine. Its squared projection gain exceeds eta²/4 and hence so does the squared Hilbert-Schmidt gain for the conditional matrix. The latter total is at most one. This finite procedure works at each level, starting at the preceding partition. Set the averages on null cells to +1 on identity rows and to zero otherwise. Pad the refinement tree by empty cells to fixed branching numbers.

On a subsequence the column paths have a limiting probability law nu on the infinite path space. Simultaneously the joint array of row cell averages in [-1,1], including a marker for the identity rows, has a limiting law mu. This is sequential compactness on countable products of compact metric spaces. Write x for a path and r for such an array. The average identities between successive levels pass to the limit by convergence of the cell masses. For mu-almost all r the cell averages X_l(x,r) form a bounded martingale in x. They converge in L²(nu times mu) to X(x,r) in [-1,1]. On the identity marker of mass at least pi this is one almost everywhere.

For every fixed t the limiting kernel is

    K_t(x_1,...,x_t)=integral product_j X(x_j,r) dmu(r).

To justify use of this kernel in bounded moment tests, replacing X_n by X_{n,l} in K_{n,t} costs at most t 2^(-l) in L² of independent columns. Telescope one factor at a time. With the other columns fixed their signs or cell averages give a row function of norm <=1, so (U6) applies. The finite-level kernels converge on all cells of positive limiting mass. Passing l to infinity gives K_t in L². In particular K_t>=0 almost everywhere. The same approximations apply to any fixed Lipschitz function of the kernel. For clarity, take any two kernels F,G bounded by one and a product of bounded cylinder tests of modulus at most one. In a normalized moment sum of Section 3, replacing F by G changes each expectation by at most

    p^(-1) ||F-G||_(L¹(nu_n^t)) + O_t(1/n).

Sum the separated tuples by their product weights and the remaining tuples by twice the adjacency estimate. In particular zero-weight columns cost nothing in the first sum. This justifies use of independent column sampling for kernels while retaining all ordered tuples in the observable moments.

Pass to a further common subsequence on which p converges to p_* and every ordered moment of the A_n on cell indicators converges on phi, theta and sigma. There are only countably many such choices. The normalized limits are commutative positive functionals by Section 3. They are represented by random real functions b(x) with |b|<=1 almost everywhere, meaning that a cell observable has random value integral_cell b dnu. On phi denote the function by a, on theta by b_0, and on sigma by b_1. The first function is deterministic by factorization. These representations can be on separate probability spaces. Here is the bounded moment argument.

For any real cylinder function H, the limiting 2k-th moment of the associated variable is bounded by

    p_*^(-1) (integral |H| dnu)^(2k).

For positivity and commutativity take actual ordered polynomials and adjoints before passing to the limit. In the polynomial inner product, multiplication by a cell variable of mass m is a bounded self-adjoint operator of norm <=m. Indeed for a fixed polynomial P, Cauchy-Schwarz bounds the 2k-th moment weighted by |P|² by the square root of its 4k-th moment times the square root of the fourth moment of P. Repeated Cauchy-Schwarz, or log convexity of even moments, bounds the squared norm of the variable times P by m² times the squared norm of P after taking k to infinity. This also respects null vectors. The commuting bounded operators give the joint probability laws by the spectral theorem, consistently for all cells. Almost surely the values are additive under refinement and bounded in modulus by the cell masses. Dividing by the masses and taking the bounded martingale limit gives the asserted measurable b. All equalities of fields below are modulo nu-null sets.

The law of b_0 has an atom of mass at least p_* at a. In fact any fixed polynomial in these observables, applied to phi, differs in norm by o(1) from its value at a times phi. For theta, testing the squared norm against phi therefore gives expectation at least p_* times the squared modulus of that value in the limit, since <phi,theta>=sqrt(p). Polynomial approximation on the compact boxes and then consistency across the countably many cells give the atom. Also integral a dnu=0 since Z phi=0.

The following two consequences will be used.

1. For nu^t-almost every tuple with K_t>f,

       E product_j b_0(x_j) = E product_j b_1(x_j).                        (U7)

   Indeed multiply the difference of the finite ordered product expectations by (K_{n,t}-f)_+ and by arbitrary cylinder indicators of the individual columns. Summing with normalization (cn)^(-t) gives o(1) by (U2) and Section 3. Replacing the kernel by cell averages costs at most a constant times t 2^(-l) plus o(1) by the domination in Section 3. This is exactly why the weights w_i were used. Now pass first to the size limit for each level, then to the level limit. The cylinder rectangles determine the integrable function (K_t-f)_+ times the difference in (U7), giving the claim.

2. The spectral measure of Z/(cn) in the row-averaged states M_r sigma M_r* converges to the law of

       integral X(x,r) b_1(x) dnu(x),                                      (U8)

   with r independent of b_1. This follows by the identical kernel calculation with K_{n,t} in place of (K_{n,t}-f)_+, without taking a difference. The spectral supports can be unbounded as the width grows. The second moments give tightness and the bounds on all higher even moments give uniform integrability of every fixed power. Every weak subsequential limit therefore has the displayed moments. It is supported on [-1,1] by the bounds on its even moments and is unique there by polynomial approximation. This proves weak convergence. By (U4) this law gives zero mass to a neighborhood of zero. For instance the open interval (-v/(2c),v/(2c)) has vanishing mass.

## 5. Repetition, absolute values and signs

This step recovers the atom using only (U7) and the positive mass of identity rows. It is essential to justify repeated arguments in (U7), which initially holds only for independent paths, possibly from a nonatomic law.

For independent paths x_1,...,x_k and positive integers m_i write

    D_m = integral product_i X(x_i,r)^(m_i) dmu(r).

For almost all such tuples, whenever D_m>f the two fields have equal expected products of b(x_i)^(m_i). To see this, replace each occurrence by an independently resampled point in the level-l cell of its original path. At every finite level the joint law is absolutely continuous with respect to the full product path law, so (U7) applies. For any of the bounded fields X,b_0,b_1 the mean square change per occurrence tends to zero by martingale convergence, integrating also over its auxiliary randomness. The kernels and expected products thus converge in L¹ by telescoping. Multiply the equality by the positive part of the excess over f and take the limit. This proves the repeated-argument assertion simultaneously for countably many multiplicities and subsets of the k paths.

All even multiplicities have D_m>=pi. Thus the joint distributions of absolute values at any fixed number of independent paths agree, by polynomial approximation in the squares, including all subsets.

For a fixed k-tuple of paths and S a subset of its indices put

    E_x={r : |X(x_i,r)|=1 for all i},
    d_S=integral_(E_x) product_(i in S) X(x_i,r) dmu(r).

These numbers are nonnegative for almost all tuples, since the repeated kernels are nonnegative and converge to d_S as all m_i grow with parity odd exactly on S. Nonnegativity of the repeated kernels follows by the resampling argument as well. For N_0>=1 and m_i=2N_0+2r_i+1[i in S], r_i>=0, one has

    |D_m-d_S| <= integral_(E_x complement) product_i |X(x_i,r)|^(2N_0) dmu(r).

This tends to zero by dominated convergence, uniformly in the independent choices of the r_i. If d_S>f then all sufficiently large multiplicities with this parity have identical field moments. Consequently on any event prescribing nonzero absolute values at all k paths, the signed moments product_(i in S) sign b(x_i) restricted to that event agree for b_0 and b_1. Indeed on the cube of squared magnitudes, weight the difference of signed measures by the product of the absolute values raised to sufficiently large fixed powers of the prescribed parities. All polynomial moments vanish. The weight is nonzero in the positive orthant. This proves the assertion even at atoms and does not divide by any uniform lower bound on |b|.

Sample k independent paths under nu. First use the preceding argument only on the subtuple where a(x_i) is nonzero, of length k'. This is legitimate simultaneously for all subsets since k is finite. Relabel that subtuple, use its event E_x and put s_i=sign a(x_i). For each field b_j consider the probability, over that field and an independent r, of the event

    |b_j(x_i)|=|a(x_i)|,     r in E_x,     sign b_j(x_i)=s_i X(x_i,r)
                                  for all i.

Expand the sign comparisons as the product of (1+s_i X(x_i,r) sign b_j(x_i))/2. The subset S coefficient after row averaging is 2^(-k') d_S times the product of the corresponding s_i. For d_S>f the contribution is the same for both fields. The sum of the absolute differences of all other contributions is <=2f. The probability for b_0 is at least p_* pi by the atom and the identity rows. Thus for b_1 it is at least p_* pi-2f, uniformly in k', including the empty subtuple where the event is certain. On the remaining coordinates b_1 vanishes jointly with probability at least p_* by equality of the finite-dimensional absolute-value laws and the atom for b_0. A union bound gives probability at least p_* pi - 2f - (1-p_*) of matching X(x_i,r)b_1(x_i)=a(x_i) at all k paths.

Average over the paths. Conditional on the field and the row the matching probability is the k-th power of the measure of matching paths. Taking k to infinity gives probability at least

    p_* pi - 2f - (1-p_*) > 0

the integrand in (U8) equals a almost everywhere. Its integral is zero. This contradicts (U4) and proves (U1), including unrestricted finite width. The proof only needs lambda at f=pi/4. No step sends f to zero as a function of the initial depth.


## 6. Coherent reference correction for the simple graph

The additive four-frame estimate of CSSTerminal.md is useful with a vanishing probability. Here the conclusion is a mean bound, so the following different transfer is needed. Apply (U1) with terminal depth d+2 on t physical target bits. Fix a positive rational e no larger than its lower bound. Use the same fixed grid for all t by the finite template argument of CSSTerminal.md. Choose the square, bridge and reference parameters in SimpleCSS.md with energy error zeta<e/16. Denote the integer multiplier by M, the scalar shift by C t, and the final number of edges by C' t.

Make the two reference graphs large enough to choose, for each physical target bit, one distinct reference bit of each color. These can be additional vertices reserved before setting the part sizes. Require expansion at least 1+M(Delta+1), where Delta bounds the original target incidence. The explicit simple construction in SimpleCSS.md Section 6 gives this by increasing its constant. Pad with extra ferromagnetic edges as there. These are fixed choices before D.

Let T be the total clause sum. In reference sector r with k_r minority signs and majority pair g, (4) of CSSTerminal.md, after dropping all mediator number penalties, now gives

    (T_r-C t I)/M >= F_g* H_t F_g + (Delta+1) k_r I - zeta t I.

The expansion pays for every minority field, at most one per port, and the larger residual follows by its choice. On a target bit perform the frame correction controlled by its two reserved references in their own X or Z eigenbases. The unitary W is implemented in two disjoint-pair layers, one per color, with no measurement. For a given r it is a product W_r agreeing with F_g on all but at most k_r target bits, up to phases. Only Delta k_r terms of H_t can change and each difference has norm <=1 as a difference of effects. The preceding bound therefore implies the full operator inequality

    (T-C t I)/M >= W* (H_t tensor I) W - zeta t I.                           (U9)

Both sides are block diagonal in the reference basis even on superpositions of reference sectors. Append W to the proposed simulator preparation and discard freely down to the t target wires. By (U1) this gives expected T/(C't) at least (C+M(e-zeta))/C' eventually for each fixed D. The aligned-sector completeness construction gives ground energy at most (C+M zeta)/C'. Thus take a=(C+M e/8)/C' and b=(C+M e/4)/C', increasing C and C' in the order of SimpleCSS.md to meet the strict triangle inequalities. Extra field pairs and reference padding leave (U9) valid. The degree and size constants are fixed before D.

## 7. Scope

This is a paper argument for Claim.uniformCut and Claim.uniformCSS. The new ingredients are the summable weights on input components, compactness of the sign matrix with ordered moment domination, recovery of the vacuum atom using even repetitions and a finite sign expansion, and (U9). Only (U4) uses positive logical rate. This result and the fixed-D exponential theorem have different strengths. Neither supplies a single family valid for all final depths, rules out all low-energy polynomial circuits, nor establishes or refutes constant-gap QMA hardness.
