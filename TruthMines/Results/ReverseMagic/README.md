# Low-energy reverse magic with unrestricted discarded workspace

## Unit clauses at maximum degree four

See DegreeFour.md, with the local expansion and port construction of UnitDegree.md and the family schedule of OneFamily.md. A fixed three-qubit decoder suffices. The decision consequence is an equivalence at constant promise parameters for arbitrary imperfect completeness. For the unconditional lower bound there is one expanding family with cuts in the triangle. The low-energy cut can still depend on the prescribed terminal depth. Claim.oneFamilyFour specifies this research target.

## A lower bound on the largest gate

BlockArity.md gives a first-prefix argument using a projection, a Choi matrix and a rank comparison. An explicit k-qubit family requires a gate on at least k/4-O(1) qubits for **exact** preparation by a single stage of disjoint arbitrary gates between two unrestricted Cliffords, at arbitrary finite discarded width. Seven stages of one-qubit gates between Cliffords suffice at polynomial total size. For any fixed target the distance is positive even allowing approximate joint return of an unused register with bounded stabilizer nullity.

## One parallel layer between two unrestricted Cliffords

Hoggar.md proves a positive error independent of width when preparing the three-qubit Hoggar fiducial by a global Clifford, arbitrary parallel one-qubit unitaries and another global Clifford with unrestricted discard. There is no angle or synthesis budget. Disjoint triples give a mean-energy obstruction. The note also proves that an exponential spectral obstruction for this model with unrestricted width is impossible for every Hamiltonian. A second construction rules out such a bound even at polynomial width for the disjoint triples.

## Adaptive stabilizer processing of entangled resources

Adaptive.md gives a bounded-degree real rational commuting-projector family with exponentially small probability of reaching a fixed positive energy cut and spending at most (1+delta)N. Charges include all qubits in fresh states of any prescribed bounded preparation depth, and the binary support dimension of an interleaved Pauli expansion on any fixed number of generators. Classical feedback, Clifford gates, Pauli measurements and stabilizer workspace are free. The constants depend on the fixed bounds. Section 2a relates the paper proof to the separate AdaptiveOverlap package for a fixed input. The existence of the Hamiltonian family and the result for fresh supplies chosen along a trajectory are paper results.

## A second-level state separation

Start with PhaseSeparation.md. Its first result is one polynomial-time specified sequence of signed flat states with an exact clean preparation by a single layer of one-qubit phases between two Cliffords and quadratic total width. At all fixed depths, shallow circuits on either side of a single global Clifford have exponentially small squared fidelity even with unrestricted discarded ancillas and a small linear additional rank budget. This is a one-way separation of A_2^CQ from A_2^QC and gives a step from level one to two in Parham, arXiv:2504.19966v2, Open Problem 5. The later approximate collapse of Folkertsma and Speelman, arXiv:2612.02413 Corollary 6.6, limits the possible all-level statement. For each prescribed terminal depth a bounded-degree commuting-projector result holds for a whole low-energy band. Claim.phaseSeparation and Claim.phaseHamiltonian are targets with paper proofs. These are compatible with easy classical sampling in the computational basis.

## Common cuts independent of initial depth

The quantitative paper theorem is in FiniteTail.md. It gives initial depth at least log_2 log log N minus a constant at constant probability, even allowing a small power of log N in transported binary rank. See Claim.finiteTail and Claim.finiteGraphTail. An independent limiting proof is in UniformTail.md. For any prescribed terminal depth there is a common family and a common positive energy-density cut such that the probability tends to zero for every fixed initial depth and bounded intermediate transported rank. There is also a simple bipartite signed XX and ZZ family with a fixed rational pair strictly inside the hard triangle and the same spectral conclusion. No size rate is used in the limiting version. See Claim.uniformTail and Claim.uniformGraphTail. UniformCut.md establishes the preceding mean statement and the compactness setup. The results below trade different restrictions for explicit or exponential rates. These late statements are research targets. The finite Lean files do not constitute a proof of the two existence claims.

## Arbitrary width with both shallow stages

Start with Accessible.md. It removes the initial width restriction in SwapPath.md. For arbitrary prescribed initial and final depths, the new target Claim.unlimitedSandwich allows the two arbitrary full-width stages to surround a global Clifford and interleaved rotations with linear transported span. It permits unrestricted discard and exponentially suppresses low-band probability. For a fixed final depth the same family works for every initial depth, with different cut and rates. Claim.unlimitedCSS gives the analogous two-body result for a simple signed bipartite graph family chosen after both depths. The accessible-volume lemma also improves the unrestricted-width depth coefficient to 1/3 at a fixed cut in the earlier one-full-layer, approximate-return and simple-graph alternatives.

The history below records different scopes of the proof. In particular the two-color proof can be skipped by reading Anchors.md Sections 2-3, then SwapPath.md Sections 2-4 and Accessible.md Sections 2-6, with the twirl and positive-product prerequisites from Exponential.md.

The same-family, coefficient-grid and idle-wire requirements for the graph proof are now specified together in Claim.commonTarget and justified in CSSTerminal.md. In the simple graph statements the triangle normalization is recorded in the paper proof. The existence of a positive preparation gap is the relevant threshold conclusion. See SimpleCSS.md Section 5.

## Prescribed depth on the whole workspace

The new paper theorem is Claim.sandwichBound. Read Anchors.md Sections 2-3, SwapPath.md and Anchors.md Sections 6-7. For any prescribed full-width terminal depth there is a bounded-degree family excluding arbitrary initial fixed depth at any fixed linear width ratio, as well as any fixed block-size product at unlimited width. Between the two stages allow an arbitrary global Clifford and a linear transported binary span of interleaved rotations. The entire workspace can be discarded except for the output. The probability of the low-energy band is exponentially small. The positive cut and rates may depend on the fixed preparation bounds. The simple bipartite two-body consequence is established for the unbounded-width block-product case. The separate full-width one-layer theorem below retains its stronger growing-depth and unrestricted-width quantifiers.

Prior work includes Li [arXiv:2603.25023](https://arxiv.org/abs/2603.25023), Theorems 1 and 2 on explicit states in both orders and ground states with a transversal-gate restriction. The existing TruthMines package UnboundedAncillaMagicHamiltonians proves in particular a fixed-state reverse-order separation at unrestricted discarded width from single-qubit product inputs. These are distinct from extensive low-energy spectral bands, unrestricted terminal workspace and a linear additional axis budget. For the code input of the present result, Theorem 19, Eqs. (151)-(152) of Wei et al. takes the isometry image to be the entire spectral projection. Corollary 18 and Eq. (150) allow positive linear cuts and logical rate. This input is used as an external theorem from the preprint in the mathematical argument. It still needs a proof in Lean for the existential claim.

This is a research and handoff branch. Its statements record successive scopes. A submission would have to isolate a nonredundant target and check the solution for that target end to end.

## Current results

The width-specific probability estimates begin in SparseMoment.md and WidthProfile.md.
The latter uses the positive logical rate in Eq. (150) of arXiv:2609.40220v1.
Read Exponential.md first for the subspace selection, whole-coset comparison
and the discrete vacuum filter. The changes replace the L^4 coloring there by
an O(L^3) bound via the number of noncommuting pairs of probes. They also give
a separate estimate for each physical workspace width. Combined.md,
CleanDepth.md, CSSTerminal.md and SimpleCSS.md give the terminal circuit
models. Their L^6 bounds remain valid, with the stronger simultaneous rates
now specified in Statement.lean. The real simple bipartite two-body family
has a constant preparation gap strictly inside the original difficult
triangle. No decision hardness or unrestricted preparation conclusion is
implied.

Paper arguments for early review. The full proof is not formalized. Statement.lean specifies the multistage bound in ManyStages.md and the stronger linear-tail result in Exponential.md. The last argument gives exponential suppression at fixed depth even with unlimited discard. The reverse-only proof below is a self-contained starting point. Encoder.lean and Leakage.lean verify the local encoder and the strict compression defect for signed shifts.

## Main extension and reading order

The main commuting-projector target is Claim.finalStageBound in Statement.lean. For every prescribed final depth d, there is a real rational bounded-degree commuting-projector family. First apply arbitrary two-qubit depth D to zeros at any finite width. Follow this by an arbitrary global Clifford and an arbitrary multistage Clifford and rotation tail with a sufficiently small linear budget of independent transported axes. Allow one further arbitrary layer on the entire width before discard **followed by** up to d arbitrary layers on the system alone after discard. Both are free of the axis budget. Low-band probability is at most B exp(-c N/((1+D) 2^(6D))) in physical output size N. The family may depend on d. For several unrestricted full-width layers see the separate theorem above with its additional conditions on the first stage. The existence application uses the real binary construction of Wei, Han, Li and Liu. The full proof is not yet formalized. See Exponential.md for the further mean-energy improvement to 2^(6D)>=c N without a dense tail.

Read this file for positive products and the protected projector, ManyStages.md for the circuit normal form and coherent twirl, Exponential.md for the new probability estimate, OutputLayers.md for local rigidity at prescribed depth, LastLayer.md for a final layer with entangled discarded wires, and Combined.md for the joint theorem using 24 Bell ports per data site. The 70-qubit site in LastLayer.md suffices when only one final full-width layer is requested. The swap example at its end explains a limitation of this method. The inequality in the next section concerns the simpler two-qubit site and no final layer.

## Terminal scratch and a simple two-body family

CleanDepth.md proves the second commuting-projector target, Claim.cleanDepthBound, on the same family. Any prescribed full-width terminal depth is allowed when checking approximate return in product bases on a circuit-dependent set of O(N) external outputs. Unchecked outputs are unrestricted. CleanCompression.lean verifies the algebraic multiplication defect and the trace identity used there.

The two-body target is Claim.simpleCSSBound. Read CSSConstruction.md for the real square construction, CSSTerminal.md for reference-sector and mediator tests, and SimpleCSS.md for removal of all repeated edges. The same measurement bound at a fixed positive threshold applies to field-free unweighted signed XX,ZZ on simple bipartite graphs. On this family the two terminal options are alternatives. Allow one arbitrary full-width layer with unrestricted discarding, or arbitrary prescribed depth on all simulator outputs after discarding. The Hamiltonian has ground energy at most a and the bound holds at b>a, with both inside the previous difficult triangle. These are hard-to-prepare yes instances. They do not imply decision hardness. Bridge.lean proves the number estimate, the effective pair identity and the local intertwining inequality for fresh isometries. The spectral and existence arguments are on paper.

## Result

Take a frustration-free qubit Hamiltonian family on n qubits with m=Theta(n) positive contractions of bounded locality and bounded occurrence. Assume the ground code has dimension at least two, distance at least delta n, and operator local testability H/m >= sigma Delta/n for constants delta,sigma>0. Here V_j is the span of code vectors acted on by arbitrary errors on at most j qubits and Delta is the sum over j=0,...,n-1 of I minus the projector onto V_j.

There is a fixed two-qubit encoding per site, with one fresh pin per site, giving a bounded-degree frustration-free family on N=2n qubits. For some epsilon>0 any preparation with energy at most epsilon n by

    |0...0> -> arbitrary two-qubit circuit V of depth D -> global Clifford C -> discard

requires D >= (log2 n)/7 - O(1), with arbitrary connectivity and any finite number of discarded qubits. The energy is the sum of terms. The bound also holds for classical mixtures with a common depth bound. For the displayed two-qubit encoder decoding is a single disjoint layer. Gates in V may include single-qubit gates. There is no restriction on Clifford depth or size.

The input exists by Wei, Han, Li and Liu [arXiv:2609.40220v1](https://arxiv.org/abs/2609.40220), Theorem 4. Theorem 4 supplies a sequence of unbounded sizes with m=Theta(n) and the growing-prime-factor property in Theorem 3. On that input their forward obstruction survives the encoding by decoding in constant depth. Thus one bounded-degree family excludes the convex hull of both orders at logarithmic depth with arbitrary discarded qubits. Compare Parham [arXiv:2504.19966](https://arxiv.org/abs/2504.19966), Open Problem 4, and Al-Ghattas, Gamarnik and Kiani [arXiv:2610.02166v2](https://arxiv.org/abs/2610.02166), Corollary 1.7, for dense random spin models with width or clean-workspace restrictions. This does not exclude an additional alternating stage or general polynomial preparation.

## Local encoding and protected space

In the computational order 00,01,10,11 let E be the following orthogonal matrix divided by nine:

    1   0  -4  -8
    8   3  -2   2
    4  -6   5  -2
    0  -6  -6   3

Put J|x>=E|x,0>. Every nonidentity two-qubit Pauli P satisfies ||J* P J|| <= eta for a fixed eta<1. Indeed the complementary block <i,1| E* P E |j,0> has nonzero determinant for each such P. If the compression had norm one, a unit input attaining norm one for J* P J would have zero complementary output, contradicting injectivity. More explicitly, for a signed shift Z^z X^x the determinant multiplied by 9^4, with rows x and columns z, has absolute values

       0 4032 2880 1152
    1035 6525 1845 3645
    2880 1152 5832 1800
    1845 3645 4797  693

where P may be multiplied by a scalar phase. Encoder.lean verifies the unitary and nonzero integer determinants. A common eta exists by finiteness and compactness.

Conjugate H on the data plus the sum of the n penalties I-|0><0| on pin qubits by the product of E. This defines the new sum H'. A site is valid in the range of J.

Choose r>0 small compared with delta and t0=floor(lambda n) for sufficiently small fixed 0<lambda<1. Thus t0<=n-1 and we require 2t0+floor(rn)<delta n. Let Q project onto the image under the encoding unitaries of

    V_t0 tensor span{basis strings with at most t0 nonzero pins}.

Three properties will be used.

1. Outside probability under Q is at most (n/(sigma m)+1) times the H' energy divided by t0+1. Indeed Delta >= (t0+1)(I-proj V_t0) by nesting, and the pin count gives the other term by a union bound.
2. The range of Q has a logical tensor factor of dimension at least two on which every compressed operator on at most rn sites acts as identity tensored with some operator. To see this, choose an orthonormal code basis indexed by i. The matrix elements between errored basis vectors F|i> and G|j> of a data operator O on at most rn sites are scalar times the Kronecker delta in i,j, since 2t0+rn is below distance. This is the protected-subsystem argument of Wei et al., Lemma 7. Taking O=I gives the same Gram matrix of error labels for every i, with orthogonal spans across i. Quotienting the null space gives the tensor factorization. Pin matrix elements and sitewise encoding preserve this property.
3. For every system Pauli P acting on more than rn sites, ||Q P Q|| <= exp(-gamma n) for some fixed gamma>0. Split by the set of invalid sites, of size at most t0. For each pair of such sets at least rn-2t0 acted sites are valid on both sides. Enlarging to the full corresponding validity sectors bounds that block by eta^(rn-2t0). Even multiplying by the square of the number of sets costs at most exp(2n h(lambda)), with h binary entropy in nats. Choose lambda so this is absorbed.

## Replacing exceptional sites and constructing two vectors

Fix a low-energy pure branch. On each site of invalid probability <=alpha, the Paulis whose absolute expectations are at least tau span the full binary Pauli space, for suitable constants alpha,tau>0. Otherwise a nonidentity Pauli R commutes with all of them by symplectic orthogonality. For the reduced state rho, Pauli expansion gives ||rho-R rho R||_1 <= 2 times 16 times tau. But validity has probability >=1-alpha on rho and <=(eta+sqrt(alpha))^2 on R rho R by splitting a purification into its valid and invalid parts. Choose alpha and then tau so these bounds contradict one another.

There are at most epsilon n/alpha exceptional sites. Swap each into the discarded register and supply two fresh zeros at its output. This only changes the final Clifford and total width. It increases energy by at most the constant incidence bound times the number replaced. Write U=C V and psi=U|0> for this modified preparation, including all discarded wires, of total width M. A basis of the system Pauli space now consists of O(n) single-site generators, each either having expectation of absolute value at least tau or acting on freshly supplied zeros. Reduced states on surviving sites did not change.

Choose epsilon small enough that p=||Q psi||^2 >= 1-1/1024, suppressing identity factors. Let psi_0=Q psi/sqrt(p) and obtain psi_1 by a cyclic shift of an eigenbasis of its logical reduced state on the protected factor. Then psi_0,psi_1 are orthogonal and ||psi_0-psi||<=1/16. Both have the same discarded state sigma', with sigma' <= sigma_0/p for sigma_0 the discarded state of psi. Indeed both vectors arise by system contractions divided by sqrt(p). Write diff(X) for the expectation on psi_0 minus that on psi_1.

## Excitation count in the Pauli orbit

Let L=2^D, G=sum_j N_j the number of input ones, A=U G U*, and W_g=U* g U for a system Pauli g. Define mu_j(g)=||N_j W_g |0>||^2 and mu(g)=sum_j mu_j(g). Up to phase W_g=V* P_g V for a tensor Pauli P_g. Use fixed circuit cones ignoring gate cancellations. Within each of h=L^4 colors of output bits their backward cones through W_g are disjoint, since each cone has size and participation at most L^2. Hence measurements within a color are independent on the zero input. For each basis generator s with large expectation, all-zero probability is at least tau^2, so each color has sum of means <=log(1/tau^2). For fresh generators mu(s)<=3.

For this fixed-threshold argument one can sharpen the single-generator mean to L^2/tau^2. Set X_j=W_s* N_j W_s and v_j=(X_j-mu_j(s) I)|0>. Each v_j has zero vacuum coefficient, and its other coefficients are supported on binary strings with all ones in the fixed cone T_j. Each nonzero string occurs for at most L^2 indices j, by choosing an occupied position. Coordinatewise Cauchy-Schwarz bounds the squared norm of the sum by L^2 sum_j ||v_j||^2 <= L^2 mu(s), since X_j is a projection. Pair the sum with the unit vector W_s* |0>, annihilated by all X_j. Its squared inner product is at least tau^2 mu(s)^2. This proves the sharper bound. We still use h=L^4 for exponential moments. The support graph has maximum degree at most L^2(L^2-1), so h colors suffice. All generator labels are modulo phase; the probabilities are phase independent.

For each j the mean mu_j(g) depends only on P_g restricted to the forward cone of j through V, of size <=L. The restriction map on Pauli labels is linear, so for this j replace g by a product of at most 2L distinct basis generators having the same restriction. Let T_j be the common backward cone of bit j through V* P V. For any prefix f, W_f* N_j W_f is a projection supported there. Splitting W_s |0> into its zero and nonzero parts on T_j gives

    sqrt(mu_j(fs)) <= sqrt(mu_j(f)) + sqrt(sum_{i in T_j} mu_i(s)).

The first part uses the norm of that projection on local zero input, and the second a union bound. Telescope from the identity and square by Cauchy-Schwarz. Upper bound the sum over the selected generators by the sum over the full basis. Every input belongs to at most L^2 cones T_j. Consequently

    mu(g) <= 2 L^3 sum_s mu(s) <= K = C0 n L^5

for a constant C0>=1. Let E_tw be expectation in the state I/2^N tensor sigma_0, the uniform system-Pauli twirl of psi. For 0<=s<=1/h, Holder across the h colors followed by independence inside each color gives

    E_tw exp(s A) <= exp(2 s K).

Indeed for each g the product of color moment bounds raised to 1/h is at most exp((exp(hs)-1) mu(g)/h). This argument controls an arbitrary finite M.

## Positive products remove the width factor

Put H_j=U N_j U*. For an ordered tuple of k indices, including repetitions, Y=product H_j is positive by commutativity. Its system Pauli expansion has at most 4^(Lk) labels, since each V N_j V* has support <=L before the final Clifford. Write Y=sum_P P tensor B_P. With B_I the normalized partial trace over the system, positivity implies

    -B_I <= B_P <= B_I.

This follows by testing the partial trace against I plus or minus P. For small site weight diff(P tensor B_P)=0 by logical protection. For large weight set X=Q P Q and A=exp(-gamma n) Q. Both A plus or minus X and B_I plus or minus B_P are positive semidefinite. Tensor them with equal signs or opposite signs, add the two products and divide by two. This yields

    -A tensor B_I <= X tensor B_P <= A tensor B_I,

including singular B_I. PositiveProduct.lean verifies this order bound from positivity of Y and the indicated bounds on X and P. Thus

    |diff(P tensor B_P)| <= 2 exp(-gamma n) Tr(sigma' B_I)
                          <= (2/p) exp(-gamma n) E_tw Y.

Summing over labels and then tuples, using positivity for each tuple separately, gives

    |diff(A^k)| <= (2/p) exp(-gamma n) 4^(Lk) E_tw A^k.

This step avoids a factor M^k. It is essential to keep the discarded-state weight of each positive product.

## Polynomial vacuum test and its tails

Set R=100(K+(N+1)h), t=ceil(4 sqrt(R)). It suffices to consider L<=n^(1/7), since otherwise the result holds already. Then t=O(sqrt(n)L^(5/2))=o(n) and t<=R/(2h) eventually. Define

    f(x)=T_t((R+1-2x)/(R-1))/T_t((R+1)/(R-1))

with T_t the Chebyshev polynomial. Thus f(0)=1, |f|<=1/32 on [1,R] by the hyperbolic cosine formula, and its roots lie in (1,R). For f=sum c_k x^k this gives sum |c_k| R^k=f(-R)<=10^t for R>=3. For k<=t use x^k <= R^k exp(t x/R) on x>=0 to get E_tw A^k <= R^k exp(2tK/R). Hence

    |diff(f(A))| <= (2/p) exp(-gamma n) 4^(Lt) 10^t exp(2tK/R).

It remains to justify that the polynomial detects the vacuum even when M greatly exceeds R. On x>R, |f(x)|<=10^t (x/R)^t <=10^t exp(x/(2h)). Each psi_i is a contraction on the system applied to psi divided by sqrt(p). Expanding that contraction in system Paulis gives squared coefficient sum <=1 by normalized Hilbert-Schmidt Parseval. Thus for positive Z,

    <psi_i|Z|psi_i> <= (4^N/p) E_tw Z

by vector Cauchy-Schwarz. Apply this to |f(A)| on A>R using 1_(x>R)<=exp((x-R)/(2h)) and the moment generating function at 1/h. The expectation there is at most

    (4^N/p) 10^t exp(-R/(2h)+2K/h) = o(1).

The vacuum projector of A is |psi><psi|, whose expectations differ by at least 1-2/256 since psi_0 is within 1/16 of psi and psi_1 is orthogonal to psi_0. Therefore |diff(f(A))|>1/2 eventually. Comparison forces Lt=Omega(n), hence L^7=Omega(n) as claimed.

All constants are independent of width. The argument uses the final Clifford exactly, and no conclusion follows for an arbitrary final non-Clifford circuit.
