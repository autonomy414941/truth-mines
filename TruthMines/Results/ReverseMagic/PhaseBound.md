# A direct fixed-depth probability bound for the signed phase construction

Paper proof, 26 December 2026. Read with PhaseSeparation.md Sections 1-3 and 5-6. This gives the complete argument for its exponential estimate without the growing-depth proofs or the two-body simulation. It applies to exact ground-state fidelity and to a positive energy density. Constants here may depend on D and d. The only code input is the binary construction in Section 2 there.

## 1. Setup

Fix the terminal depth d, put K=4^d+2 and use the site isometry of PhaseSeparation.md Section 3. There are n sites, s physical bits per site, N=sn. In decoded coordinates the Hamiltonian H is a sum of the data Hamiltonian and the commuting auxiliary tests A on pins and port pairs. Identify all these operators in encoded coordinates by the site gates. Write Q0 for the tensor of the protected data band and A<=lambda n, extended by identity on any exterior. For lambda small the band H<=lambda n is contained in Q0 by positivity. Its **containing** projection Q0 has a logical factor of dimension r>=exp(rho n), rho>0, using r in this note solely for the logical dimension, protected against any operator on a_0 n sites, with arbitrary exterior action. Protection means that compression to Q0 acts by the identity on the logical factor. No invariance of Q0 under a small operator is assumed.

For an edge i to j let Q_a be the encoded outgoing character at i in the Hadamard frame. Let P_(j,a) denote the corresponding physical singleton X or Z at j. By (L1) in PhaseSeparation.md, on the exact auxiliary space we have, for O using at most K physical bits and arbitrary exterior,

    <O> = tau(O),          <Q_a O> = w tau(P_(j,a) O),       w>0.              (1)

Here tau is normalized trace on the system followed by expectation in the exterior marginal. Indeed the incoming labels are independent uniform and the outgoing character inserts the matching incoming character in their average. The average of a majority times this character gives precisely the tie coefficient for that label. Expand in tensors across sites. In (L1) every compressed factor of O acts trivially on all outgoing registers, even at the selected character's source. An oppositely directed edge uses a distinct port. Hence contracting that pair inserts just the desired character, also if O touches both endpoints. The formula holds with just the pin and incident pair checks at the participating sites. For a contraction O in a general state each identity has additive error at most 4 sqrt(e), where e is the sum of these checks' failure probabilities. Their joint projection fails with probability at most e, so normalized projection changes expectations by at most 2 sqrt(e), and changing back the exterior marginal costs at most the same. For e>=1 use the trivial bound.

Let M be the last circuit, a depth-d unitary on the full width. Work before M on the union B of the backward cones of the N outputs. It has b<=2^d N bits. Omit every gate missed by the backward traversal from the N outputs. The resulting causal subcircuit on B has the identical action on pulled-back system operators. Use that subcircuit for M below. The pulled-back Q0 and its logical algebra act on B. Use Q for the projection there. Operators on the rest will always be tensored back as necessary.

## 2. A Pauli missing a positive fraction of cones

Fix any Hermitian Pauli P on B and put V=M P M*. If P misses the entire backward cone of a site, V commutes with every operator on that site. Suppose at least f n sites are missed, 0<f<=1. We prove that one can take lambda=c f^p with constants c,p>0 independent of f, and

    Q P Q = I_log tensor T_P + E_P,          ||E_P|| <= C exp(-c' f^(2p) n).   (2)

One can take Hermitian parts on the right. Constants may be enlarged to handle small n. The dependence on f matters below.

For each physical bit i and each R=X,Y,Z on it put L_iR=[V,R], B_iR=tau_sys(L_iR* L_iR), and B_* = sum B_iR. Here tau_sys is normalized system trace leaving the exterior operator. The support of L_iR* L_iR=2I-RVRV-VRVR is in the bit and its cone under conjugation by V. Thus there are at most K wires, with bounded participation. Positivity gives

    L_iR* L_iR <= 4^K B_iR,           0<=B_*<=12N I.                         (3)

Indeed pinching the system part of the support costs a factor at most its dimension, and each diagonal block is at most the sum of the diagonal blocks.

We need two operator inequalities. For any small fixed t_0>0 there are c_0,p>0 such that

    A + VAV >= c_0 f^p (B_* - t_0 n I/2),       V B_* V <= C_1 B_*.          (4)

The second constant C_1 does not depend on t_0. To prove the first, take any state omega and symmetrize it to omega'=(omega+V omega V)/2. Denote its exterior marginal by sigma and its auxiliary energy by e. Define b(R)^2 as the expectation of [V,R]*[V,R] in normalized system identity times sigma. At site i set d_i=max b(R) over the X and Z singletons there. Then b(Y) is bounded by the sum for X and Z. By Pauli expansion and the commutator product rule, b(Q_a)<=C d_i on the source site. Multiplication by system unitaries on either side preserves the norm used here. Also the actual squared commutator norms in omega' are at most a constant times those in this product state. Indeed on any system patch of constant size together with the entire exterior, the reduced density is at most a constant times the normalized patch identity times sigma, by the same pinching argument. The squared commutator of Q_a uses at most s K system bits, so a factor 4^(s K) suffices. Only the singleton bound K is needed when applying (1) to R and V R V.

Set R=P_(j,a). Invariance and V²=I give

    Tr omega' [V,Q_a]*[V,R] = 2 Tr omega' (Q_a R-Q_a V R V).

By (1) its real part is w b(R)^2 up to O(sqrt(e_j)), since V R V has bounded support with at most K physical bits. Sum the required local failure probabilities over all incoming edges and all a for target j to define e_j. For a precise count take one union of tests for R and V R V per edge and label. Include pins and all incident pair tests of the source, target and sites met by the system part of the singleton cone. A fixed site occurs as source or target in at most 4s l experiments. Each of its s bits belongs to at most K singleton cones by reverse propagation, with at most two choices of axis and l incoming edges per singleton. Thus at most 2s l (K+2) experiments use a given site. A pin has one endpoint and a pair test at most two. This gives sum_j e_j <= 4s l (K+2) e, including loops and arbitrary external partners. Here l is the port degree. Cauchy-Schwarz and the preceding norm comparisons give

    w b(R)^2 <= C d_i b(R)+C sqrt(e_j),    hence    d_j²<=C d_i²+C sqrt(e_j).

At missed sites d_i=0. By forward and backward vertex expansion all but eta n sites are reachable in at most m=C_eta(1+log(1/f)) steps, for any fixed eta>0. Indeed grow to half by forward expansion and then use expansion of the unreached sets in the reverse direction. Choose a path per reached site. A given site occurs in at most (l+1)^(m+1) of the paths, where l is the fixed outgoing degree. The two stages need at most 2+log_u(1/f)+log_u(1/eta) steps, with u=1+(l-2 sqrt(l-1))/(2l)>1 as in PhaseSeparation.md. Hence the factor (C(l+1))^(m+1) from iteration and congestion is at most C_eta f^(-C_0), with C_0 independent of eta. Choose shortest paths and sum using Cauchy-Schwarz to obtain

    sum_i d_i² <= 4 eta n+C_eta f^(-C_0) sqrt(n e).

Here and below the same letter C can stand for larger constants. Consequently Tr(sigma B_*)<=C eta n+C_eta f^(-C_0) sqrt(n e). Choose eta so the first term is at most t_0 n/8. Either the left side is <=t_0 n/4 or e>=c f^p n with p=2C_0 independent of t_0. Since Tr(omega B_*)<=2 Tr(sigma B_*) and B_*<=12N I, this proves the first part of (4).

For the second part, write J_i for the support bound in (3), including i. Average over the product Paulis T on the system part of J_i. For every vector x,

    ||L_iR T V x|| <= ||L_iR V T x||+2 ||[T,V]x||
                     = ||L_iR T x||+2 ||[T,V]x||.

The equality follows from anticommutation of V and L_iR. Use (3) for the first term, and expand the second by the commutator product rule. All system Paulis commute with all B_jR'. Hence the square is at most C times the sum of <x,B_jR' x> on J_i. The averaged left square is <x,V B_iR V x>. Sum over i,R using bounded participation.

## 3. Passing from energy to support

For two bounded-locality Hermitian sums G<=H' with O(n) total term norm and bounded incident norm,

    ||exp(yG) exp(-yH')|| <= exp(C n y²)

for all small y>=0. The j-th iterated commutator of H' with G has norm <=C n C_2^j j! because each added term meets the current support and increases its size by at most a constant. Therefore exp(yG) H' exp(-yG)-H' has norm O(ny). The Hermitian part of the left logarithmic derivative of the product is bounded above by O(ny) I. Integrating the differential inequality for squared norms gives the assertion. Thus the overlap in operator norm of the G band >=h with the H' band <=l_0 is <=exp(-y(h-l_0)+C n y²). Scalar shifts have zero commutators and are removed for incidence counting. Choose y<=1/(2C_2). The estimates are uniform if term and incidence bounds are uniform, even with scalar coefficients f^p in [0,1]. This uses the two spectral projectors on opposite sides. It needs no commutation between G and H'.

Take t small as specified below, then t_0 with C_1 t_0<t/2. Put F_0=1[B_*<=t_0 n], F=1[B_*<=t n]. These are exterior projections commuting with Q0. Apply the comparison to G=c_0 f^p (B_*-t_0 n I/2)-A and H'=VAV. The projection (I-F_0)Q0 lies at G energy at least (c_0 t_0 f^p/2-lambda)n, and V Q0 V at H' energy at most lambda n. Choose lambda=c f^p with c<c_0 t_0/8 also small enough for Section 1, and y a small constant times f^p. Apply the second inequality in (4) with a small fixed y for the other comparison. The sums in both uses have the required incidence and total term norm by bounded cones. This gives

    ||Q0 V (I-F_0) Q0|| <= exp(-c' f^(2p) n),    ||(I-F) V F_0|| <= exp(-c'' n).

Append one dummy per physical bit. Let S be the sum of the disjoint bit exchanges with these dummies, U_z=exp(izS), V_z=U_z V U_z*, and D_z=S-V_z S V_z. Then V_z'=i D_z V_z, and V_T acts on the dummies and exterior alone at T=pi/2. Each D_z is a sum of N terms each using at most K physical bits. Indeed the exchange equals (I+X X'+Y Y'+Z Z')/2, where primes mark the dummies, and D_z=U_z(S-V S V)U_z*. By (3) the sum of squared norms of these difference terms on a vector x is <=C <x,B_*x>. The partial exchanges commute with B_*. Hence

    ||D_z||<=2N,                ||D_z F||<=C_3 sqrt(t) n.

Define Y(z)=F V_z F_0. Its equation is Y'=G_z Y+E_z with G_z=i F D_z F skew-Hermitian and ||E_z||<=2N exp(-c'' n) by the second leakage bound at every z. Starting from Y(T), iterate the homogeneous integral equation backwards to order m=floor(a_0 n/(2K)). With g=C_3 sqrt(t) n the successive terms have norms <=(g(T-z))^j/j!. The error at zero is at most

    2NT exp(-c'' n) + (gT)^(m+1)/(m+1)! .

Indeed the differential equation for the remainder has the same skew-Hermitian generator and forcing E_z plus the generator applied to the last term. Integrate the forcing norms using the unitary homogeneous propagator. Choose t so small that Euler's number times C_3 sqrt(t) T is below a_0/(4K). The error is exponentially small, regardless of the magnitude of c''>0.

Each term through order m is in the span of operators on <=Km physical bits with arbitrary dummy and exterior action, since both F projections act only on the exterior. This span is closed under integration in finite dimension. Each such operator compresses on Q0 to the logical identity times an operator. Now V F_0 differs from Y(0) by the second leakage error. Use the first leakage error on removing F_0 between Q0 projections. Take a fixed dummy matrix element and conjugate back through M. The product with identity on wires outside B can be restricted to B by another fixed matrix element in the pulled-back frame. This proves (2).

## 4. Controlling arbitrary width by projecting the Pauli coefficients

We now fix the initial depth D as well. Put L=2^D and h=L^4. All constants may depend on L. First omit the intermediate rotations. Let the initial depth circuit produce phi from zeros and let C be the global Clifford. Use the vector space G of the 2b binary Pauli coordinates on B. A Pauli with label g pulls through C to a tensor Pauli T_g on the entire width. Phases of T_g will not matter. On the forward cone F_j of input bit j let rho_j denote the phi marginal. The image N_j of the j-th input one-bit failure projection through the initial circuit acts there and annihilates rho_j. The F_j have size <=L. Color the j's in h colors so that the joint phi marginal on the patches F_j of a color is a product. Indeed their backward cones have size and participation <=L². Color their intersection graph and pull back the observables. Each color also has disjoint F_j.

For a subspace S of G, let sigma_j(S) be the twirl of rho_j by the restrictions of T_s, s in S. Define

    d_j(g|S)=1-Tr(sqrt(sigma_j(S)) T_g sqrt(sigma_j(S)) T_g*),    d(g|S)=sum_j d_j(g|S),

using restrictions in the local formulas. By expanding the square roots in an orthonormal Hermitian Pauli basis, d is a nonnegative weighted sum of binary linear tests on G/S. In fact each nonzero coefficient commutes with every local S restriction. Twice the squared coefficient weights its anticommutation indicator against T_g. In particular 0<=d_j<=1.

Choose a real parameter z>=2 to be fixed later and set u=h z³. Start with S=0. Whenever S' contains S with relative dimension k>0 and average d(g|S) over g in S' at most uk, replace S by S'. Stop after at most 2b steps. Record the chain S_i. For its last space S the following two estimates hold.

First, for any g in S,

    sum_j Tr(N_j T_g rho_j T_g*) <= 32 u b.                                 (5)

To see this fix j. In the real Hilbert space of Hermitian matrices with trace inner product let x_i=sqrt(sigma_j(S_i)), and let E_i be the corresponding twirls, orthogonal projections with decreasing ranges. For each step put y_i=x_i-E_(i+1)x_i and z_i=x_(i+1)-E_(i+1)x_i. The y_i are orthogonal to one another and to the last x_f. Each z_i is positive semidefinite because the average of the squares dominates the square of the average and the square root is operator monotone. Write Y=sum y_i and Z=sum z_i. Since x_0-x_f=Y-Z and both endpoints have squared norm one,

    ||x_0-x_f||² = 2<x_0,Y-Z> <= 2<x_0-x_f,Y> <= 2||x_0-x_f|| ||Y||.

Each ||y_i||² is the average d_j(g|S_i) on S_(i+1). As x_f is invariant under T_g for g in S, the squared distance of x_0 to its conjugate is <=16 sum_i ||y_i||². This dominates the j-th summand of (5) because N_j x_0=0. Sum over j and use the total dimension increase <=2b.

Second, for y>=0 and q=dim(G/S),

    sum_(g+S) exp(-y d(g|S)) <= (1+exp(-2uy))^q.                             (6)

Write d(x)=sum_i w_i f_i(x) on the quotient, with tests f_i valued in {0,1}. On every k-dimensional subspace the total weight of tests nonzero there is at least 2uk, by the stopping rule. Assign costs c_i=sum_x exp(-y d(x)) f_i(x). A basis of tests can be chosen with 2u times its cost at most sum_i w_i c_i. For any nonnegative costs on nonzero tests, take a cheapest one of cost c, subtract c from all costs, and recurse on its kernel with restricted nonzero tests. The subspace condition persists. The removed weighted cost covers 2uqc, which suffices for restoring c on the resulting q basis elements including the first. This proves the assertion by induction. For H(x) the sum of basis tests, sum the tangent inequalities

    exp(-2uy H(x)) >= exp(-y d(x)) (1+y(d(x)-2uH(x))).

The correction sums to a nonnegative quantity by the cost choice. The basis evaluates bijectively on q-bit strings, proving (6).

For rho the B marginal of C phi, denote by rho_[g] its Fourier part on the Pauli coset g+S. We claim

    ||rho_[g]||_1 <= exp(-d(g|S)/(2h)).

A contraction on B projected to this coset stays a contraction, by the signed average of conjugations by Paulis in the symplectic orthogonal of S with character g. This projection is self-adjoint for the trace pairing. By duality it suffices to bound the phi expectation of T_g W, where W is a contraction in the span of T_s for s in S. Choose a color carrying at least d/h of the sum. Take the algebra given on these patches by the individual commutants of the restricted S actions, tensored with identity elsewhere. W commutes with the algebra. The restrictions of phi and T_g* phi have as densities in this algebra

    alpha=tensor_j sigma_j(S),       beta=tensor_j T_g* sigma_j(S) T_g.

For any strictly positive X in the algebra Cauchy-Schwarz after inserting the square root of X and its inverse gives

    2 |<T_g* phi,W phi>| <= Tr(alpha X)+Tr(beta X^(-1)).

Take X=alpha^(-1/2) sqrt(sqrt(alpha) beta sqrt(alpha)) alpha^(-1/2), adding a small identity to both densities and taking limits in the singular case. This bounds the modulus by ||sqrt(alpha) sqrt(beta)||_1. Schatten Hölder with exponents 4,2,4 on alpha^(1/4), alpha^(1/4) beta^(1/4), beta^(1/4) bounds it by sqrt(Tr(sqrt(alpha) sqrt(beta))). This is the product of sqrt(1-d_j) on the chosen color, as desired.

Let p_orig be the original Q probability, and P the one after keeping only the zero coset. Since Q is positive, the signed average representation gives |Tr(Q rho_[g])|<=P. Take the geometric mean with the previous trace-norm bound, sum over cosets and use (6) with y=1/(4h). It follows that

    p_orig <= sqrt(P) exp(2b exp(-z³/2)).                                         (7)

This comparison controls the cost of the projection even at exponentially small P.

## 5. A vacuum test independent of discarded dimension

The zero coset is obtained by a Clifford with fresh zeros. Use a Clifford change of coordinates on B putting S into full Pauli pairs, single Z labels and missing pairs. This is binary symplectic elimination. Preserve the full pairs. For a single Z, copy its bit by CNOT to a zero target and keep the target. For a missing pair keep half a fresh Bell pair. Swap retained wires into place and undo the coordinate change. This gives the required marginal by dephasing or depolarization in these coordinates. Every B Pauli pulls through the new global Clifford to an original T_s for s in S times a Pauli on at most 2b fresh wires. In particular the pullback of X on a copy is just X on the new target.

Call the full purified preparation U and its state xi=U|0>. Let Z be the input number of ones conjugated through U. Write E_tw for expectation in xi after fully depolarizing B. By (5), for each orbit Pauli on B the resulting count has mean <=K_0=C z³ n, with C independent of z. The same coloring works with the fresh bits as independent singletons. In a color the bits are independent Bernoulli variables after pulling through the Clifford. Hölder across h colors and exp(h y)-1<=2hy at 0<=hy<=1 give

    E_tw exp(y Z) <= exp(2y K_0)       for 0<=y<=1/h.                       (8)

For every input string x let w_x be the supremum of |<U x,X xi>|² over B contractions X. For support S_x of x let Y_x be the conjugated product of the input ones projections on S_x, with other bits unrestricted. Before the Clifford this uses at most L|x| bits. When twirling it by B Paulis, the pulled-back labels on those bits are uniform on a binary subspace. In particular the probability of the zero restriction is at least 4^(-L|x|). The conjugates are positive so Y_x is bounded by 4^(L|x|) times its twirl. This twirl acts only outside B and commutes with X. Since the projection onto U x is <=Y_x,

    sum_(|x|<v) w_x <= (4^L/y)^v E_tw (1+y)^Z <= (4^L/y)^v exp(2y K_0)

for 0<y<=min(1,1/h). The sum uses exactly one binary string per support, expanding the product of I+y times each one-bit projection. Choose v=n/z and y=v/(2K_0). The log of the bound is O(n(1+log z)/z), at most rho n/2 for sufficiently large z. Here rho is the logical rate constant of Section 1.

Assume P>0. On Q write J(A) for A on the logical factor times identity on its complement in Q, zero off Q. These operators act on B. Take r² unitaries D_j orthonormal in normalized trace on the logical factor, e.g. binary Paulis including D_0=I. The unit vectors xi_j=J(D_j)xi/sqrt(P) share the same nonlogical marginal. For any B unitary M' the linear functional A -> <U x, M' J(A) xi> has norm at most sqrt(w_x) on the operator norm ball. Its representing matrix therefore has trace norm, hence Hilbert-Schmidt norm, at most sqrt(w_x). Parseval and the previous paragraph give

    average_j <M' xi_j,1[Z<v] M' xi_j> <= sum_(|x|<v) w_x/(r P)
                                            <= exp(-rho n/2)/P.             (9)

Counting the full rank of the low-count projector would instead introduce an uncontrolled width dependence.

## 6. Masking and the polynomial comparison

Sample k independent uniform sites with replacement. Twirl on the union of their backward cones under the terminal circuit, by a uniform Pauli on those wires. Let D be this average channel on observables, with k to be chosen. It includes identity conjugation with probability >=pi=exp(-C_4 k), C_4=s 2^d log 4. Each Pauli word is multiplied by the k-th power of its fraction of missed sites. Hence (2) gives, for every B Pauli W,

    Q D(W) Q = I_log tensor T + error,     ||error||<=eta=C exp(-c' f^(2p) n)+f^k.

Here the exponent p is from (2). The mask acts on a comparison polynomial, with no assumption that a masked state passes the energy tests.

Put T_0=100(K_0+(b+1)h). For even t>=2 with t<=T_0/(16h) use the Chebyshev polynomial

    F(x) = [T_(t/2)((T_0+v-2x)/(T_0-v)) / T_(t/2)((T_0+v)/(T_0-v))]^2 .

It is nonnegative and F(0)=1. On [0,v] it is at most one. On [v,T_0] it is <=4 exp(-2t sqrt(v/T_0)) by the hyperbolic cosine formula. Indeed arcosh((1+a)/(1-a))>=2 sqrt(a) for 0<a<1. All roots are positive. Thus the sum of absolute coefficients weighted by T_0 to their powers is F(-T_0)<=14^t, since v<=T_0/2. Above T_0 it is <=14^t exp(t x/T_0).

The xi_0 expectation of D(F(Z)) is at least pi P by retaining the identity and the vacuum U|0>. For the average over xi_j, (9) handles the range below v. The range above T_0 contributes <=exp(-c_5 n)/P. To see this, every masked vector has the form X xi/sqrt(P) for a B contraction X. For any positive observable Y its expectation there is at most 4^b E_tw Y/P, by expansion of X in orthonormal Paulis and Cauchy-Schwarz. Thus the high range costs at most

    4^b 14^t exp(-T_0/(2h)+2K_0/h)/P

by (8). The bound t<=T_0/(16h) absorbs 14^t and makes the exponent negative by a constant times n.

It remains to compare xi_0 with each xi_j. Expand Z^i in ordered products of i conjugated input ones projections. Each product Y is positive since these projections commute. Write Y=sum_W W tensor Y_W on B and the exterior. There are at most 4^(Li) words because before the Clifford the product has support <=Li. Also -Y_I<=Y_W<=Y_I by positivity, taking partial trace against I plus or minus W. The identity-on-logical terms after masking cancel in the difference of expectations. Each error term E_W tensor Y_W lies between plus and minus eta times identity tensored with Y_I, by adding signed positive tensor products. The exterior marginal of either vector is bounded by the xi exterior marginal divided by P. Thus the absolute difference on D(Y) is at most 2 eta 4^(Li) E_tw Y/P. Keeping the weight E_tw Y through this sum eliminates the physical width.

Summing the products, use x^i<=T_0^i exp(t x/T_0) for 0<=i<=t, x>=0 and (8). With constants c_6,C_6>0 independent of z and f we obtain

    pi P <= 4 exp(-c_6 t/z²) + (exp(-rho n/2)+exp(-c_5 n))/P
                             + (2/P) eta exp(C_6 t).                       (10)

Here sqrt(v/T_0)>=c/z² and one can take C_6=L log 4 + log 14 + 1.

## 7. Parameter order

Take a>0 with a C_4<c_6/4, choose A so large that a A>C_6+2+c_6 and set

    k=ceil(a t/z²),       f=exp(-A z²),       t=2 floor(c_7 f^(2p) n/2).

Take c_7 sufficiently small, independently of z, so that c' f^(2p) n >= (C_6+2+c_6)t and min(rho/2,c_5)n>=(2+c_6)t, and t<=T_0/(16h). For fixed z take n>=2/(c_7 f^(2p)) so t>=2. Then k log(1/f)>=(C_6+2+c_6)t as well. Multiply (10) by P<=1 and divide by pi, using pi^(-1)<=exp(C_4+c_6 t/(4z²)). For each sufficiently large fixed z and all large n the result is

    P <= C_8 exp(-c_8 exp(-2p A z²) n/z²).

The constants here are independent of z. Since b=O(n), the loss in (7) has log O(n exp(-z³/2)). In detail p and the comparison constants in (2) are fixed first, then a,A,c_7 are fixed independently of z. The decisive ratio is bounded by a constant times z² exp(-z³/2+2p A z²), which tends to zero. Fix z sufficiently large once, so the log loss is less than a quarter of the last rate times n. This proves p_orig<=exp(-c_9 n) for all sufficiently large n (also immediate if P=0). The positive lambda for (2) is now fixed. Passing from n to N=sn, including rotations by the 2^R estimate in PhaseSeparation.md and choosing R at most a sufficiently small multiple of N proves the exponential low-energy theorem there. Neither z nor lambda depends on the width or on the attempted preparation.
