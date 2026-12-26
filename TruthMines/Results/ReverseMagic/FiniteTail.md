# A finite bound at the common cut for two unrestricted end circuits

Paper proof, 26 December 2026. All parameters below are finite. This replaces the compactness and the qualitative convergence of UniformCut.md and UniformTail.md by a bound on system size. The terminal circuit can act on the entire workspace and discard freely. No return test is imposed.

## 1. Statement

Write E_0(x)=x and E_{j+1}(x)=exp(E_j(x)). Logarithms are natural unless a base is given. Fix the terminal two-qubit depth d. There are constants C>=1 and e>0 and a family of real rational commuting-projector sums H_N as in UniformTail.md, all fixed before the initial depth D. The sums are frustration free with bounded locality, bounded incidence and Theta(N) terms. For 0<u<=1/4,

    N >= E_2(C(2^D + log(1+log(1/u))))   implies   Pr[H_N<=e N] < 2u.             (F1)

Here the preparation starts at zeros on any finite width, applies depth D, an arbitrary global Clifford, and depth d, then discards down to N outputs. There is no geometric restriction. The sizes are an unbounded sequence. A sequence of interleaved Cliffords and Pauli rotations in the middle with transported binary rank R costs at most a factor 2^R on the right by UniformTail.md Section 1. Mixtures are allowed.

An identical statement holds for one family of unweighted simple bipartite bounded-degree signed XX and ZZ graphs, no fields, linear edge count, with ground cost <=a and with the event that the measured average cost is <=b. The rational pair satisfies

    0<a<b<min(3a/2,1/4+a/2),    b<1/2.

In particular there are c,c',b>0 such that

    2^D <= c log log N,    R <= c (log N)^b   imply   Pr[low band] <= exp(-c' (log N)^b)               (F2)

for all sufficiently large family members. Positive constant probability with R <= c (log N)^b requires D>=log_2 log log N-O(1). These slowly growing bounds are for a single cut fixed before D under unrestricted discard. The exponential rate at a D-dependent cut in Accessible.md and the stronger quantitative results for restricted terminal models remain useful.

## 2. Fixed code and the preliminary reduction

Use Anchors.md Sections 2-3 and SwapPath.md Sections 1-4 with the unpadded positive-rate input of Wei, Han, Li and Liu, arXiv:2609.40220v1, Corollary 18, Eq. (150) and Theorem 19. The sites number n, N=sn. In the frame just before the terminal circuit B is the union of the backward cones of the outputs. Write q=s 2^d, pi=4^(-q), f=pi/4. Sample a site uniformly and then a uniform Pauli on its cone, calling the resulting row unitary M_r. Its sign on a B Pauli W is X(W,r) in {+1,-1}. The row mean K(W) is exactly the fraction of missed sites. With probability at least pi the row is the identity. A projection Q acting on B contains the energy band <=lambda n for fixed lambda>0, has a protected logical factor of dimension at least exp(rho n) for fixed rho>0, and satisfies

    K(W)>f   implies  Q W Q = I_log tensor T_W + error,  ||error||<=C exp(-gamma n).   (F3)

All constants in this paragraph are fixed before D. Use e=lambda/(2s). Suppose a preparation without intermediate rotations has low probability at least 2u. Repeat the preliminary twirl of UniformTail.md Section 2 to get a new preparation U=C'V, phi=U|0>, with initial depth D and overlap p=<phi,Q phi> satisfying p>=u.

For explicit bounds rescale H_N by a constant times n to [0,1], keeping a constant separation between the two cuts corresponding to lambda/2 and lambda. Its Pauli coefficient one-norm before the terminal circuit is bounded by a constant. Use the polynomial which at x is the probability that a binomial proportion with success probability x lies below the midpoint of the two cuts. By Hoeffding, degree O(1+log(1/u)) suffices to make this polynomial at least 1-u/4 below the lower cut and at most u/4 above the upper cut. Everywhere it lies in [0,1]. The evaluated polynomial has Pauli one-norm <=exp(C(1+log(1/u))) by the binomial theorem and submultiplicativity. Keep the span of B labels having absolute expectation at least tau=exp(-C'(1+log(1/u))), with C' sufficiently large. The deleted contribution is <=u/2. The twirled state therefore has Q weight at least 2u-u/4-u/2-u/4=u. The twirl is implemented coherently by a Clifford using fresh zeros, as in ManyStages.md. Arbitrary initial widths are still allowed.

Let G count ones on all input wires and Z=U G U*. Write theta=Q phi/sqrt(p) and sigma for the logical average of theta. Thus theta and the component vectors averaged in sigma are contractions on B applied to phi, divided by sqrt(p). Their joint nonlogical marginal on Q is identical. With L=2^D and K0=C L^4(1+log(1/u)) increased as necessary, (U3) of UniformCut.md gives

    E_tw Z <= K0 n,        E_tw exp(yZ) <= exp(2 y K0 n)  for 0<=y<=L^(-4).

Here the twirl is full depolarization on B in phi. Take y=min(1,L^(-4),rho/(8K0)) and v=rho/[8(1+L log 4+log(1/y))], decreasing v to at most one. Equations (V2)-(V4) of Accessible.md give for every B unitary M

    Tr[sigma M* 1[Z<v n] M] <= exp(-rho n/2)/p.                            (F4)

This step is uniform over the discarded width.

## 3. A positive experiment with finitely many signs

Set c=16·4^L(K0+1), A=cn and delta=v/c. The normalized count is Z/A. Decompose each individual count into B Pauli components Y_x as in UniformCut.md Section 3. The column x includes the count index and its B Pauli label W_x. Use D_x equal to the identity component of that count, extended by identity on B, and w_x=<phi,D_x phi>. The following are operator inequalities

    0<=D_x<=I,      -D_x<=Y_x<=D_x,      Y_x²<=D_x,      sum_real w_x<=A/16.   (F5)

One count has at most 4^L components, including its identity component. Keep zero weights. Add dummy columns with Y=0, W=I and D=wI, 0<w<=1, until sum w_x=A. Set nu(x)=w_x/A and a_x=<phi,Y_x phi>/w_x for nonzero weights, zero otherwise. Thus |a_x|<=1 and sum nu(x)a_x=0. Put X(x,r)=X(W_x,r).

Join columns for which the doubled input cones intersect, counting equality as joined. A dummy is joined only to itself. The closed degree is at most J=1+4^L L^4. For disjoint groups of columns with no edges across, operators commute across the groups and expectations in phi factor over the groups. Indeed before the new Clifford the components act within the forward patches through V, and each patch pulls back through V into its doubled cone. The same facts hold for the D's. Two nonadjacent columns may still have Pauli factors on B which anticommute. The full operators are what commute.

We give precise error accounting for experiments with at most T slots. The category of slot j is a column set C_j with nu(C_j)>=r0>0 and A_j=A nu(C_j). The full set is also allowed. Sample a tuple x_j in the indicated sets with no adjacent pair of positions, and signs b_j in {+1,-1}, using the positive operator weights

    product_j (D_(x_j)+b_j Y_(x_j))/2   divided by   product_j A_j.           (F6)

A state gives a finite positive measure on this data. It need not sum to one. All error bounds below include its normalization. With T>=2, define

    E = 10^4 T² J/(u A r0²).

Take n large enough that E<=1. We will impose a smaller bound later. Here are the estimates used in the proof.

1. The total mass is at most 1/u on theta, sigma and their B-unitary images. On phi the law differs, in total variation measured by the sum of absolute differences, by at most E from independent draws with column law nu conditioned on each C_j and sign mean a_x given x.
2. Given a bounded real payoff F of absolute value <=1 on the data, let O_F be the sum of its operator weights and m_F the independent mean in part 1. Then

       ||(O_F-m_F I) phi|| <= 3 sqrt(E).

   For F>=0 this yields <theta,O_F theta> >= p m_F-10 sqrt(E).
3. In any product of t<=T signs, multiply each selected sign by an arbitrary number of modulus <=1 depending on its column. On theta or sigma its measured expectation differs by at most 10 sqrt(E)/u, for E<=1, from the expectation of the corresponding ordered product of operators sum_(x in C_j) z_j(x) Y_x/A_j, where z_j are the multipliers. In particular if the category is full and z_j(x) is the conjugation sign of a fixed B Pauli M, the product is (M* Z M/A)^t. With no measurement restriction, for every t<=2T the unmeasured moment on sigma of this last variable is at most 16^(-t)/u + E for t>=1.
4. For a fixed nonadjacent column tuple the absolute expectation of a product with factors D or Y is at most product w_x divided by p on theta or sigma. If the product of the B labels of the Y factors has missed fraction >f, the difference of the two expectations is bounded by 2C exp(-gamma n) times this same bound.

Here are details. For part 4 the product is between plus and minus the product of the corresponding D's by simultaneous diagonalization across slots. Its single B Pauli factor may be given a Hermitian phase, with the remaining factor Hermitian on the exterior. The latter lies between plus and minus the product of the exterior D's, by taking a Pauli eigenvector. For an identity label take the positive representative. Now use (F3) and identical nonlogical marginals. Tensoring the compressed error with the exterior factor costs its norm times the positive exterior bound, as a two-sided order inequality. Exterior expectations on the two states cost at most 1/p times those on phi. These factor on the nonadjacent tuple. Summing (F6) over signs gives the same domination for total mass. Factorization proves the independence statement on the retained tuples.

For completeness, for any at most 2T slots the total absolute contribution of assignments with any adjacency is at most E after normalization. This holds for products of D and Y and for products of their scalar expectations. For a nonsingleton connected component of the graph on the positions, take the left and right endpoint factors in their original order. Cauchy-Schwarz and (F5) give a factor sqrt(w_left w_right). Singletons contribute w_x. For the joint bound use the product of the singleton D's as a weight in Cauchy-Schwarz. On each side use (F5) on one endpoint per component, commuting distinct components past each other. The resulting exterior products have factored expectation in phi, and the cost 1/p is paid only once. This also covers repeated indices. For scalar expectations use w_x<=1. Each nonsingleton connected component of k positions costs at most A J^(k-1) for a fixed spanning tree by bounding the geometric mean by the arithmetic mean and rooting at the charged endpoint. After division by its k denominators this is <=(J/(A r0²))^(k-1). A singleton sums to one with its own denominator. There are at most (2T)^(2l) forests of l edges on at most 2T positions, by listing the endpoints. In counting assignments for each forest we can ignore all other edges after applying the pointwise bound for its components.

The same estimate works on two tuples with an arbitrary bounded real payoff of the measured signs, with a factor at most 4^l. Indeed fix signs only for positions in nonsingleton components, of which there are at most 2l. Their individual positive factors (D±Y)/2 are contractions between zero and D, so the same endpoint estimate applies. Summing over **all singleton signs first** with the payoff gives a Hermitian operator between plus and minus the product of the singleton D's. It commutes with the other factors and obeys the same weighted Cauchy-Schwarz estimate. This holds even when the payoff couples all the signs. In particular the total collision cost is bounded by

    u^(-1) sum_(l>=1) (16 T² J/(A r0²))^l <= E.

No exponential penalty in the number of signs is incurred. Zero weights do not cause division in this argument.

For part 2 expand <phi,O_F² phi> on two tuples. In the absence of cross adjacencies the contributions equal those of independent outcomes. The other terms and omitted independent assignments have the preceding bound. The same argument compares the first moment. Expand the squared norm to get the estimate. For nonnegative F write theta=sqrt(p) phi+z with z orthogonal to phi and use positivity on z. For part 3 sum the unused signs first and move their D factors to the right on the nonadjacent tuples. Dropping all adjacency exclusions in the resulting product of Y and D costs at most E. For the unused D slots their normalized product differs from I on phi by norm <=3 sqrt(E) by the same two-tuple estimate, without any need to commute adjacent D's. It commutes with all B contractions. The ordered product on the used slots has squared norm on theta or the components of sigma bounded on average by 1/u+E, by the two-tuple estimate. Apply Cauchy-Schwarz, paying another factor at most 1/sqrt(u) to pass the estimate for the unused slots from phi to the tested state. This gives the stated bound. The last moment claim follows by dropping all dummy columns with Y=0 and summing the nonadjacent bound in part 4. Only A/16 real weight is available per slot.

## 4. A finite partition and stable even powers

Pick the following integers and small parameters. Ceil real lower bounds for integer parameters, taking the least allowed value, and use natural logs except for log_2.

    h >= 32 delta^(-2) log(128/u),    l >= h + log_2(4096/u),
    b = 1/(16 sqrt(h)),              alpha=b/32,       eps=u pi^l/2^16,
    k >= 8 l log(1/eps)/b.

The goal is one experiment with k groups of sampled columns and l independent rows. We first specify a range of even integers for the group test. Start at m_0=2. For each m_j let d_j be the least odd integer at least

    4 alpha^(-2) log(64 k(m_j+1)/eps).

Choose m_(j+1) the least even integer >=(m_j+1)d_j. Stop after J0=ceil(16/pi)+1 steps. Use m_max=m_(J0). Set

    B0 = 2^(k m_max+h+4),   eta = pi u eps/[10^4 B0 (1+k m_max)].

Partition the columns first by whether |a_x|>=alpha and, for the eligible ones, by sign. Ignore zero weights. Set zeta=pi/[16(1+k m_max)]. Write X_C(r)=E_(x|C) X(x,r). Refine eligible cells until each satisfies, for every real g of row L² norm at most one,

    Pr_(x|C)[ |E_r g(r)(X(x,r)-X_C(r))| > zeta ] <= eta.                     (F7)

This refinement has bounded entropy. In a violating cell split off a single tail of probability w>eta/2, of one sign of the indicated deviation. It is a proper nonempty part since the conditional deviation has zero mean. The gain in the mean squared L² norm of the row profiles is at least nu(C) w zeta² by the variance identity and Cauchy-Schwarz. The entropy increase is at most nu(C) w (1+log(2/eta)) by the binary entropy bound. The procedure terminates since the system is finite. Its final entropy is at most

    H0 = log 3 + (1+log(2/eta))/zeta²,

as the mean squared norm is at most one. This estimate charges even very unbalanced splits at their true probability cost. Drop eligible cells with mass below r0=exp(-H0/alpha). This drops at most alpha mass by the entropy bound. Choose k cells C_1,...,C_k independently with probabilities proportional to their retained masses. If none remain use k'=0 cells, interpreting products on them as one. Otherwise set k'=k. Use s_i for the sign of a_x in cell C_i. Repeated choices of a cell use separate slots.

For each chosen tuple of cells put B(r)=product_i |X_(C_i)(r)|. Choose j<J0 so that E_r [B(r)^m_j-B(r)^m_(j+1)]<=1/J0, using the telescoping sum. Put m=m_j and d0=d_j. This choice precedes the row and sign draws. It gives

    E_r [ B(r)^m - B(r)^((m+1)d0) ] <= pi/8.                                (F8)

The choice can depend on the tuple. This keeps the number of scales independent of k and the input depth.

For fixed cells, a subset S of their positions and any list y of t extra actual columns, put

    D(S,y) = E_r product_i X_(C_i)(r)^(m+1[i in S]) product_j X(y_j,r).

It is nonnegative. Resampling the indicated number of independent columns in each cell writes this as the mean of the missed fraction K of the product. Change the multiplicities to any integers in [m,(m+1)d0] of the same parities. The resulting mean differs by at most pi/8. Indeed the two products have the same sign wherever nonzero and their absolute values lie between the same two powers of B(r) in (F8). The extra column factors have modulus at most one. For independent draws with the changed multiplicities and the fixed extra columns y, telescope the individual factors from X(x,r) to X_C(r) under the row integral. Given all other columns, the remaining factors form a row function bounded in modulus by one. Apply (F7) to each difference and take a union bound. Outside an event of probability at most k m_max eta the total error is at most k m_max zeta<=pi/16. Thus for D(S,y)>pi/2,

    Pr[K<=f] <= k m_max eta.                                                 (F9)

No independence is assumed for the measured signs. The independence in this paragraph will be used for summing a product of the scalar weights w_x.

## 5. The matching weight and the empirical energy

For l independent rows write R for their tuple, M_R for the product of their Paulis, X_R(x)=product_r X(x,r) and Y_i=product_r X_(C_i)(r), with products over the l positions. In the experiment (F6) take

    B1 >= 64 k (m+1)² /(u eps)

blocks of d0 slots of category C_i for each tested i. Let t_i be the average over its B1 block majorities, each a sign. Define the nonnegative payoff

    W = product_i  Y_i^m t_i^m (1+s_i Y_i t_i)/2,     0<=W<=1.

Take S0 further slots from the full set. Use

    z = (1/S0) sum_(extra slots) b_j X_R(x_j),        L_h(z)=(1-z²)^h.

Here x_j,b_j are the raw column and sign of the slot. We choose S0 independently of the partition. Let H>=h be the least integer at least 64 delta^(-2) log(1/(u eps)), and take

    S0 >= 2^(16H) (H+1)^2/(u eps b²).

Use the maximum of k B1 d0+S0 over the finite scale list as T. All experiments are unnormalized as in (F6). In formulas involving E_theta or E_sigma on the data we also average over the chosen cells and rows. Write

    W_0=product_i Y_i^m (1+Y_i)/2,       P0=E_(cells,R) W_0 >= pi^l.

The lower bound comes from all rows being the identity. For any fixed vector of t_i in [-1,1], the row average of W is at most the row average of W_0. In fact the expansion indexed by S has coefficients D(S,empty)^l/2^k' multiplying numbers of modulus <=1. This uses m even. The row choices are independent of the raw experiment. Its mass on sigma is <=1+10 sqrt(E)/u by part 3 with zero used slots. Hence

    E_sigma W <= (1+10 sqrt(E)/u) P0.                                       (F10)

For the independent experiment in phi, the majorities in a category of sign s_i have error at most exp(-d0 alpha²/2) by the bounded independent signs estimate. In particular E|t_i-s_i|<=2 exp(-d0 alpha²/2). The payoff factors are (m+1)-Lipschitz in t_i on [-1,1]. Therefore the mean absolute difference between W and W_0 is at most eps.

The independent mean of z for given R is

    z_R = sum_x nu(x) a_x X_R(x) = <phi,M_R* Z M_R phi>/A >=0.

The variance is at most 1/S0. We need its mean small only on rows weighted by W_0. Since sum nu a=0, the total contribution to z_R when subtracting one from X_R on ineligible or dropped columns is bounded by 2 alpha+2 alpha. On a retained cell C let Y_C=product_r X_C(r). Then

    E_(x|C)[1-X_R(x)] <= 2 l (1-Y_C).

For nonpositive Y_C the bound is trivial. For positive Y_C the signs of the individual means multiply to one. Use a union bound for a disagreement with any of these signs and 1-|X_C(r)|<=1-Y_C. Consequently z_R>b implies a retained set of positive mass and the conditional mean over cells of (1-Y_C) is at least b/(4l). Each factor of W_0 is at most (1+Y_i)/2. Thus

    E_(cells,R) W_0 1[z_R>b] <= exp(-k b/(8l)) <= eps.

For z_R<=b we have |z|<=2b except with probability <=eps in the independent experiment, by the variance bound. On this interval L_h(z)>=1-4h b²>=63/64. Using part 2 of Section 3 on the payoff W L_h(z) gives

    E_theta W L_h(z) >= p (63 P0/64 - 3 eps) - 10 sqrt(E).                  (F11)

In this estimate the independent experiment describes the comparison in phi only. The actual theta and sigma measurements can be correlated.

## 6. Upper bound without paying for the rare masks twice

Take n sufficiently large that

    sqrt(E) <= u eps 2^(-16H-16),   exp(-rho n/2) <= u eps 2^(-16H-16),
    C exp(-gamma n) <= u eps/(100 B0).                                      (F12)

For any fixed R and cells, use the empirical energy z from the extra slots. On sigma its moment of order j<=4H differs from the corresponding moment of Z_R=M_R* Z M_R/A by at most

    10 sqrt(E)/u + 4 j²/(S0 u).

Use part 3 of Section 3 on distinct slots, and charge repeats in sampling with replacement by the union bound. The measured total mass is <=1/u and the corresponding unmeasured moment is at most 1/u+E. In particular the difference for (1-z²)^(2H) is at most

    2^(2H) (10 sqrt(E)/u + 64 H²/(S0 u)).

For Z_R use (F4) below delta. In [delta,1] the polynomial is at most exp(-2H delta²). Above one it is bounded by Z_R^(4H), whose expectation is at most 16^(-4H)/u+E. Therefore

    Pr_sigma[|z|<=delta/2] <= (1-delta²/4)^(-2H)
      [exp(-rho n/2)/u + exp(-2H delta²) + 16^(-4H)/u + E
        + 2^(2H) (10 sqrt(E)/u + 64 H²/(S0 u))] <= eps.

Here Pr_sigma denotes measured mass. Use (1-delta²/4)^(-2H)<=exp(H delta²) and delta<=1/4. On the complement L_h(z)<=exp(-h delta²/4). By (F10),

    E_sigma W L_h(z) <= (u/64) P0 + eps.                                   (F13)

We used H, possibly much larger than h, only for the upper bound. The comparison between the states below will involve the smaller degree 2h. This separation permits a row normalization as small as pi^l.

## 7. Comparing the two positive experiments

First expand the payoff in the subsets S of the k' tested positions and in powers z^t, t<=2h, keeping the observed block majorities as whole signs. The subset coefficients in absolute value sum to one and the polynomial coefficients in absolute value sum to 2^h. In taking the row mean for each term, the factor in front of the observed signs is precisely

    D(S,y)^l,                                                                (F14)

where y lists the actual extra columns drawn for that power of z. This holds before averaging the measured tuples. It uses independence of R and the raw data. The factors s_i are fixed signs. In each power t_i^m or t_i^(m+1) of an empirical majority mean, sampling with replacement can be replaced by sampling distinct blocks. In z^t use distinct extra slots as well. The resulting total error on the difference of the two expectations is at most

    (4/u) [ k(m+1)²/B1 + 2^h (2h)²/S0 ].

For the first summand perform the replacement on the matching weight with L_h still unexpanded and bounded by one. Each replacement is a difference of averages of bounded numbers. The second replacement uses the polynomial expansion of L_h and the same bound on each of the already replaced subset factors. By the choices in Section 5 this error is <=eps.

For D(S,y)<=pi/2 use the absolute bound one on the observed signs and majority products **before** expanding the majorities. The measured mass for each state is <=2 by (F12) and part 3 of Section 3. Thus this part of the difference is at most

    4·2^h (pi/2)^l <= (u/1024) pi^l.                                        (F15)

For D(S,y)>pi/2 expand each used majority on its disjoint d0 signs in the Walsh basis. Its Fourier coefficient one-norm is at most 2^d0, and only odd degrees occur by oddness. The total coefficient one-norm, including the z polynomial and subset weights, is at most B0. Each monomial uses in position i at least m signs and at most (m+1)d0 signs, of parity 1[i in S]. The positions here are tested groups, which are allowed to use the same category. All their slots are distinct.

Sum the raw measured signs for any fixed nonadjacent tuple. A used slot gives Y_x and an unused slot D_x. The resulting product has B label with missed fraction K determined by the used columns, including the t extra ones. Use part 4 of Section 3, keeping the indicator of D(S,y)>pi/2 and its power in (F14) as scalar weights. Summing absolute bounds, we may extend the positive product weights to all independent assignments, including the omitted adjacencies. Conditional on the extra y, (F9) then applies. The difference for this part is bounded by

    (2 B0/u) [C exp(-gamma n) + k m_max eta] <= eps.                    (F16)

In particular no Walsh expansion cost occurs in (F15). That is the purpose of using a stable range of multiplicities and of testing identical categories on disjoint slots. Combining (F15)-(F16) and the sampling error contradicts (F11) and (F13) because p>=u, P0>=pi^l and eps=u pi^l/2^16. This proves the finite probability statement under (F12).

## 8. Parameter sizes and graph transfer

Put x=L+log(1+log(1/u)). In this paragraph C can increase at each occurrence, depending only on the fixed family and d. The quantities c, J, delta^(-1), h, H, l, b^(-1), alpha^(-1), k and log(1/eps) are at most exp(C x). There are only J0 scales, a constant depending on d and the family alone. The recurrence gives m_max<=exp(C x) by induction. Therefore log B0 and log(1/eta) are also at most exp(C x). The quantities H0, log(1/r0), log B1, log S0 and log T are also at most exp(C x). Hence the logarithms of the required reciprocals in (F12) and the logarithm of 10^4 T² J/(u r0²) are bounded by exp(C x). These choices suffice for (F12) whenever n>=E_2(C x). All scales before this last requirement are functions of D,u and the fixed family constants only. Absorb N=sn into C. Take log(1/u)=(log N)^b for b>0 sufficiently small. The bound then holds when L<=c log log N with c>0 sufficiently small. Further decrease c to absorb 2^R and obtain (F2).

For the graph take d+1 in the code construction, the extra layer allowing any product frame. Use the same template, error and threshold choices as in UniformTail.md Section 5. The target size and graph size are within fixed factors. At zero rank the four-frame bound from CSSTerminal.md Section 4 costs at most four squared terms (sqrt(2u')+exp(-gamma' n))² if the target probability bound is 2u'. Apply (F1) with u'=u/64. Increasing C absorbs the constant scale in u, the wire ratio and the exponential remainder. Pass to arbitrary rank R by the triangle inequality before the target event, or directly on the graph event. This proves (F1)-(F2) for the graph with both cuts fixed before D,u and R.

The same construction yields low-temperature separation by the argument in StabilizerEnergy/Concentration.md Section 6 when only the commuting-projector family is used. Here (F2) gives a growing log signed cost of order at least (log N)^b in the two-ended circuit model. This is a preparation bound, with no assumption that a state of low energy can be sampled efficiently. It does not resolve quantum PCP or the unrestricted NLSS conjecture.
