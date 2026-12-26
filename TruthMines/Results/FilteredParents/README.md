# A gap obstruction with arbitrary Clifford decoding and no bound on the discarded register

Paper proof, 26 December 2026. This is a preparation result. It leaves the general quantum PCP conjecture and NLSS open. It does not assume a history state, a clock, geometry, or a depth bound on the initial state. It does require a **unique**, frustration-free ground state for the source Hamiltonian. A general stabilizer state need not admit such a local parent.

## 1. Statement

There is a fixed family of bounded-degree, bounded-locality commuting projector Hamiltonians on N qubits, with real rational entries, zero ground energy and a linear number of terms, on an unbounded sequence of sizes. Normalize by the term count. One fixed positive threshold e works below.

* Start with the unique zero-energy unit vector of any sum of positive contractions. Each term has support on at most k qubits and meets at most g terms counting itself. Take k,g at least one. Write Delta in (0,1] for a lower bound on the spectral gap of this **sum**, in the same units as the individual norm bound. The width is any finite W >= N. The terms need not commute.
* Apply any global Clifford and keep N wires. For fixed k,g the probability of measuring energy <=e is at most

      C exp(-c Delta log N).                                                (1)

  Here C,c>0 are independent of W and Delta. An additional sequence of Cliffords and Pauli rotations of transported binary span dimension r costs at most a factor 2^r. There is no limit on the number or angles of rotations. The same estimates hold on mixtures under branchwise bounds.

In particular, a constant success probability at r=0 forces gap O(1/log N). At constant source gap even r=o(log N) gives vanishing success. Any fixed-depth circuit before the global Clifford is free, since conjugating the source terms changes k,g by constants. The target has a polynomial-size preparation of a ground state. Thus in particular there can be no general compiler encoding outputs of polynomial-size circuits into such uniformly gapped parents with constant probability of low target energy after Clifford decoding, even with arbitrary padding and garbage. Uniqueness and the gap concern the parent, not the target. No reduction from arbitrary polynomial preparation to these parents is known here.

One may also take as target the simple bounded-degree bipartite XX,ZZ graphs of Section 8 with ground density <=a and the event of energy density <=b, for one pair of constants strictly inside the CSS triangle.

## 2. Protected band used in the proof

All that is needed first is a projection Q containing the band of target energy <=2e, carrying a tensor factor of dimension l>=2. For every system Pauli W, on Q its compression has the form

    I_l tensor B_W + E_W,      ||E_W|| <= exp(-gamma N),                     (2)

with Hermitian summands. The target is a normalized average of bounded-locality effects. The following construction gives these data.

Use the binary quantum Tanner codes of [Golowich and Kaufman, ITCS 2024, Corollary 11 and Theorems 12, 13, 16](https://doi.org/10.4230/LIPIcs.ITCS.2024.54), with the unequal local rates of phase-separation.md Section 2. The external input is positive dimension, bounded weights and degrees, linear check count and small-set boundary and coboundary expansion. On n data qubits every sequence of one-qubit Pauli changes from identity to a nontrivial logical Pauli crosses syndrome weight >=c0 n. Indeed one CSS component must leave the stabilizer row space and have zero final syndrome. Up to a small linear distance from the row space, applying expansion to a minimum representative lower bounds syndrome weight by a constant times that distance. Distance changes by at most one.

For completeness, take all occurring syndromes of weight <=a0 n and join them by every Pauli move of weight <=b0 n. Choose 2a0+b0*incidence < c0. The product on any closed walk is a stabilizer up to phase. Its intermediate syndromes relative to the start have weight <=2a0 n and refining one edge to single-qubit moves adds at most b0 n times the incidence. The barrier rules out a nontrivial logical product. Each syndrome sector is a Pauli translate of the code, as is seen by expanding a nonzero map between sectors in Paulis and projecting onto the two syndromes. Transport one code basis along paths in each component. Every such small move acts as the identity on the logical factor times a syndrome matrix, including the case of zero compression. This is the binary protected-band argument of [Wei et al., Lemma 20](https://arxiv.org/abs/2609.40220).

Prepend a pinned zero to each data bit, add its one-bit number penalty, and conjugate each site by the orthogonal matrix

    1/33 [ 10    6  -28  -13 ]
         [  6   30    3   12 ]
         [-28    3  -14   10 ]
         [-13   12   10  -26 ] .

For its first two columns J, every nonidentity two-bit Pauli P has ||J* P J|| <=32/33. See checks/parent_site.py for all fifteen integer tests. Use for Q the conjugated product of the protected sector and the pin subspace of weight <=a1 n. It contains the required spectral band for sufficiently small fixed e. A word touching <=b0 n sites obeys the exact conclusion by the small-move property and linearity. For a word touching more sites, between any two allowed pin strings at least (b0-2a1)n active sites have both pins zero. The norm of this block is at most (32/33)^((b0-2a1)n). The number of pin strings is at most exp(n h(a1)), with h binary entropy in nats, so the full block norm decays exponentially for sufficiently small a1>0. Here N=2n. A CSS codeword, extra zeros, and the fixed site unitaries give the stated preparation.

## 3. Reducing to large Pauli expectations

Use r=0 for now. On the N retained wires take the binary span of Pauli labels whose absolute expectations are >=tau=N^(-1/16). Keep just its coefficients by twirling over its symplectic orthogonal. This changes the low-event estimate as follows. A polynomial taking the probability that a binomial proportion with mean x is below 3e/2 has error <=N^(-a) on the two intervals [0,e] and [2e,1], and values in [0,1] elsewhere. Take degree ceil(C_e a log N), by Hoeffding. The Pauli coefficient one-norm after evaluation on the target is <=C_1^degree by locality, submultiplicativity and the binomial theorem. Choose fixed a>0 sufficiently small so tau times this is <=N^(-a) eventually. If the original probability was u, the new Q probability p satisfies p>=u-3N^(-a).

Implement this twirl coherently by a Clifford using O(N) extra zeros. Put the label space in symplectic normal form, keep its full pairs, retain a fresh computational copy instead of the original bit for a single Z, and substitute one half of a fresh Bell pair for a missing pair. Undo the coordinate change on the retained register. This gives the prescribed marginal by checking Pauli coefficients. Use the original parent on the old wires and number penalties on the new zeros. Write H for this extended source, v for its ground vector, C for the new global Clifford, phi=Cv, G=C H C*. The retained register is B. There is a basis of its 2N Pauli labels such that when pulled back each member either has expectation of modulus >=tau in v or acts only on fresh wires. Indeed extend a basis selected from the high labels by X on each copy and X,Z on each fresh half in normal coordinates. Their pullbacks in the latter cases use only fresh wires. This is the replacement of ManyStages.md. In particular Delta is still a gap lower bound.

## 4. Controlling the energy of every word in the resulting span

Write H=sum_i h_i on patches S_i. For any high basis member pulled back as U put w=Uv. Given any list of effects A_i on S_i put p_i=<A_i>_v and q_i=<A_i>_w. For real y_i and A=sum y_i A_i,

    Delta Var_v A <= <A H A>_v <= g^2 sum_i y_i^2 p_i.

In each h_j^(1/2) A v only intersecting patches survive. Use Cauchy-Schwarz on at most g terms, A_i^2<=A_i, and count intersections again. The analogous estimate holds for w with U H U*. Set y_i=(p_i-q_i)/(p_i+q_i), zero at a common zero, and T=sum y_i(p_i-q_i). The difference of the two means times |<v,w>| is at most the sum of the two standard deviations, by inserting the cross matrix element. Thus tau^2 T^2 <=2g^2 T/Delta. In particular

    sum_i (sqrt(p_i)-sqrt(q_i))^2 <= 2g^2/(Delta tau^2).                    (3)

For **any** pulled-back B word V, restrict to each original patch separately. A basis of the restricted binary space uses at most 2k of the high generators because the other generators act only on fresh wires. Express V there as a product of this many distinct selected members. Telescope the square roots of expectations of h_i, conjugating by successive prefixes from the zero starting value. For any one basis member apply (3) with A_i the prefix conjugate just before its use at i, zero if unused. The choice of prefix may depend on i. Cauchy-Schwarz within the telescopes costs 2k. The O(N) fresh tests each cost at most one. Hence uniformly

    <V H V*>_v <= C_2 N^(9/8)/Delta.                                        (4)

All constants from here may depend on k,g and the fixed target. No factor involves the total number of source tests.

## 5. Absolute moments with noncommuting tests

Fix V from (4). For any pairwise disjoint collection of its conjugated tests put A equal to their sum and m_j=<A^j>_v. Let A_i be the part meeting original patch i. Since the summands of A commute, for q>=1,

    Delta (m_(2q) - m_q^2) <= sum_i || h_i^(1/2) (A^q-(A-A_i)^q) v ||^2
                            <= g^2 q^2 m_(2q-1).

Indeed A-A_i commutes with h_i, each A_i<=g I, sum A_i<=g A, and the scalar power difference is at most q A_i A^(q-1) in their simultaneous spectrum. Cauchy gives m_q^2<=m_1 m_(2q-1). It follows that m_(2q) <= (m_1+g^2 q^2/Delta)^(2q), by monotonicity of probability Lp norms. Thus all moments through t>=1 are bounded by the corresponding powers of

    L_t = C_3 (N^(9/8)+t^2)/Delta.                                          (5)

The sum over all ordered disjoint lists of length h<=t of their product expectations is at most (4g L_t)^h. Independently mark tests with probability 1/(2g) and keep marks with no marked neighbor. A specified disjoint list survives with probability at least (4g)^(-h), by the union bound for one neighborhood and independence of the original marks on the union (or (1-1/(2g))^g >=1/2). On a surviving set all products are positive, so the h-th moment counts at least these distinct lists.

Expand G^t into ordered test products Y. On the t positions draw edges for intersecting original patches. Let B1 and B2 be products of the first and last tests in each connected component, respectively, in the Clifford frame. Put D=(B1+B2)/2. Then

    -D <= Re(zY) <= D   for |z|=1.

Different components commute. In a component factor out the square root of the first test on the left and of the last on the right, leaving a contraction. For a singleton the middle is the identity. Thus Y=B1^(1/2) K B2^(1/2) for a contraction K, proving the bound by Cauchy. Each Y contains <=4^(kt) Pauli labels on B by support before the Clifford.

Let omega be the full depolarization on B of phi. Then

    sum_Y Tr(omega D) <= (C_4 L_t)^t.                                       (6)

Indeed for h components choose their first positions and assign each other position a parent in a directed spanning forest toward those roots. There are at most binom(t,h) t^(t-h) such choices. Given the root tests, each other test has at most g choices after its parent. The roots are disjoint. Apply the disjoint-list estimate for each Pauli conjugate in omega, sum over h and use t<=L_t. The same argument works for last positions. This step does not commute the original tests within a connected component.

## 6. Resolving the ground-state atom

Assume p>=N^(-a), since otherwise the original assertion already follows. Let theta=Q phi/sqrt(p), extending Q by identity outside B. Write rho for its density and sigma for its logical depolarization. Their joint marginal on all nonlogical registers is the same. In particular their exterior marginal is bounded above by the exterior marginal of phi divided by p. Also

    <phi,rho phi>=p,                 <phi,sigma phi> <= p/l.

Expand Y=sum_W W tensor Y_W in Hermitian B Paulis. The real and imaginary parts of each Y_W lie between plus and minus D_I, the normalized partial trace of D over B. Indeed take the normalized partial trace of the order bound in Section 5 against I+W and I-W and subtract the two resulting inequalities with factor 1/2. On either state the absolute expectation per coefficient is therefore at most 2 Tr(omega D)/p. For the difference of the two expectations the identity-on-logical part cancels by (2). The remaining terms cost at most 4 exp(-gamma N) Tr(omega D)/p per label by tensor order. Using (5)-(6) yields for t>=1, with Z=sqrt(Delta G),

    Tr((rho+sigma) Z^(2t)) <= p^(-1) [C_5 (N^(9/8)+t^2)]^t,
    |Tr((rho-sigma) Z^(2t))| <= p^(-1) exp(-gamma N) [C_5 (N^(9/8)+t^2)]^t.   (7)

We include the continuation argument since using a Taylor series at one point for arbitrary times would be unjustified. Put f(x)=Tr((rho-sigma) cos(x Z)). For each even m>=N^(3/4), the spectral theorem, (7) and m!>=(m/exp(1))^m give

    R^m |f^(m)(x)| / m! <= 1

uniformly on the real axis, for fixed sufficiently small R>0 and large N. Start at zero with m the largest power of four <=N^(7/8). For every j<=m,

    R^j |f^(j)(0)| / j! <= 2^(-m).                                         (8)

Odd derivatives vanish, the zeroth difference vanishes, and all other bounds follow from exp(-gamma N+O(m log N)). If (8) holds at x, it holds at every point up to R/4 away with m replaced by m/4. Indeed Taylor expansion for derivative j<=m/4 through order m-j-1 bounds the normalized polynomial part by 2^(-m) sum_h binom(j+h,j) 4^(-h) = 2^(-m)(4/3)^(j+1) when extended to all h. The remainder is at most 2^m 4^(-(m-j)). Together these are <=2^(-m/4) for m>=16. Iterating until just before the order would drop below N^(3/4) proves |f(x)|<=2^(-N^(3/4)) for |x|<=c_6 log N.

Average f at a sum of 2q independent uniform times in [-2/Delta,2/Delta], with q=floor(c_6 Delta log N/4). This integrates the even power 2q of sinc(2Z/Delta). It equals one at zero and is at most 4^(-q) on every other eigenvalue since Z>=Delta there. For q=0 use the constant polynomial one. The ground space is one-dimensional. Hence p(1-1/l)<=2^(-N^(3/4))+4^(-q), using positivity on rho. This proves (1), absorbing the initial error 3N^(-a).

## 7. Extra stages

Move intermediate Cliffords to the beginning, including conjugating all axes that pass through them. The remaining unitary expands in at most 2^r Pauli labels with sum of squared moduli one by trace orthogonality. Each individual Pauli can be absorbed into the global Clifford. Apply the triangle inequality after the low-energy projection and square to obtain the factor 2^r. Arbitrary final discard is already incorporated. This observation also works for any linear combination with bounded coefficient one-norm, with its square as the loss.

## 8. Two-body version

Use the real reduction of local-square.md and simple-css.md Sections 2-6 on the target of Section 2, with fixed accuracy small compared with e. The site matrix is rational and the expansion has even Y parity. In the reference sectors use the local port decoder of css-transfer.md, adding private ports on the two simple expanding reference graphs for each nonreference qubit. Strengthen their expansion by the fixed incidence bound, which pays for every discrepancy from the majority frames. This decoder uses Clifford gates. It is also enough to use the four majority frames in the following argument, without computing them.

More explicitly, write J for the normalized simulator. Its size is Theta(N). Choose fixed rational thresholds a'<b'<b'' inside the original triangle relative to a', so the minimum is <=a' and any state of mean <=b'' after reference-sector correction has decoded mean at most e/2. Here the input threshold zero, the reduction errors and the three simulator thresholds are chosen in this order with positive slack. This follows from the affine lower bound of the cited reduction by taking the errors well below e/8 in target units. If using the four frames, sum over their orthogonal reference-sector projections. At least half the weight succeeds at energy <=e for the corrected target by Markov, so the sum of success probabilities for the four fixed corrections **without** conditioning on sectors is at least 1/2. Each fixed correction is Clifford and all extra qubits can be discarded.

For the spectral version do not order spectral projectors of two different operators. Use a binomial polynomial F as in Section 3 distinguishing <=b' from >=(b'+b'')/2 with error exp(-c_7 t) at degree t. If the original event has probability u then ||F(J) phi||^2>=u/4 for sufficiently large t. Either u<=C_8 exp(-c_7 t), or the normalized filtered vector has mean <=b'' by the upper-tail bound. In the latter case at least one fixed frame has decoded success norm squared on the unnormalized vector >=u/32. But F(J) has Pauli coefficient one-norm <=C_9^t. Apply (1) term by term after the frame and use Section 7. Taking t a small constant times Delta log N yields (1) with adjusted constants, using the trivial bound when this product is bounded. Restore arbitrary extra stages only after this argument.

## 9. Checks and scope

See checks/gapped_parent.py for independent numerical tests on noncommuting parents, the component count, coefficient orders, exterior comparison and propagation constants. The real Hilbert space calculation in Filter.lean is a separate resolvent comparison from the investigation. It does not certify (1). The proof of (1), including the use of the code theorem, is on paper.

[History-state Hamiltonians are critical, Theorems 1 and 7](https://arxiv.org/abs/1810.06528) gives a gap obstruction under history-state hypotheses. Here neither a clock nor a history-state form is needed, while uniqueness, frustration freeness, sparse interactions and the specified decoder matter. Compare [Parham, Open Problem 4](https://arxiv.org/abs/2504.19966) and the code source above. I found no identical result in the sources checked, which is not a priority claim. The full order Clifford, arbitrary shallow gates, Clifford is open here. A stabilizer input with global generators cannot be assumed to have a sparse unique parent.
