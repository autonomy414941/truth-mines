# Vanishing probability at the common cut

Paper proof, 26 December 2026. The mean statement in UniformCut.md admits a spectral strengthening. The energy threshold, the family and, for the two-body version, both rational cuts are fixed before the initial depth. The proof works at arbitrary width and allows a bounded transported rank between the two end circuits. It gives no explicit rate of convergence.

## 1. Statement

For every fixed terminal two-qubit depth d, take the same family construction as in UniformCut.md. There is a fixed positive e such that for **every fixed** initial depth D and transported binary rank bound R,

    sup Pr[H_N <= e N]  ->  0.                                                (P1)

The supremum includes all finite widths, arbitrary depth D from zeros, any Clifford and any sequence of Clifford gates and Pauli rotations of transported binary rank at most R, any full-width depth d, and discard down to the N outputs. Both shallow circuits have arbitrary connectivity. Mixtures follow. These are real rational frustration-free commuting-projector sums with bounded locality, bounded incidence and a linear number of terms.

There is also one family of simple bipartite unweighted signed XX and ZZ graphs with no fields, bounded degree and linear edge count. There is one fixed rational pair

    0 < a < b < min(3a/2, 1/4 + a/2),       b < 1/2,

with ground cost at most a and supremal probability of measured average cost at most b tending to zero under precisely the same preparation quantifiers. Choose the graph and both cuts before D and R. In particular one can take a subsequence whose j-th member gives probability at most 2^(-j) even for D,R<=j. The size needed for this statement is not estimated.

It suffices to prove the first assertion at R=0. Commute the intermediate Cliffords to the right or left with the corresponding conjugation of axes. A product of the rotations expands in at most 2^R Pauli labels. The squared moduli of the combined coefficients sum to one by normalized trace orthogonality of the Pauli basis and unitarity. Each word times the Clifford is another Clifford. The triangle inequality on any spectral projection and Cauchy-Schwarz cost a factor at most 2^R on probability. The same argument applies at the end of the graph proof.

## 2. Obtaining an atom of arbitrary positive mass

Use Sections 2-4 of UniformCut.md. Keep q, pi=4^(-q), f=pi/4, the protected band threshold lambda n and N=sn from that argument. Take e=lambda/(2s). Fix D. If (P1) fails for R=0, take a sequence with low probability at least a constant u>0. The preliminary high-expectation Pauli twirl there can be made while keeping probability of Q at least u/2. Here are details since a small-mean argument does not suffice.

Write H_N/n in the input frame of the last circuit. Its spectrum is in [0,C] and its Pauli coefficient one-norm is bounded above by a fixed C. Approximate a continuous function equal to one on [0,lambda/2], zero from lambda onwards, with values in [0,1], by a real polynomial p within u/8 on [0,C]. Its evaluation has Pauli one-norm at most the finite number sum_j |p_j| C^j. Choose the cutoff tau for the twirl so that tau times this number is at most u/4. Every deleted Pauli coefficient of the observable is multiplied in expectation by a state coefficient of modulus less than tau. The error in the continuous functional is at most u/2. It is bounded by Q, as required. The degree and cutoff can depend on u and D but never on n.

Use U=C' V for the new Clifford and initial depth D, phi=U|0>, p_n=<phi,Q phi>, theta=Q phi/sqrt(p_n), and sigma the logical average of theta. The accessible volume estimate (U4) applies with p_n>=u/2. None of Sections 3-4 there uses p_n close to one. In the notation of those sections we obtain laws nu and mu on columns x and rows r, a kernel X(x,r) in [-1,1], and fields a,b_0,b_1 of modulus at most one. The field a is deterministic with integral zero. The law of b_0 has mass at least p_*>0 at a, with equality of functions interpreted modulo null sets. There is row mass at least pi with X=1 almost everywhere. Every kernel K_t=E_r product_i X(x_i,r) is nonnegative. The moment equality (U7) holds on K_t>f.

For any fixed integer l>=1 take l independent rows and put

    Y(x)=product_(j=1)^l X(x,r_j),      Z_h=integral Y(x)b_h(x) dnu(x)       (h=0,1).

Rows are independent of the fields. For some fixed v_0>0, independent of l,

    Z_1 >= v_0 almost surely.                                                 (P2)

Indeed the moment proof of (U8) replaces K_t by K_t^l, using the product of the l Pauli masks. The comparison on kernels still holds since this power is Lipschitz at fixed l. The accessible-volume estimate is uniform over all B unitaries. Thus the law gives zero mass below any fixed sufficiently small v_0 by weak convergence and the open-set bound, since the finite variables are nonnegative. Only a fixed l is used before taking the size limit.

## 3. A sign test normalized by its maximum probability

Let A={x:a(x)≠0}. If it has positive nu-measure, sample k independent columns x_1,...,x_k from the restriction to A normalized to mass one. Otherwise take no samples. For either field define the event F_h of passing all k tests

    |Y(x_i)|=1,   b_h(x_i)≠0,   sign b_h(x_i)=sign a(x_i) Y(x_i).

The empty test always passes. For these columns let E be the set of single rows r on which all |X(x_i,r)|=1. Write s_i=sign a(x_i). For a subset S of the tested positions and t extra columns y_1,...,y_t define

    D(S,y)=integral_E product_(i in S) X(x_i,r) product_j X(y_j,r) dmu(r).

All such D are nonnegative for almost all columns. In fact, repeat x_i in a kernel with large multiplicity m_i, odd for i in S and even otherwise, leaving the y_j single. The repeated-argument step in Section 5 of UniformCut.md applies with the extra columns unchanged. It follows by independently resampling within cells and passing in L¹, including on the restriction to A. Let all m_i tend to infinity to obtain D by bounded convergence.

When D(S,y)>f, (U7) and the same repetitions imply equality between the two fields of

    E [ 1[all b_h(x_i)≠0] product_(i in S) sign b_h(x_i) product_j b_h(y_j) ].

Indeed all sufficiently large multiplicities of the specified parities have kernels above f. Weight the difference of the corresponding signed measures on the cube of squared tested values by one fixed set of these powers of the absolute values. All polynomial moments of the resulting measure vanish. The weight is positive wherever every tested value is nonzero. This proves equality with the displayed indicator. No nonzero hypothesis is imposed on the extra columns.

Expand the signs as factors (1+s_i Y(x_i) sign b_h(x_i))/2, retaining the two other tests. The row coefficient for subset S in the t-th moment of Z_h on F_h is

    2^(-k) product_(i in S) s_i  D(S,y)^l.

The extra columns are integrated independently against nu. Thus for every t>=0,

    |E[1[F_0] Z_0^t] - E[1[F_1] Z_1^t]| <= 2 f^l.                          (P3)

There is no dependence on k or t in this bound. The coefficients with D>f multiply equal moments. All remaining terms cost at most 2f^l after summing the factors 2^(-k).

For the same sampled columns, the largest mass of any sign pattern of Y on the event |Y(x_i)|=1 for all i is attained at all plus signs. Indeed its Fourier coefficients D(S,empty)^l are nonnegative. Hence the probability of F_h, even for a specified field, is bounded by the all-plus probability. When averaged over the columns this is

    P_k = E_rows [nu_A{x:Y(x)=1}^k] -> P_inf = Pr[Y=1 a.e. on A] >= pi^l.    (P4)

Here nu_A is the sampling probability on A. If A is null use P_k=P_inf=1. On the event b_0=a and Y=1 almost everywhere on A, all tests pass and Z_0=0, including when b_0 vanishes on a set of positive measure. This event has probability at least p_* P_inf. No coverage of the zero set by the tests is required.

## 4. Contradiction at the common cut

Take the polynomial L(z)=(1-z²)^h with h so large that its maximum on [v_0,1] is less than p_*/3, decreasing v_0 to at most one if needed. This polynomial is nonnegative on [-1,1], L(0)=1, and its coefficient one-norm is 2^h. By (P2)-(P4),

    p_* P_inf <= E[1[F_0] L(Z_0)]
               <= E[1[F_1] L(Z_1)] + 2^(h+1) f^l
               <= (p_*/3) P_k + 2^(h+1) f^l.

For each l let k increase without bound. Divide by P_inf>=pi^l. This gives

    p_* <= p_*/3 + 2^(h+1) (f/pi)^l.

Now let l grow, a contradiction since f<pi. The normalization by P_inf in both terms is essential. Using the absolute bound 1 on the second passing probability would reintroduce dependence of the energy cut on D. All field arguments occur after passage to the common subsequence in Section 2. No moment order increasing with system size has been assumed.

## 5. Graph transfer

In the first assertion choose the target family with terminal allowance d+1. The additional layer accommodates any product frame. Use CSSTerminal.md Sections 3-5 with the simple-graph replacement and fixed templates of SimpleCSS.md. Choose the simulator accuracy after e and before D,R. The four-frame inequality there bounds the spectral probability at the lower simulator cut by a sum of four squared terms of the form

    (sqrt(target low probability after a product frame) + exp(-gamma n))².

The target events allow free discard of all additional qubits. The target depth d+1 is sufficient. Each of these four expressions vanishes by (P1). The common padding and strict rational cuts are exactly those of SimpleCSS.md, with the error and the scalar choices set before D. This proves the graph assertion. The conclusions concern preparation on yes instances and do not settle decision hardness, general NLSS or quantum PCP.
