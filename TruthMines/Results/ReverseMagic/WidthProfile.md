# Using the full logical frame for finite width

Paper theorem, 26 December 2026. This gives sharper depth and probability bounds for circuits whose total width is polynomial, including arbitrary superlinear polynomial width. Use the sparse-commutator exponential moment in SparseMoment.md along with the unrestricted-width truncation and the positive rate of the protected band. It applies to all three terminal conclusions of Combined.md, CleanDepth.md and SimpleCSS.md, with the same qualifications and a common adjustment of constants. The claims below use the unbounded sequence of physical output sizes N. Width W>=N counts all wires, including those eventually discarded. Let

    L=2^D,   J=1+log L,   w=W/N,   H=1+log w,

where log denotes natural logarithm. All constants are independent of W and D. With the same linear transported-axis allowance, the probability of the respective event is at most

    B exp(-c N max{1/(L^5 J),  1/(L sqrt(w H)),  1/(L^(5/2) sqrt(J H))}).       (W1)

In particular the coefficient of log_2 N in the lower bound for initial depth at constant success probability is at least

* 1 with additive O(1) loss for linear width,
* max(1-delta/2,2/5) with O(log log N) loss for width O(N^(1+delta)), delta>=0,
* 2/5 with O(log log N) loss for any fixed quasipolynomial width exp((log N)^O(1)),
* 1/5 with O(log log N) loss even at unrestricted width.

For polynomial width the third term gives D>=(2/5)(log_2 N-log_2 log_2 N)-O(1). For any W, a sufficiently low mean without the intermediate sequence gives the analogous three necessary inequalities with J replaced by 1. In particular it gives D>=(2/5) log_2 N-(log_2 log_2 N)/5-O(1) for polynomial width.

## 1. A large logical frame

Use the notation of Exponential.md with N=Theta(n) and b=O(n). Constants are harmless under this fixed change of units, including in w,H. The protected projection must now have logical dimension R>=exp(rho n) for some rho>0. This extra hypothesis holds for the ternary Tanner family by Eq. (150) of Wei, Han, Li and Liu arXiv:2609.40220v1, which gives k>=n_3/4 for ternary block length n_3. Theorem 19 retains the entire 3^k-dimensional factor. Tensoring with auxiliary bands, changing the site isometry, and pulling back through terminal circuits preserve the logical dimension.

For a pure preparation xi=U|0> and P=||Q xi||^2>0, write xi_0=Q xi/sqrt(P). Diagonalize its logical density matrix and cyclically shift that basis by j=0,...,R-1 to form xi_j. These R vectors are orthonormal, even for a singular logical density matrix. Every nonidentity power of the cycle has zero diagonal in that basis. They have a common marginal on all other factors. In particular the positive-product moment comparison in Exponential.md applies between xi_0 and each xi_j with identical constants.

The purification after a subspace twirl has width W'<=W+2b<=C W, and the untwirled circuit has width W. Let Z=U G U* where G counts input ones on the corresponding width. Put

    v=lambda n/H

for a small fixed lambda>0. The rank of 1[Z<v] is at most exp(rho n/2) uniformly in W. Indeed, writing m for the width at hand, the binomial sum is bounded by exp(v log(e m/v)) when v<=m/2. This follows by weighting each term by (v/m)^(j-v)>=1 for j<=v and using (1+v/m)^m<=exp(v). Since m<=C W and n=Theta(N), the log bound is at most lambda n times a constant plus O(lambda log(1/lambda)) n, using log H<=H. Choose lambda sufficiently small. The bound also holds at v<1. Taking the trace on the orthonormal frame, some j!=0 then has

    <xi_j,1[Z<v] xi_j> <= 2 exp(-rho n/2).                                  (W2)

## 2. A nonnegative comparison polynomial

For T>=2v and an integer l>=1 set

    f(x) = (T_l((T+v-2x)/(T-v))/T_l((T+v)/(T-v)))^2,

where T_l is the Chebyshev polynomial of the first kind. The square is important. It gives positivity even outside the interval. Also f(0)=1, 0<=f<=1 on [0,T], and f<=4 exp(-4l sqrt(v/T)) on [v,T]. Use arcosh((1+z)/(1-z))=2 artanh(sqrt(z))>=2 sqrt(z). All roots lie in (v,T). Thus for t=2l the sum of absolute coefficients weighted at T equals f(-T)<=14^t, since (3T+v)/(T-v)<=7. For x>T use f(x)<=14^t exp(t x/T).

Choose l=floor(c0 n/L) with a sufficiently small fixed c0>0. We may take l>=1, since otherwise the claimed exponents in (W1) are bounded. In both applications below,

    |diff(f(Z))| <= exp(-c1 n)/P,                                              (W3)

with c1>0. For the original or twirled preparation the difference refers to xi_0 and the shift selected in (W2), and the vacuum has probability P on xi_0. The expectation on that vector is at least P by positivity. On the selected shift, (W2) and the Chebyshev bound give at most

    2 exp(-rho n/2) + 4 exp(-4l sqrt(v/T)) + exp(-c1 n)/P,                     (W4)

provided the contribution above T has the last bound. Consequently P<=B0 exp(-c2 (n/L) sqrt(v/T)) by separating the case P<=exp(-c1 n/2) and adjusting constants for the floor.

## 3. Direct use of the width

Take the original circuit and T=W. No tail above T is present. Each moment of order i obeys the positive-product comparison of Exponential.md with E_tw Z^i<=W^i. Thus (W3) follows from

    (2/P) exp(-(gamma-delta0)n) 4^(Lt) 14^t

where exp(delta0 n) is the upper bound on forward Pauli expansion of the intermediate sequence, delta0<=gamma/4. This proves the middle term of (W1) and, in particular, exponential suppression at rate N/L for linear width.

## 4. Combining effective truncation with physical width

Apply Sections 1-3 of Exponential.md with u=A h J, h=200 L^3, K=K0 A n h J and T=100(K+(b+1)h). Here xi is the coherent twirled preparation, so P=p_S. Increasing K0 if necessary, take T>=2v and t<=T/(2h). As there, use x^i<=T^i exp(t x/T) for 0<=i<=t. Bound the difference by

    (2/P) exp(-(gamma-delta0)n) 4^(Lt) 14^t exp(2t K/T).

This proves (W3). On the selected shift the tail contribution is at most

    (4^b/P) 14^t exp(-T/(2h)+2K/h) <= exp(-c1 n)/P

by the positive moment bound on that vector. The constants c0,c1 may be fixed independently of A>=1. It follows that

    P<=B0 exp(-c3 n/(sqrt(A) L^(5/2) sqrt(J H))),

with c3 independent of A. For the probability p on the original preparation use Eq. (1) in Exponential.md,

    log p <= (log P)/2 + 2 b exp(-A J/2).

When H<=L^5 J the desired exponent rate 1/(L^(5/2) sqrt(J H)) is at least 1/(L^5 J). Take the constant A large so that the additive term is at most c3 n/(4 sqrt(A) L^5 J). When H>L^5 J the original unrestricted-width bound already dominates the desired one. This proves the last term of (W1). Taking common constants proves (W1) in full.

With an empty tail and low mean, use u=A h for the last argument as in Exponential.md. A bounded Pauli coefficient one-norm for the normalized pulled-back energy suffices. The deleted expectations cost O(exp(-A)), hence the protected probability after the twirl is bounded below by a constant. This replaces J by 1 in the necessary depth inequalities. For the simple simulator use the common pre-terminal twirl and the four-frame transfer of CSSTerminal.md Section 4. On the enlarged register each joint target projection still has the same logical factor. The finite number of frames and the exp(-Omega(n)) transfer errors only change fixed constants. The empty-tail conclusion concerns low means, without a general probability improvement. As in the original proofs, mixture bounds assume the resource budgets on every branch.
