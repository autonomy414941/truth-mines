# A width-independent bound on accessible input strings

Paper theorem, 26 December 2026. This removes the width and block-product restrictions in SwapPath.md. It also improves the quantitative arbitrary-width estimate in the earlier one-layer theorem. The idea is to count the squared norms of matrix element functionals on the retained register. Counting the rank of the entire input Hamming ball can lose an arbitrarily large factor.

## 1. Consequences

For any prescribed final depth d there is a family of bounded-degree, bounded-locality frustration-free sums of real rational commuting projectors on unbounded sizes N, with Theta(N) terms, chosen before D. For every fixed initial depth D there exist epsilon,beta,c>0 and B>=1 such that the following preparation has probability <=B exp(-c N) to measure total energy <=epsilon N:

    zeros on any finite width W>=N
    -> arbitrary depth D
    -> a global Clifford
    -> arbitrary interleaved Cliffords and Pauli rotations of transported binary rank <=beta N
    -> arbitrary depth d
    -> discard down to N wires.

Depth counts disjoint one- and two-qubit layers of arbitrary connectivity. Both end circuits may act on the entire width. No garbage test, workspace bound or restriction on the number of gates in the middle beyond the rank is used. The family may depend on d. The constants epsilon,beta,c may depend on D,d. This is Claim.unlimitedSandwich in Statement.lean.

For every fixed D,d there is also a family of **unweighted, field-free signed XX and ZZ costs on simple bipartite bounded-degree graphs** with Theta(N) vertices and edges, and rational 0<a<b<min(3a/2,1/4+a/2), b<1/2. Ground energy is <=a in average units. The probability of energy <=b is <=B exp(-c N) in precisely the same unrestricted-width model. The graph and both cuts can depend on D,d. This is Claim.unlimitedCSS. The result concerns preparation on yes instances.

For the earlier one-full-layer plus output-only terminal model, the approximate-return model and the two original alternatives on a simple graph there is a separate, stronger-in-D statement. In the bound (W1) of WidthProfile.md replace the first rate 1/(L^5 J) by 1/(L^3 sqrt(J)), with L=2^D and J=1+log L. The cut and linear transported rank density remain independent of D. Thus even with no width restriction the leading log_2 N coefficient in the initial depth necessary for constant probability is at least 1/3, with loss (log_2 log N)/6+O(1). Without the intermediate rotation sequence, low mean gives D>=(log_2 N)/3-O(1). The other two width-specific rates in (W1) still apply. These quantitative, depth-uniform claims are for those earlier terminal models only.

## 2. An accessible-volume lemma

Let B be the retained register just before the terminal circuit, with b0<=a0 n wires. In this note n is the protected data size and a0 is just a size constant. In anticipation of the application we use a purification at arbitrary finite width

    xi=U|0>,       U=R C V,

where V has depth D, C is Clifford and R acts only on B. Put Z=U G U* for the input number of ones G. Let E_tw be expectation in xi after depolarizing B by a uniform Pauli twirl. Suppose for some K,h>0

    E_tw exp(yZ) <= exp(2yK)           (0<=y<=1/h).                         (V1)

For each binary input string x define the linear functional on B matrices

    l_x(X)=<U x, (X tensor I) xi>,       w_x=sup_(||X||<=1) |l_x(X)|^2.

Then, for v>0 and 0<y<=min(1,1/h),

    sum_(|x|<v) w_x <= (4^L/y)^v exp(2yK).                                (V2)

To see this, for a subset S of input positions let N_S be the product of their input one-bit excitation projections, Y_S=U N_S U* and Ybar_S its depolarization on B. The operator V N_S V* has support on <=L |S| wires. Before R, each B Pauli twirling C V N_S V* C* pulls through C to a product Pauli. The restriction to these wires takes <=4^(L |S|) equally frequent values, one the identity, because the label restriction is a homomorphism of binary spaces. All conjugates are positive. Consequently

    Y_S <= 4^(L |S|) Ybar_S.                                                (V3)

Conjugating back by R does not change the average, which acts as identity on B. If S is the support of x, the rank-one projector on U x is <=Y_S. Since every B contraction commutes with Ybar_S,

    w_x <= 4^(L |S|) <xi,Ybar_S xi> = 4^(L |S|) E_tw Y_S.

There is exactly one bit string with support S. Summing over S with weight y^|S| gives the expectation of (1+y)^Z, because the undepolarized one-bit projections commute. This is at most exp(2yK) by (V1). Removing the weights on |S|<v costs the displayed factor. This proves (V2) including the zero string. No assumptions on the other wires or on the entropy of their marginal are used.

## 3. A logical operator basis instead of a rank estimate

Suppose a protected projection Q on B, extended by identity elsewhere, has a logical factor of dimension r0>=exp(rho n), rho>0. Write J(A) for the action of an r0 by r0 matrix A on this logical factor, identity on the other protected factor and zero off Q. In particular J(I)=Q. These operators act only on B. Let D_j be the r0^2 phase and shift unitaries in any basis of the logical factor, including D_0=I. They are orthogonal for normalized trace. Put

    P=<xi,Q xi> > 0,           xi_j=J(D_j) xi/sqrt(P).

All these vectors are normalized, belong to Q and have the same joint nonlogical marginal. Orthogonality of these vectors is unnecessary. For any B unitary M the functional A -> l_x(M J(A)) has norm at most sqrt(w_x) on the operator norm unit ball. Its representing matrix in the trace pairing has trace norm at most sqrt(w_x), hence Hilbert-Schmidt norm at most sqrt(w_x). Parseval gives

    average_j |<U x, M xi_j>|^2 <= w_x/(P r0).                              (V4)

In particular this holds after any mixture of B unitaries, using the same j average. This is where the positive logical rate is needed. It is not enough to choose a fixed second vector orthogonal to xi_0.

## 4. Setup at unrestricted width

Use the local subspace twirl in Exponential.md Sections 1-3 and SparseMoment.md. It is performed on B immediately after the global Clifford and before R. For the terminal model in Section 1, B contains the union of the backward cones of the N outputs and up to r extra wires for the transported rotation axes, by the discarded-coordinate elimination in ManyStages.md. The size is <=2^d N+r. Unneeded gates outside the causal circuit can be omitted. The physical protected projection and its logical matrix algebra both pull back to B under the terminal circuit. For fixed d one has N=s n with constant s. Assume r<=N here and reduce the coefficient later. For the earlier models take the corresponding O(n) register there.

Take h=200 L^3, u=A h J with A>=1 a sufficiently large parameter, and

    K=K0 A n h J,     T=100(K+(b0+1)h),      v=lambda n/(L+log A).

Choose K0 sufficiently large, independent of L,A, with K>=n h. The coherently twirled preparation has the form of Section 2 since the fresh inputs are zeros and the whole subspace twirl is Clifford. It satisfies (V1). The probability p of Q before this twirl and the probability P afterwards obey

    p <= sqrt(P) exp(2 b0 exp(-A J/2)).                                    (V5)

This is Eq. (1) of Exponential.md, for the effect R* Q R on B. We use the one-directional expansion bound of R on Paulis only below, not in (V2).

Choose lambda>0 small and y=v/(2K), so y<=min(1,1/h) and T>=2v. The log of the right side of (V2) is

    v [1+L log 4+log(2K/v)] <= rho n/2.

Indeed log(2K/v)=log(2K0 A h J (L+log A)/lambda), at most C(L+log A)+log(1/lambda). The choice of lambda is uniform in L,A. Equations (V2)-(V4) now give for every mixture D of B Pauli conjugations, including the identity,

    average_j <xi_j, D(1[Z<v]) xi_j> <= exp(-rho n/2)/P.                    (V6)

The use of a coherent realization matters. Counting all low-excitation basis states without the weights w_x would replace the denominator L+log A in v by an unbounded logarithm of the physical width.

## 5. Filter comparison with a masked Pauli estimate

Assume that for each B Pauli word W, its average under D compresses on Q to an identity on the logical factor times an operator plus error of norm <=eta. Let pi be any lower bound on the identity probability of the mixture D. Let t>=2 be even with t<=T/(2h) and t<=c_0 n for small fixed c_0. Use the degree t nonnegative squared Chebyshev filter F of WidthProfile.md Section 2 on [v,T]. Write H_0=sqrt(T/v). Then

    pi P <= 4 exp(-2t/H_0) + (exp(-rho n/2)+exp(-c_1 n))/P
            + (2/P) eta 2^r 4^(Lt) 14^t exp(2t K/T).                         (V7)

Here are details of all three terms. On xi_0 the expectation of D(F(Z)) is >=pi P by positivity and F(0)=1. On the logical average use (V6) up to v and F(x)<=4 exp(-2t/H_0) on [v,T]. Above T, F(x)<=14^t exp(x/(2h)). For each j and each unitary in the mixture, M xi_j is a B contraction applied to xi divided by sqrt(P). Its expectation of any positive Y is <=(4^b0/P) E_tw Y by expanding the contraction in the Pauli basis and applying Cauchy-Schwarz. Thus the contribution above T is <=(4^b0/P) 14^t exp(-T/(2h)+2K/h)<=exp(-c_1 n)/P.

Finally compare xi_0 with any xi_j, as in the positive-product argument of Exponential.md. Each ordered product of i<=t input counts conjugated through U is positive, and has at most 4^(Li) 2^r Pauli terms after the middle circuit. Group by the B word W, writing the exterior coefficient as Y_W. Then -Y_I<=Y_W<=Y_I. The exact logical-identity contributions in D(W) cancel. The remainder, after tensoring with Y_W, is bounded on either side by eta times identity tensored with Y_I, by averaging the two signed positive tensor products. Each compared exterior marginal is <=the exterior marginal of xi divided by P. Thus the difference costs at most 2 eta 4^(Li) 2^r/P times E_tw of that ordered product. The sum over tuples is bounded using E_tw Z^i <= T^i exp(2tK/T) from (V1). The absolute polynomial coefficient sum weighted at T is <=14^t. This gives the last term of (V7). All scalar losses in this argument are independent of the discarded width.

## 6. Arbitrary prescribed shallow circuits on both sides

Use the family in SwapPath.md, its (S7), and the mask of Anchors.md Section 6. The sites fixed by the word depend only on its restriction to B. For k independent uniform sites, twirl the union of their backward cones by a uniform Pauli. This gives

    pi=4^(-q k),   q=2^d s,      eta=C exp(-gamma f^p n)+f^k

for constants gamma,p>0 independent of 0<f<=1. Here p is the exponent in (S7), twice the exponent in its auxiliary energy cut. Use Q pulled back from the tensor of protected bands at that cut. For the comparison (V5) the lowercase p there denotes the original probability, unrelated to this exponent.

Put H_1=sqrt(A h J (L+log A)), so H_0<=C_4 H_1 for a constant C_4. Fix small c_2>0 and take k=ceil(c_2 t/H_1), making q k log 4<=t/(2 C_4 H_1)+q log 4. Choose

    f=exp(-C_5 L H_1),        t=2 floor(c_6 f^p n/L),     r<=c_6 f^p n.

With C_5 sufficiently large the exponent k log(1/f) exceeds Lt log 4 + r log 2 + t log 14 + 2tK/T + 4t/H_1 when c_6 f^p n/L>=2. Then choose c_6 small enough that gamma f^p n exceeds the same expression, and min(rho/2,c_1)n>=4t/H_1. If necessary increase the constant 4 in these choices to exceed 4+2/C_4. Inserting in (V7) and using P<=1 gives

    P <= C_7 exp(-c_7 f^p n/(L H_1)).                                      (V8)

Indeed multiply by P, divide by pi and take a square root. Bounded values of c_6 f^p n/L are absorbed into C_7. All these choices prior to fixing A are uniform over A>=1. For fixed D the rate f^p/(L H_1) decays only as exp(-O_D(sqrt(A(1+log A)))) up to a polynomial factor. Hence choose A a sufficiently large constant for (V5) to retain a positive exponential rate. Resolve the actual rank and cut after choosing A. The family itself, including the site parameters, was chosen before D. This proves Claim.unlimitedSandwich.

One explicit simultaneous choice is A=C_8 L^6/J with a sufficiently large C_8. Then H_1<=C sqrt(C_8(1+log C_8)) L^5, since log L<=L. Thus A J/2=C_8 L^6/2 dominates the loss in the log of the rate in (V8) uniformly. The cut, allowed rank density and probability rate can all be taken at least exp(-C_9 L^6) in physical units. This last estimate is not a constant-density lower bound for a growing initial depth.

Use the d+1 target and the four reference frames as in SwapPath.md Section 6. Now D can be any fixed initial depth with no bound on the total width, so choose the simulation accuracy after the target cut. There is no circular dependence on the overhead. Dropping all auxiliary tests after the direct-sum spectral comparison, each frame is a target event with one extra layer of Pauli corrections. Applying (V8) and (V5), scaling the allowed rank density down by the fixed upper bound on simulator size per target wire, proves Claim.unlimitedCSS. The completion and strict triangle inequalities use exactly SimpleCSS.md Sections 1-5. No claim about hardness of distinguishing the two energy promises follows.

## 7. Better uniform depth rate in the all-word case

For the earlier models with compression on every Pauli, use D the identity channel, pi=1, eta=exp(-gamma n) in (V7). Take r<=delta n and t=2 floor(c_0' n/L) for sufficiently small constants delta,c_0'>0. All terms with denominator P then have numerator exp(-Omega(n)). The remaining exponent t/H_0 has order at least

    n / [ L sqrt(A h J (L+log A)) ].

Constants are uniform before choosing A. Take a sufficiently large constant A so that this rate dominates the loss exp(-A J/2) in (V5) for every L>=1. For instance L+log A<=L(1+log A), and J=1+log L. Hence the probability bound is B exp(-c n/(L^3 sqrt(J))). If t<2 the claimed exponent is bounded and B absorbs those sizes. The positive-rate assumption holds for the actual encoded Wei family and its enlarged protected spaces. No rate assumption on unrelated input codes is being made.

For the empty-intermediate-sequence low-mean conclusion, use u=A h, K=K0 A n h, as in the end of Exponential.md and WidthProfile.md. The change of normalized energy under the twirl is O(exp(-A)) by the bounded local Pauli one-norm. Thus the twirled P must be bounded below by a positive constant at small enough mean energy. The weighted count and (V7) then apply with J replaced throughout by 1, without the comparison loss (V5). The same four-frame reduction on a common retained register applies to the simple graphs. This gives the depth bound in Section 1.

The universal finite analytic inequalities, the existence of the code family and the applications to physical circuits have different verification status. This note is a paper proof. It relies on the protected-sector theorem of Wei et al., arXiv:2609.40220v1, Theorem 19 and Eq. (150), and the cited earlier notes in this directory. It proves neither unrestricted polynomial circuit lower bounds nor the quantum PCP conjecture.

## 8. Checked counting and frame lemma

AccessibleVolume.lean and AccessibleFrame.lean give the finite-dimensional averaging step by a direct proof. Volume.accessible indexes the input basis by subsets S, with e_S=U|S>, and uses a uniform orbit T_g of Paulis on B. Take the vectors before dividing by sqrt(P), and the actions A_j=M J(D_j). The square root B_S of the **unnormalized** orbit sum of Y_S is the identity on the retained register tensored with a positive map. It therefore commutes with all A_j, and its squared norm on u is the sum over g of the probabilities of a string containing S on T_g u. The equal-frequency fiber F_S is obtained by pulling the Pauli through C, in the frame before R. For a general R use the conjugated orbit T_g=R P_g R* on B. It has exactly the same full twirl. This choice ensures that each g in F_S preserves the all-excited event on S on every input vector. Use R_count=4^L in the theorem's frequency hypothesis.

The frame hypothesis holds with K_frame=r0. Indeed ||sum_j c_j A_j|| is at most the Hilbert-Schmidt norm of sum_j c_j D_j, with squared norm r0 sum_j |c_j|^2. The checked proof uses c_j equal to the conjugates of the tested matrix elements, then cancels their squared sum if it is nonzero. Take m=ceil(v)-1 for the strict Hamming cut, divide by the orbit size, r0^2 and P, and apply (V1). The factor (4^L/y)^m is at most (4^L/y)^v. This gives (V6). The code-family input, the construction of this orbit, and the circuit specialization are not included in this checked analytic result.
