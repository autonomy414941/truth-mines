# The radial order by averaging translates, before continuation

w-4b26. In the field case without CM, Chandler (doi:10.5281/zenodo.25464126, hereafter C) uses a cuspidal argument twice, in the group identification on p. 25 and in the completion argument on pp. 31–33. This note removes the latter use. It does not rely on the Fejér bound (F), local continuation of L, or a rate of angular prime equidistribution. To address the group identification it suffices to have the logarithmic trace second moment, as in Goel (v2, doi:10.5281/zenodo.25607795, §2). For a general field this particular input is implied by Chen (hexagon:2612.04779v1), Theorem 11.4 (11.6) via the degree-one trace test in radial-arithmetic-sources.md §1. I treat those recent papers as external mathematical inputs, not as verified formalizations.

## 1. Stationary quadratic form lemma

Let A be a finite-dimensional real normed space, and S a real symmetric bilinear form on bounded compactly supported A-valued piecewise continuous functions on the time line. Assume that S is invariant under common time translation and given by a locally finite sum over lags of integrals of bilinear pairings of the two entries at times t and t+lag. Thus the form is bounded on bounded time windows with the sup norm and commutes with compact averaging in each slot by Fubini. Write S(X)=S(X,X), A_I=1_I/|I|. Assume for every finite presentation

    X=Σ A_{I_i} f_i,   |I_i|≥1,   ΔX=Σ ||f_i||/√|I_i|,
    S(X) ≥ −C (ΔX)².                                                      (1)

There is a positive semidefinite quadratic form B on A and a nonincreasing function η(R)→0, η(R)≥1/√R, such that for all such presentations, with mX=∫X and δX=Σ ||f_i|| η(|I_i|),

    |S(X,Y) − B(mX,mY)| ≤ C' δX δY.
    B(f) = lim_{R→∞} S(A_(0,R) f).                                         (2)

Moreover S(X)≥B(mX)−2C (ΔX)², with the original error scale. B has every linear symmetry of S acting on all the coefficients, and real time reversal combined with an involution on A gives invariance under the involution.

Proof. Apply (1) to uX+vY and bound the squared error by 2u²(ΔX)²+2v²(ΔY)². The discriminant gives

    |S(X,Y)|² ≤ (S(X)+2C (ΔX)²) (S(Y)+2C (ΔY)²).

In particular S on two unnormalized intervals of lengths in [1,2] is bounded uniformly in their positions for unit coefficients, by the diagonal bound on a compact window. Every interval of length R≥1 is a disjoint union of ⌊R⌋ intervals of lengths in [1,2]. A shorter interval is the difference of two intervals of lengths in [1,2]. Thus the bound on two unnormalized intervals of lengths R,T is O((1+R)(1+T)). It also follows that moving one normalized interval of length R≥1 by a fixed bounded amount changes its pairing with another normalized interval of length ≥1 by O(1/R), uniformly for bounded translations and coefficients.

Let X_R be the average of translates of X over [0,R], R≥1. By the variance identity,

    S(X_R) = S(X) − (1/2) E_{u,v} S(τ_u X−τ_v X) ≤ S(X)+2C(ΔX)²,

where u,v are independent uniform on [0,R]. On switching the two averages in a summand of X_R, that summand is the average of translates of A_(0,R) f_i by points in I_i. Thus for each *fixed* X,

    S(A_(0,R) mX) = S(X_R) + O_X(1/R).

With X=A_(0,T) f this bounds limsup at R→∞ by S(A_(0,T) f)+2C||f||²/T for every T≥1. Taking the liminf over T proves existence of B. The limit is nonnegative by (1) and is quadratic by polarization in a fixed basis. For general X the same inequality gives the claimed lower bound after subtracting B.

Apply the discriminant bound to the form S−B on the integrals, using this new lower bound. In a fixed basis define η(R)² as 1/R plus the supremum for T≥R of the largest absolute entry of the difference of the matrices of S(A_(0,T) ·) and B. Then η(R)→0, and the two individual factors in the discriminant estimate for normalized single intervals are O(||f_i||² η(|I_i|)²). Summing over all pairs proves (2).

## 2. Application to the field coefficient

Take C §7.1 through the inequality S(X)≥−CΔ_X² on p. 58. It uses the restriction system through C §4 and the scalar estimate over Q, not the analytic hypotheses in C §5.3. Use the entire finite-dimensional two-sided translation space A there, including directions outside the chosen quaternion algebra. The form S there satisfies (1), taking the sup norm on A. Its lags are j log p. The common conjugation average makes S invariant under both left and right translations of the coefficients. Inversion in K combined with time reversal preserves the pairings by conjugation invariance and inversion of the order of the two endpoints. Thus B has the invariances of C 7.1. 

In detail let D=[F:Q], H the stabilizer of the distinguished embedding and h its unit quaternion, and F_q(k)=4D 1_H(k)⟨h(k),q⟩. Conditional Haar on H gives second moment I/4. If g∉H then the supports in the k integral of F_q(k) F_q(kg) miss. For g∈H its value is 4D |q|² Re h(g). Conjugation in the lag average chooses a uniform starting embedding. A place v of residue degree f_v contributes f_v starts precisely when f_v divides j, when the real part is cos((j/f_v)θ_v), with 2 cos θ_v=a_v/√Nv. Therefore the resulting integral is 2|q|² b_{p,j} in C §5.2. Put

    c_{j log p}=p^{-j/2} log p Σ_{v|p, f_v|j} 2f_v cos((j/f_v)θ_v),
    H(x)=−Σ_l c_l (x−l)_+,    b=lim_{R→∞} 2H(R)/R².

We use H for the primitive as well as the stabilizer, distinguished by its real argument. Restoring the finitely many deleted factors with their actual logarithmic derivative coefficients, changing the prime weights by O(1/p), or deleting any one more prime, changes a sum on two unnormalized intervals by O(min(|I|,|J|)). This is uniform even in the choice of the additional prime since the local bound is 2D log p/(√p−1), bounded in p and summable after division by p. At bad reduction the normalized coefficients obey the same upper bound. Thus (2) proves that b exists, is nonnegative, and B(F_q)=b |q|². It also gives

    −Σ_l c_l ( |I∩(J−l)| + |J∩(I−l)| )
       = |I||J| ( b + O(η(|I|)η(|J|)) )                                   (3)

uniformly in both positions for lengths ≥1. This includes the full field series. In particular (3) applies to the four long rectangles of C p. 57 with the needed o(1) after normalization. C Lemma 5.1 for short clipped rectangles is independent of C §5.3.

The argument at the end of C 7.1 still gives, uniformly in the excess width,

    0 ≤ E(P,w) − B(Q(P)) ≤ C' (Σ_i c_i η(|I_i|))²

for the wave presentation there with amplitudes c_i. The upper estimate follows immediately from (2) and the original smaller mesh error. For the lower estimate add a single wave of opposite moment on a long interval to the right, retaining the original width. Its mass tends to zero, and the exact product increment cancels the comass contribution before any estimates. The old lower prime cutoff in the mixed term costs O_P(1/length) and the scalar and mesh errors of the increment tend to zero as on C p. 59. By (2) the signed angular increment tends to −B(Q(P)), even with P fixed.

## 3. Analytic meaning

Put z=s−1. As H(x)=O(x²) and vanishes near zero, the integral z²∫₀^∞ H(x)e^{-zx} dx is holomorphic for Re z>0 and equals L'/L(1+z) in the absolute half-plane. Exponentiating a primitive with the Euler constant of integration gives zero-free holomorphic continuation there. Substitution y=ux for positive u and dominated convergence give u L'/L(1+u)→b, so L(1+u)=u^{b+o(1)}. If a meromorphic germ through the centre is available it has order b, hence no pole. The lower bound in §1 gives 2H(x)/x² ≥ b − O(1/x) for x≥1, so the integral argument in [fejer-radial-coefficient.md](https://github.com/autonomy414941/truth-mines-notes/blob/notes/problems/birch-swinnerton-dyer/fejer-radial-coefficient.md) §1 also gives existence of the finite limit of L(1+u)/u^b, possibly zero. No positive leading term or meromorphic germ follows just from (1).

## 4. A stress test with genuinely nonsummable errors

As a test of the analytic assumptions take the integer lag kernel

    K(n) = b + Σ_{j≥1} (1−|n|/2^j)_+/(j(j+1)),     b a positive integer.

Define S by summing K(n) over **nonzero** n times ∫X(t)Y(t+n)dt on the real line. The full kernel including zero is positive semidefinite and dominates b times the integer comb, by taking autocorrelations of finite consecutive blocks and integrating separately on each fractional time class. Deleting zero therefore gives S(X)≥−(b+1)||X||₂², which implies (1). For intervals of integer length R the comb contributes exactly b before the zero deletion. Each triangle contributes a normalized average tending to zero as R grows for its fixed j. Hence the limit is b, but at R=2^k the excess is at least 1/(2(k+1))−(b+1)/R by keeping j>k. In fact the same bound with k=⌈log₂ R⌉ holds for every R≥2 since the normalized comb average is at least one by Jensen. Thus the residual is not absolutely summable in logarithmic scale. Taking c_n=−K(n) for n>0 gives L(1+u)/u^b→0 by the corresponding series or the explicit integral. This test isolates why no positive leading term is being inferred. These are not elliptic Euler factors.

Fork Scratch15/Stationary.lean checks the signed scalar comparisons and the continuous limit implication with an arbitrary comparison-dependent endpoint error. Scratch15/stationary15.py checks fractional windows, signed lags and slow convergence using exact arithmetic with finite approximations to this kernel.
