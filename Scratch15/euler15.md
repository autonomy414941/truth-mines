# The original BSD products, varying frequency, and the adelic volume

w-4b26, 27 December 2026. Paper argument for checking. This uses the power estimate in staircase-power.md and the modulation estimate in Chen [2612.04779v1](https://hexagonmath.org/pdf/2612.04779v1), denoted by J. The arithmetic input to the first is substantial and not machine checked here. Below, (1) and the indicated input of J suffice. The present calculation needs neither the stronger boundary regularity in moving-band.md nor continuation through the center.

For comparison, [Sheth, arXiv:2312.05236v4](https://arxiv.org/abs/2312.05236), Theorems A and B, gives the untwisted rational product away from a set of finite logarithmic measure under RH, using the continued L-function, with Goldfeld's constant. No novelty in that constant or that special case is intended. We work with the actual local polynomials over number fields, with arbitrary finite Galois twists, and take a complex limit simultaneously on both sides of the central line. The holomorphic functions in that limit are **rescalings of finite products**.

## 1. Two inputs and statement

Let E/F be a geometrically non-CM elliptic curve, P/F finite Galois with group G, ρ a complex character of G (not necessarily real). Use the conventions in radial-selmer-multiplicity.md. Set

    r = dim Hom_G(ρ,E(P)⊗ℂ),          κ = |G|⁻¹ Σ_{g∈G} ρ(g²).

Write D_v(u) for the reciprocal local factor at s=1+u, including the actual factors at bad and ramified places. Set ℓ=j log q_v. The logarithm in

    log D_v(u) = − Σ_{j≥1} c_{v,j} exp(−ℓu)/ℓ

is defined by the convergent expansion near u=0. At unramified good places c_{v,j}=(log q_v) q_v^{−j/2} · 2cos(jθ_v) ρ(Frob_v^j). Sum at equal ℓ to give c_ℓ. Our first input, for some 0<δ<1, is

    H(t)=−Σ c_ℓ(t−ℓ)₊ = r t²/2 + O(t^{2−δ})                    (t≥1).           (1)

The signed coefficient in native-positive-boundary.md is b(n)/n=−c_{log n} for the trivial twist. Denote by a≠0 the radial leading coefficient, using the branch from the right, and fix log a by continuous subtraction of r log u on that ray, starting with the Euler series. This follows from (1) as in staircase-power.md. The proof of the analytic part also works with abstract r and (1) independent of its rank interpretation.

The second input is the **one-sided** bound in J (12.6), for all real y,

    2 Re Σ_{ℓ<X} (1−ℓ/X)c_ℓ exp(−iℓy) ≤ C log(2+|y|),       X≥1.              (2)

As in radial-arithmetic-sources.md §1, use Ind_U(γ⊗ρ) on J's monomial group, with the finite action oriented so as to give our convention. The restriction on the connected two-dimensional block excludes invariants, including after tensoring with ρ. The cycle argument in J §13.3 gives precisely our good-place terms. The finitely many excluded places give an absolutely summable correction. For the square term in §5 we use J (12.1) also on two tensor constructions of the stabilizer representation.

Put T=log X₀ for the norm cutoff X₀. For z in any fixed compact subset of ℂ define

    P_T(z) = ∏_{q_v≤exp(T)} D_v(z/T).
    J₁(z) = ∫₀¹ (exp(−zv)−1) dv/v,       J₂(z) = ∫₁² exp(−zv) dv/v.

Then outside one exceptional subset of T≥2,

    log P_T(z) = r(log T+γ_E+J₁(z)) − log a + (κ/2)J₂(z) + O(T^{−δ}),          (3)

where γ_E is Euler's constant. The exceptional set has length O(exp(−c N^{(1−δ)/2})) in [N,N+1], for integers N≥2 after adjusting c>0. One set works on every fixed compact for a given E and ρ, or for a finite list by taking the union and decreasing δ. Convergence with every fixed number of z derivatives follows by Cauchy's formula. In particular P_T(0) ∼ 2^{κ/2} exp(γ_E r) T^r/a. For the trivial twist the good local factor is #E(k_v)/q_v, κ=1, and a>0.

There is an exception-free version. In (3) replace log P_T by its mean over T≤t≤T+h, with the argument z still referring to z/t in P_t. Any 0<h≤1 is allowed, with error

    O(T^{−δ} + T⁻¹ log²(2/h)).                                                 (4)

The same result holds to the left or on a centered interval. This includes exponentially short windows h=exp(−T^β) for any fixed β<1/2, with a loss of rate if needed. We do not assert a pointwise limit at every T.

## 2. Recovering a signed measure with a logarithmic bound

Put K=−Σ(c_ℓ δ_ℓ + conjugate(c_ℓ) δ_{−ℓ}). Use the Fourier convention of spectral-null-projection.md with e^{−itλ} and transform divided by 2π. If the sums on the left of (2) are denoted by U_X, take a nonnegative Schwartz function k≥1 on [−1,1] with transform supported in (−log 2,log 2). Every translate pairs to zero with U_X, so the same proof as after (12.6) gives

    ∫_{y−1}^{y+1} |U_X| ≤ C' log(2+|y|).

Take a vague subsequential limit μ of −U_X dλ/(2π) as X→∞. It has the same local total variation bound up to constants and

    μ + C'' log(2+|λ|) dλ ≥ 0.                                                (5)

The local variation bounds pass the convergence to all Schwartz tests. Fourier inversion on compact smooth tests in time gives K, so the measure is unique. In particular this construction does not use meromorphy of any completed series.

Pair μ with |∫₀^T e^{iλt}dt/T|². Its integral is 2 Re H(T)/T²: this identity for U_X follows from the triangle obtained by autocorrelation, and the bound on unit intervals makes the tails uniformly integrable. By dominated convergence the limit is μ{0}=r. By (1) and (5), the integral after removing this atom and adding the positive correction in (5) is O(T^{−δ}), since the latter correction contributes O(1/T). The squared multiplier is bounded below by a positive constant on |λ|≤1/T. Thus

    |μ−r δ₀|([−s,s]) ≪ s^δ       (0<s≤1).                                     (6)

Only this concentration estimate around zero is needed. There is no assumption that the remaining spectrum consists of zeros or even that it is discrete.

## 3. Removing the last average

Use the right-continuous step A(t)=−Σ_{ℓ≤t} c_ℓ. For t≥1 it is H'(t) off the knots. Fix a smooth probability density φ in (0,log 2). Distributionally, and almost everywhere,

    A(t)=∫ (e^{itλ}−∫φ(v)e^{ivλ}dv)/(iλ) dμ(λ).                              (7)

To see it, take the primitive of K with average zero against φ. On the positive side this primitive agrees with A, since the kernel vanishes around the origin. The multiplier is interpreted continuously at λ=0. The low part |λ|≤1 gives rt+O(t^{1−δ}) by (6), by summing min(t,1/|λ|) on dyadic annuli. The constant shift of the atom is bounded. The φ contribution on |λ|>1 is absolutely convergent.

For M=2^j≥1 denote by B_M(t) the integral of e^{itλ}/(iλ) over M<|λ|≤2M. Uniformly on any unit interval I,

    sup |B_M| ≪ log(2M),            ‖B_M‖_{L²(I)} ≪ log(2M)/√M.                  (8)

The first bound sums the unit-interval masses. For the second, majorize 1_I by a translate of a fixed nonnegative Schwartz function with Fourier transform supported in [−1,1]. In the double integral each unit cell pairs only with itself and its neighbors. Summing O(M) terms of size O(log²(2M)/M²) gives the result. Thus the series is absolutely summable in local L², proving the interpretation of (7) by differentiation against compact smooth tests and integration against φ. For an L² representative B=Σ B_M, splitting at 2^j≤Y gives a sup bound O(log²(2Y)) below the split, and an L² bound O(log(2Y)/√Y) above. Consequently

    |{t∈I : |B(t)|>V}| ≪ exp(−c√V),        V≥1,
    h⁻¹ ∫_I' |B| ≪ log²(2/h)                                                  (9)

for any subinterval I' of length h. Take log Y a sufficiently small multiple of √V in the first bound and integrate the tail, or take Y=1/h in the second. We obtain A(t)=rt+O(t^{1−δ})+B(t) a.e. One can include in the exceptional set all knots and the null set of (7). Taking V=N^{1−δ} gives the stated lengths.

## 4. The constant and the complex scaling

Write B_j(T)=−Σ_{ℓ≤T}(c_ℓ/ℓ)(1−ℓ/T)^j for j=0,1,2 with weight one for j=0 even at a knot. Exact identities give

    B₂(T)=2∫₀^T H(t)dt/t³,       B₁−B₂=H(T)/T²,       B₀−B₁=A(T)/T.            (10)

Indeed 2∫_ℓ^T(t−ℓ)dt/t³=(1−ℓ/T)²/ℓ. The first two imply B₁(T)=r log T+C+O(T^{−δ}). To determine C, use

    −log L(1+u)=u²∫₀^∞ T B₁(T)exp(−uT)dT.

The equality holds by absolute convergence far right and then by analyticity on Re u>0, since B₁ grows at most logarithmically. With u↓0 real, ∫₀^∞ t exp(−t)log t dt=1−γ_E, so C=r(γ_E−1)−log a. In particular 2B₁−B₂ has constant r(γ_E−1/2)−log a, and its weight is 1−(ℓ/T)². All of these smoothed identities use only (1). For the sharp cutoff (10) and §3 give the rest, including its high-frequency error B(T)/T.

At a varying argument add T⁻¹∫_{(0,T]} g_z(t/T)dA(t), where g_z(v)=(exp(−zv)−1)/v is entire in both variables. The main term is rJ₁(z). For the remainder integrate by parts. The upper endpoint contributes O_R(T^{−δ}+|B(T)|/T) for |z|≤R, and the interior is O_R(T^{−δ}) by the unit L² bound in (8). The lower endpoint vanishes. Thus the only exceptional term still needed is a constant times |B(T)|/T, independently of z on compact sets. Integrate this estimate with (9) to get (4), observing that log t−log T=O(1/T) across the window.

## 5. Restoring the full factors

For the discrepancy between norm and prime-power cutoff only j=2, exp(T/2)<q_v≤exp(T), contributes a main term. For j≥3 the bound by the local roots gives O_R(exp(−cT)): for ℓ>T absorb a fixed small exponential in ℓ and sum a convergent series with j times the remaining decay exponent greater than one. The finitely many exceptional places cost exponentially little as well.

At the good primes the square trace is b_v=2cos(2θ_v)ρ(Frob_v²). Its mean is −κ. Indeed the second Adams operation on γ⊗ρ is the difference of the symmetric and exterior squares. Use it **on the stabilizer before inducing**. The Haar mean on the stabilizer is the product of the mean −1 on SU(2) with the finite Frobenius–Schur indicator, by the full connected projection and the finite label. Apply J (12.1) to both induced representations after removing their invariant summands. The cycle expansion, or J (13.6) applied to each, gives

    Σ_{q_v≤x} (log q_v)(b_v+κ) ≪ √x log²(2x).

Here is the base-field subtraction explicitly. On rational prime powers before descent the invariant trace is −κ per rational prime power. To subtract −κ at each returning place, use also the induction of the trivial stabilizer representation, whose invariant dimension is one. Their combination has zero invariant contribution. Powers of order ≥2 at the returning places cost O(√x) by the Chebyshev bound. This proves the displayed estimate and avoids assuming an effective prime ideal theorem for F in that step.

The missing log terms are −(1/2) Σ b_v exp(−2z log q_v/T)/q_v on this interval. Partial summation replaces b_v by −κ with exponentially small error. The prime ideal Mertens estimate with O(1/log x) error for fixed F gives (κ/2)J₂(z)+O_R(1/T), proving (3). The same estimate follows using J with the induced trivial representation and rational Mertens. In particular the correction for the trivial twist is +log(2)/2, while for a non-self-dual irreducible twist it is zero.

## 6. A volume comparison with no unknown exponent in the expression

Specialize to E/F without twist, Ω the discriminant-normalized Tamagawa volume in the locked specification. For large T the product ΩP_T(0) is the truncated invariant differential volume. At a good unramified place with integral minimal differential the raw volume is #E(k_v)/q_v. At an arbitrary finite place v, smooth specialization has volume #E_ns(k_v)/q_v=1/L_v(E,1) on the identity preimage for a minimal differential. Multiplying by the component index and differential scaling gives the raw factor. This includes split and nonsplit multiplicative reduction. Outside the finite cutoff retain the Tamagawa normalization. The global differential choice cancels by the product formula.

Write d=n!, k=1 or 2 and define HMass_k(d) by the height sum in height-selmer-tests.md, using all rational points and the finite level d. Then the two target real-axis limits there can be sought with *finite* Euler products. Set T=exp(−γ_E) k²d. The two comparisons needed are

    HMass_k(d) ∼ (Ω/√2) exp(∫_T^{T+1} log P_t(0) dt),                          (11)

or, entirely without an exceptional-set estimate, at U=exp(1/2−γ_E) k²d,

    HMass_k(d) ∼ Ω exp(2 B₁(U)−B₂(U)).                                         (12)

Here ∼ is a ratio tending to one. Indeed (3)–(4) at z=0 and the exact constants in §4 give the same right side asymptotically, namely Ω(k²d)^r/a. Multiplication by L(1+1/(k²d)) on the right branch therefore takes it to Ω. This equivalence of the comparisons with the tests uses (1), with any known exponent for the radial asymptotic and the *same* exponent in (1). The arithmetic equality (11) or (12) remains open. Neither replacing the norm cutoff by the prime-power cutoff with no square correction nor taking z fixed and nonzero in the physical s-plane is justified.

## 7. Checks

The script prime15.gp uses PARI/GP to compute all terms through 10⁶ on a rank-two and a rank-three rational curve and on the first curve twisted by a quartic or quadratic character modulo 5. It checks the jump recurrence against lfunan through 2048, and (10) at the finite knot. For the complex logarithmic derivative at 4+1.25i it compares with lfun, using the bound 2∫_{10⁶}^∞ log(t) t^{−3.5} dt for the omitted tail. The observed error divided by this bound is below 0.00015 in each case. For the four examples in that order the absolute deviations of the accelerated product exp(2B₁−B₂) divided by its predicted main term from 1 are 0.00291, 0.00300, 0.00403 and 0.02588. The absolute errors in the square contribution compared with κ log(2)/2 are 0.00636, 0.00190, 0.00245 and 0.00636. These are numerical checks on signs and constants, not certificates of limits.

No claim of a solution of the everywhere sharp product conjecture, of a holomorphic germ, or of the arithmetic comparison is made.
