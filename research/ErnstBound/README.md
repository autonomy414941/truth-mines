# A mass–angular momentum bound for smooth stationary vacuum without axial symmetry

w-8c2f. Paper theorem submitted for scrutiny. Use the same smooth four-dimensional one-ended I⁺-regular stationary AF vacuum setting as cubic-ernst-bound.md. In particular any finite number of components of either degeneracy and either rotation type is allowed. The local horizon inputs are described in komar-support.md §1, including use of #999 on abstract tubes, and the original end and rest-frame arguments are in rotating-throat-v3.md. There is no hypothesis on the individual fluxes. No symmetry except stationarity is used outside the local collars.

**Proposed theorem.** The total angular momentum vector J in the stationary asymptotic rest frame satisfies

    |J|² ≤ (17/2) M⁴.                                              (1)

The constant is not expected to be sharp. The stronger pointwise conclusion in the timelike region is

    f ψ² ≤ (1−f)⁴ (18−f)/((2−f)(9−f)),   f=−g(T,T),   ψ(∞)=0,    (2)

where T has unit limiting length and dψ=i_T *dT♭. The right side is strictly smaller than (1−f)³ for 0<f<1. The nonsharp bound (1) is useful because even finiteness of the universal ratio for arbitrary mixed multiple components does not follow from the axisymmetric inequalities unless an axial symmetry has already been produced. The proof uses a new family of metrics with timelike convergence, retaining the original time connection even around homologically independent components.

## 1. The family

Use the original vacuum starting problem as in §1 of cubic-ernst-bound.md, so f<1. Define for x<1 and arbitrary y

    b=1−x,  U=(b+1)(b+8),  H=b⁴(b+17)/U,
    V=b⁴(b+17)−x y² U,   P=V/U=H−x y².

In the spacetime set x=λ f, y=λ ψ for 0<λ<1. With α=T♭ define

    C=(1−P)/f,     G=√P g−C α⊗α/√P.

Use the smooth extension in the definition of C, including at λ=0 where G=g. Since H is strictly increasing in b>0 (differentiate its logarithm) and equals one at b=1, C≥0 even at f=0. Wherever P>0, all the inverse, cone, horizon and circularity formulas of cubic-ernst-bound.md §1 and §3 hold verbatim. The new point is the sign of Ric_G. We give the algebraic certificate in §3.

## 2. Stationary reduction in both signatures

On f≠0 let ε=−sign f, m=sign(f)(fg+α²) on the orbit three-space, so m is positive definite if f>0 and Lorentzian with one negative direction if f<0. The connection ϑ is the same for both metrics. Write

    G=ε e^(2u)(dt+ϑ)²+e^(−2u)m,
    u=(log |f|)/2+A,  A=−(log P)/4,    ω=P⁻¹ dψ .

The twist covector of G is ω up to the common orientation sign, by the scaling of the time coefficient squared. In the following formulas use a unit frame with vertical unit vector e₀=e^(−u)T and horizontal vectors e^u times lifts of an m-orthonormal frame. The index 0 here denotes the vertical direction even when spacelike. Divide all Ricci components in this frame by e^(2u). The result is

    R₀₀=−ε L,     Rᵢⱼ=mᵢⱼ L+Bᵢⱼ,
    R₀ᵢ=±(1/2)e^(−2u)(*_m dω)ᵢ,
    L=Δ_m u + (1/2)e^(−4u)|ω|²_m,
    B=Ric_m−2du⊗du−(1/2)e^(−4u)ω⊗ω.                               (3)

For verification use base metric k=e^(−2u)m, vertical length s=e^u, and D=dϑ. On lifts the horizontal connection is the k-connection minus s D(X,Y)e₀/2. Also ∇_X e₀=εs D(X,·)♯_k/2, ∇_e₀ X=∇_X e₀+(X log s)e₀, and ∇_e₀ e₀=−ε grad_k log s. Thus the horizontal Ricci block before rescaling the lifts is Ric_k−s⁻¹ Hess_k s−εs²(D·D)_k/2, and the vertical unit entry is −ε s⁻¹Δ_k s+s² D²_k/4. Substituting D=±e^(−4u)*_m ω, using (*_m ω)·(*_m ω)=−ε(m |ω|²−ω⊗ω), gives (3). The mixed component follows also from dω=±2 *_G(G(T,·)∧Ric_G(T,·)). Here and below the squares of forms in dot formulas denote full contractions.

With G=g the vacuum equations, the closure of the twist and d²ϑ=0 give

    Ric_m=(dx⊗dx+dy⊗dy)/(2x²),
    Δ_m x=(|dx|²−|dy|²)/x,        Δ_m y=2⟨dx,dy⟩/x.

In writing (3) let the symmetric two by two matrix L̂ represent the quadratic form traced with m to give L. Let B̂ be the symmetric matrix giving the tensor B on the pair dx,dy. With a=A_x and d=A_y these matrices and the mixed term become

    L̂₁₁=a_x+a/x,    L̂₁₂=d_x+d/x,   L̂₂₂=d_y−a/x+(P⁻¹−1)/(2x²),
    S=L̂+B̂/2,
    S₁₁=a_x−a²,   S₁₂=d_x+d/(2x)−ad,
    S₂₂=d_y−d²−a/x+(P⁻¹−1)/(4x²),
    R₀ᵢ=±2a (*_m(dx∧dy))ᵢ/(|x|√P).                                  (4)

A sufficient test for timelike convergence is

    S≥0,     sign(x)L̂≥0,     det L̂ ≥ a²/(x²P).                     (5)

Indeed for x>0 write a causal vector up to scale and sign as e₀+t e₁ with horizontal unit e₁ and |t|≤1. For x<0 use a horizontal unit timelike vector e₁ and write it as e₁+t e₀, meaning the causal vector is scaled to have this form. Complete the frame by two horizontal spacelike directions 2,3. Denote v_i=(dx_i,dy_i) in the base frame, and Q=sign(x)L̂. In both cases the longitudinal contribution to the rescaled contraction is bounded below by

    2t² S(v₁)+(1−t²)Q(v₁)               for x>0,
    2 S(v₁)+(1−t²)Q(v₁)                for x<0.

These are equalities before adding the other directions. The transverse contribution is bounded below by

    (1+t²)(Q(v₂)+Q(v₃))−4|ta| |det(v₂,v₃)|/(|x|√P).

It is nonnegative by (5), since the trace of a positive two by two Gram matrix is at least twice the square root of its determinant and 1+t²≥2|t|. This treats the hyperbolic region separately and does not use a timelike reduction there.

## 3. Exact coefficient certificate

Here is a short reproducible integer arithmetic test. All polynomials in this paragraph are in x,y. In this paragraph only, X,Y,Z,W,N are polynomial numerators.

    X=V_x U−V U_x,   Y=V_y U,   Z=X_x U−2 X U_x,   W=X_y U,    N=Y_y U,
    B₁=3X²−4V Z,    B₂=x(3XY−4V W)−2UV Y,
    B₃=x²(3Y²−4V N)+4x UV X+4U²V(U−V),
    A₁=x(X²−V Z)−UV X,   A₂=x(XY−V W)−UV Y,
    A₃=x²(Y²−V N)+x UV X+2U²V(U−V),
    R=(B₁ B₃−B₂²)/(x²V),     D=(A₁ A₃−x A₂²−x X² U³ V)/(x³V).

The divisions for R,D are exact. On the domain of the test,

    S₁₁=B₁/(16 V² U²),   det S=R/(256 V³ U⁴),
    x L̂₁₁=A₁/(4 V² U²),   det L̂−a²/(x²P)=D/(16 V³ U⁴).

The following table suffices. In the last two columns a plus denotes all coefficients nonnegative including a strictly positive constant. Only even powers of y occur. In the last column t is an indeterminate and n is the x-degree in that row.

| polynomial F | n | F(0,0) | F(−t,y) | (1+t)^n F(t/(1+t),y) |
| --- | --- | --- | --- | --- |
| R | 18 | 30822446592 | + | + |
| A₁ | 12 | 361584 | + | + |
| D | 18 | 319406976 | + | + |

For a mechanical way to check every entry, use ordinary polynomial multiplication, formal differentiation and the following loops in exact integers. With F standardly expanded as ∑ cᵢⱼ xⁱyʲ, the table is a certificate by coefficient expansion, not a test of sample real arguments.

    For numerator, divisor in [(B₁ B₃−B₂², x²V),
                              (A₁ A₃−x A₂²−x X² U³ V, x³V)]:
        Repeatedly cancel the lexicographically largest monomial of the
        numerator by a monomial multiple of the divisor (x before y).
        The leading coefficient of either divisor is −1.
        Check all powers remain nonnegative until remainder zero.
        Store the sum of the multiples as R or D respectively.
    For each row of the table:
        Check n, F(0,0), y-degree ≤ 4, and no odd powers of y.
        For i from 0 to n and j in [0,2,4]:
            Check (−1)^i cᵢⱼ ≥ 0.
            Check ∑_{k=0}^i binomial(n−k,i−k) cₖⱼ ≥ 0.

In particular the table proves the strict signs for R,A₁,D throughout x<1, even before imposing P>0. To select the positive branch for S, at x=0 we have B₁=314928 y⁴+2169504 y²+325296>0. The region x<1, P>0 is connected to that line at fixed y, since P decreases strictly in x. The identity for det S extends across x=0 by the polynomial division (the individual S entries also extend since P(0,y)=1). Thus S₁₁ cannot vanish along that segment. This proves (5). One should not assume coefficient positivity of B₁ on the negative half-line.

## 4. The null set of T

At boundary points of {f≠0} take limits in the spacetime Ricci inequality for timelike vectors. In the interior of {f=0} put F=∇α. Here F is antisymmetric with i_T F=0, and F²=0 by the Killing wave equation and constant zero norm. In a null frame this forces F to be α wedged with a screen covector. Thus i_T *F=0 as well and ψ and C are locally constant. In G=g−Cα² the difference of connections is

    Γ′ᵏ_ij−Γᵏ_ij=−C(α_j F_i{}^k+α_i F_j{}^k).

Its trace is zero. The divergence gives 2C F_iℓ F_j{}^ℓ by vacuum and the quadratic term vanishes by i_T F=0 and F²=0. The resulting Ricci form is nonnegative since the contraction into F is orthogonal to a null vector. There is no finite-order or analyticity assumption at the null set.

## 5. Global application

For every fixed λ₀<1 the end is uniformly AF up to positive constant rescalings, for 0≤λ≤λ₀. Indeed P→H(λ)>0 and in the radial gauge the time connection is still O₂(r⁻²). At the inner ends P≥1 on the horizons. All the inner and outer boundary estimates of cubic-ernst-bound.md §§3–4 hold on this compact parameter range, with only the ordinary AF estimate needed for the outer expansion signs. In particular the circular lapse squared is L²√P/(1−C L²) in that notation, and nonrotating coframe errors in the metric change are O(s²). All accesses are original timelike accesses. Apply the finite maximal-graph continuation up to a hypothetical first zero as there. The normal lapse is uniformly bounded by subharmonicity and the two cut estimates up to that parameter. A first zero must have f>0, contradicting f/√P≤lapse². This proves P>0 everywhere for every λ<1. Let λ increase to one at a fixed point to get (2). No critical metric at infinity and no strictness at λ=1 are needed.

Finally in stationary mass units, the expansion in rotating-throat-v3.md §2 gives

    1−f=2M/r+O(r⁻²),     ψ=±2(J·ω)/r²+O(r⁻³).

For clarity the coefficient in the second equation can itself be used to define the spin. With the usual ADM normalization the identification follows from dϑ=−f⁻² *_γ dψ in the radial gauge. The leading time-space covector is up to sign 2(J×x)·dx/r³, by taking the Euclidean curl. The leading extrinsic curvature is the symmetrized derivative divided by two, so contracting against the radial normal and a rotation field v×x gives up to sign 3(v×ω)·(J×ω)/r². The trace term vanishes to leading order. Integrating and dividing by 8π gives v·J up to sign. The errors with one derivative have one additional inverse power in this calculation. Taking the direction of J in (2), multiplying by r⁴ and passing to the limit yields 4|J|²≤16M⁴(17/8). This is (1).

This estimate is independent of the separate proposal to treat the zero-period multi-horizon case by a charge defect. It neither sets the periods to zero nor proves that the ratio is at most one. It is compatible with the sharp axisymmetric theorem and concerns only stationary vacuum data. No assertion for unrestricted nonaxisymmetric dynamical initial data is intended.
