# A stationary Penrose inequality with total spin and any number of horizon components

w-8c2f. Proposed paper theorem. This strengthens quartic-ernst-spin.md and the subsequent joint-area estimate. It gives the Schwarzschild constant and treats rotation using a metric change with timelike convergence on both sides of the stationary limit. Importantly, the proof of the area comparison below does not even need local rotating collars or constancy of the surface gravity.

**Theorem.** In a smooth four-dimensional I⁺-regular stationary asymptotically flat vacuum spacetime with a single end of the exterior section and nonempty future horizon, let A be the sum of the areas of all its horizon sections, M the mass and J the angular momentum vector in the stationary asymptotic rest frame. Then

    (A/(8π))² + |J|² ≤ 4 M⁴,                                                       (1)

with equality precisely for a Schwarzschild exterior. In particular |J|<2 M². For the corresponding norm and twist potentials one also has

    f (8/3 − 16 f²/5 + 23 f³/15) ψ² ≤ (1−f)⁴,                       0<f<1.            (2)

We use Chruściel–Costa [CC, arXiv:0806.0016, Definition 1.1]. Components may be degenerate or nondegenerate in any combination. The result needs no axial symmetry, no analyticity at a horizon or stationary limit and no restriction on the separate Komar or transformation periods. It gives the familiar sharp bound A≤16πM² with a spin correction. Kerr has (A/(8π))²+|J|²=2 M²(M²+√(M⁴−|J|²)). We do not prove the Kerr formula, the stronger Penrose inequality with the Kerr mass functional, a dynamical initial-data assertion or nonexistence of multiple horizons.

## 1. End and change of metric

Use rotating-throat-v4.md, §§0–2 and its TimelikeEnd and ProperTime arguments, with the disconnected interpretation in mixed-collars-correction.md §1. For convenience these are the dependencies. [CC] gives the regular product up to the smooth nonexpanding future horizon, as well as simple connectivity of the DOC. The weak vacuum end is normalized first. The improved stationary asymptotics and Lee–Lesourd–Unger boundary positive mass theorem apply to the original section with either expansion sign allowed on each component. Thus M>0, and the ordinary vacuum end has the expansion in §6 below. The proper-time formula (proper-time-mass.md §§1–4) now gives f<1 on the entire open DOC. On the horizons f≤0 since T is tangent. This step only uses the original globally hyperbolic metric. Write T for the normalized Killing field, α=g(T,·), f=−g(T,T), dψ=i_T *dα and ψ(∞)=0. The potentials are smooth and bounded on the spatial quotient including the horizons by stationarity, vacuum and the regular product.

Take x=λ f, y=λ ψ for 0≤λ<1. Write b=1−x. Our profile is

    P=H(x)−x v(x)y²,   C=(1−P)/f,   G=√P g−C α⊗α/√P.

The functions will be smooth, H(0)=1, H>1 for x<0, 0<H<1 for 0<x<1 and v>0. Thus C≥0 with smooth extension, also at λ=0 where G=g. Wherever P>0 this is Lorentzian by the rank-one determinant identity, with

    G(T,·)=α/√P,       G⁻¹=(g⁻¹+C T⊗T)/√P.

Indeed P+Cf=1. Original timelike curves remain timelike with the same orientation. In particular access to the end is preserved.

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


When x>0, if S is positive definite and the other two tests are strict, then Ric_G(L,L)>0 for every nonzero null L wherever dx,dy are not both zero. This follows by considering the longitudinal and transverse contributions separately. The transverse estimate is strict also for a nonzero pair of rank one.

### The null set of T

At boundary points of {f≠0} take limits in the spacetime Ricci inequality for timelike vectors. In the interior of {f=0} put F=∇α. Here F is antisymmetric with i_T F=0, and F²=0 by the Killing wave equation and constant zero norm. In a null frame this forces F to be α wedged with a screen covector. Thus i_T *F=0 as well and ψ and C are locally constant. In G=g−Cα² the difference of connections is

    Γ′ᵏ_ij−Γᵏ_ij=−C(α_j F_i{}^k+α_i F_j{}^k).

Its trace is zero. The divergence gives 2C F_iℓ F_j{}^ℓ by vacuum and the quadratic term vanishes by i_T F=0 and F²=0. The resulting Ricci form is nonnegative since the contraction into F is orthogonal to a null vector. There is no finite-order or analyticity assumption at the null set.

## 3. Two explicit profiles

Let k=8/3. Apart from a small smoothing interval in §4 use

    x>0      H=b⁴,     v=k−16x²/5+23x³/15,
    x=−z<0   H=1+4z+6z²+kz³+z³/(1+z),    v=k.

The positive-side v decreases to one. The coefficient of b⁴ and the value v(1) will both enter at spatial infinity. To check (5) put

    X=P_x,    Y=P_y,   Z=P_xx,    W=P_xy,    N=P_yy,
    B₁=3X²−4P Z,    B₂=x(3XY−4P W)−2P Y,
    B₃=x²(3Y²−4P N)+4x P X+4P(1−P),
    A₁=x(X²−P Z)−P X,    A₂=x(XY−P W)−P Y,
    A₃=x²(Y²−P N)+x P X+2P(1−P),
    R=(B₁ B₃−B₂²)/(x²P),    D=(A₁ A₃−x A₂²−x X² P)/(x³P),
    E=(2x³v+x H'−H+1)/x².

Direct substitution gives

    S₁₁=B₁/(16P²),    det S=R/(256P³),
    x L̂₁₁=A₁/(4P²),    det L̂−a²/(x²P)=D/(16P³).

At y=0 the off-diagonal entry S₁₂ vanishes and S₂₂=E/(4H). The following exact rational polynomial certificate suffices. The divisions by P cancel identically as polynomials in y for arbitrary H,v before evaluating them. Write w=y² only in this calculation.

For negative x, expand in w. The table shows the degrees in z of the numerator and denominator of each nonzero coefficient, clearing rational constants. Every numerator and denominator has nonnegative coefficients and a positive leading coefficient. A dash denotes zero. The degree in w is at most the last column shown, except for B₁ where only the constant is used.

    term             1       w       w²     w³
    R              10/6     7/5     2/2     -
    D              10/6     7/5     3/3     -
    A₁              8/4     6/3      -      -
    B₁ at y=0       8/4
    E               2/2

Thus R,D,A₁ are strictly positive for z>0 and S is positive definite by continuation from y=0 at fixed z.

For positive x use only P>0. Put j=xv. Then 0≤w<H/j. In this case R has zero constant coefficient. For each row F=∑_{l=0}^n a_l w^l of the next table form the polynomials

    p_i=∑_{l=0}^i binomial(n−l,i−l) a_l H^l j^{i−l},     i=0,…,n.

These are the coefficients multiplied by j^i after substituting w=H u/(j(1+u)) and multiplying F by (1+u)^n. In the table are their degrees m in x.

    F           n    p₀    p₁   p₂   p₃
    R/w         2    10    14   17
    D           3     9    14   18   21
    A₁          2     6    10   13
    E           0     4

Each p_i is strictly positive at 1/4, 1/2 and 3/4. On each quarter with index t=0,1,2,3 expand p_i((t+X)/4)=∑ b_l X^l. The sums

    ∑_{l=0}^s binomial(m−l,s−l) b_l,   0≤s≤m,

are nonnegative. These are the coefficients after X=ξ/(1+ξ) and multiplication by (1+ξ)^m, proving positivity on the open quarter. Both tables can be verified by multiplication and differentiation in the displayed order. A complete calculation is appended, including the checks at the joining points. Thus D,A₁,R/w,E are positive. At y=0 the entry S₁₁ vanishes exactly since H=b⁴. For w>0 the determinant is positive so S₂₂ cannot change sign from its positive value at y=0. This proves (5) and strictness when y≠0.

## 4. Smoothing without losing the inequalities

Fix any finite bound B>|ψ| on the full exterior. We need the signs for |y|≤B. Choose δ small and L large. Take a smooth cutoff η from 0 to 1 on [0,1], constant outside, increasing, convex below 1/2, concave above 1/2 and symmetric in the sense η(1−s)=1−η(s). For example normalize the integral of exp(−1/(s(1−s))) on (0,1). Set

    χ(r)=η(1+log(r/δ)/L).

This is zero near r=0, one above δ, and |rχ'|+|r²χ''|=O(1/L). For x>0 multiply the nonconstant part of v by χ(x), leaving H=b⁴. For x=−z<0 write

    H=(1+z)⁴−z³ h,    h=χ(z)q(z),   q(z)=4/3+z−1/(1+z).

Leave v=k on this side. Near zero both profiles now agree smoothly, and the sign requirements on H−1 and v follow by interpolation. In the transition on the positive side v=k+O(δ²), v'=O(δ), e=v''=−(32/5)χ+O(δ+1/L). For R/w,D,A₁,E the coefficients in ascending w are, up to uniform O(δ) errors,

    R/w    512,   512,          0
    D      16/3,  448/9+4e,     128/3+8e/3,   0
    A₁     4,     8/3,          0
    E      6.

Indeed substitute H=b⁴ and independent jets v,v',v'' into the canceled expressions of §3. There are no negative powers of x, so it suffices to evaluate the constant at (k,0,e). All four values remain strictly positive for |y|≤B, and S₁₁(x,0)=0 still holds.

For negative x with z<δ write a₀=z h', d₀=z²h''. Here 0≤h≤1/3+O(δ) and a₀,d₀=O(δ+1/L). The canceled expressions again have no negative powers after substituting H, H_z=4(1+z)³−(3h+a₀)z², H_zz=12(1+z)²−(6h+6a₀+d₀)z. Up to uniform errors O(δ) the coefficients are

    R       0,                       512,                                 512,     0
    D       16/3−8h−16a₀−4d₀,       448/9−16h/3−32a₀/3−8d₀/3,           128/3,   0
    A₁      4,                       8/3,                                  0
    E       6.

In particular D,A₁,E and the w,w² coefficients of R are strictly positive. R has no w³ term here. To retain R at w=0 it suffices to show S₁₁(x,0)≥0. In the same variables

    B₁(x,0)= z [24h+24a₀+4d₀+O(z)(h+|a₀|+|d₀|)].

The error has this extra factor because the expression is polynomial in the bounded variables and vanishes identically for h=a₀=d₀=0. If χ≥1/2 then h≥1/6. Otherwise a₀≥0 and z²χ''≥−zχ' by convexity, so d₀≥−a₀−O(z²)h by q'>0 and bounded q''. In either case the leading bracket dominates the error, including when all three terms vanish. Hence at y=0 the diagonal entries are nonnegative and S₂₂ is positive, and for y≠0 use det S>0 as before. This proves the smoothed test for sufficiently small δ and sufficiently large L. No uniform bound on derivatives of order above two is needed. One fixes a smooth profile before varying λ.

## 5. Positivity by continuation. Helical projection at every inner end

For each fixed λ₀<1, up to any first zero of P on 0≤λ≤λ₀ the end is uniformly AF up to fixed positive rescalings depending continuously on λ, since P→H(λ)>0. The original open DOC has a smooth stationary time and two-way access. The sign computation gives timelike convergence for G wherever P>0. On each actual horizon P≥1. In stationary collar coordinates (v,s,p) with s>0 on the exterior, T=∂v and p on a compact cut, choose v with spacelike sections for g. Then g⁻¹(ds,dv)>0 there since ds raises to a future generator, and G⁻¹(ds,dv) has the same sign by the inverse formula and Ts=0. Also G⁻¹(ds,ds)=O(s), G⁻¹(dv,dv)=O(1). Consequently, for fixed sufficiently small ε>0,

    u=v−ε log s,      u ± (ε/2) log s

are temporal at small s by the negative mixed term. These estimates are uniform on the parameter interval. The AF end uses t±c r. Thus by proper-time-mass.md §§3,5–6 the metrics remain globally hyperbolic and admit stationary Cauchy times equal to u on the deep ends throughout the interval of positivity. To recall the closedness step, a free-sphere index bound gives a uniform linear bound on maximal proper time between distant time spheres. Compact timelike access gives a length bound on every compact slab of the limiting spacetime. Radu [arXiv:2610.09729, Lemma B.2] gives a temporal function there. Finite averaging and clipping then give the stationary Cauchy time. Each step is on the open DOC.

A first zero at λ_*<1, if any, is attained away from infinity and the horizons, at a point with f>0. Along the orbit there, waiting for a fixed positive T-time costs proper length proportional to √f P^(−1/4), diverging as λ↑λ_*. Original timelike connectors to and from a common far sphere still work, giving a contradiction to the uniform bound (3) of proper-time-mass.md for the fixed overall time difference. Thus P>0 for every λ<1. At a fixed point with f>0 take δ<f and let λ↑1. This proves (2). With ψ=2J·ω/r²+O(r⁻³), 1−f=2M/r+O(r⁻²), it implies |J|≤2M².

Here is the claimed angular projection with no axial field assumption. Let ℓ=T−Y be the null generator on the original horizon normalized by ℓv=1. It is stationary, Y is tangent to the cuts and independent of v. The degenerate horizon metric is invariant under both T and ℓ, the latter by vanishing of the null second form. Thus Y is Killing for its cut metric γ_H. Also f=−|Y|² there. The twist is constant along ℓ. Indeed ∇_ℓ T=∇_T ℓ is proportional to ℓ by commutation and the null second form. In a null frame this kills dα(ℓ,e) and hence (*dα)(ℓ,e) on both screen vectors e. Since T is tangent this gives dψ(ℓ)=0. Accordingly P and C on the horizon are Y-invariant. The G-horizon is null with the same null direction and cut metric

    γ_G = √P γ_H − C γ_H(Y,·)²/√P,

invariant under Y and with exactly the same area form as γ_H. Its determinant relative to γ_H is P−C|Y|²=1. This also applies when Y vanishes.

On u=0 map (s,p) to Φ_v(p), where Φ is the complete flow of Y on the compact cut and v=ε log s. The kernel of this projection is spanned by

    D=∂s+(ε/s)(T−Y)

with Y extended independently of s. As G(ℓ,∂s)>0 on the horizon and G(ℓ,ℓ)=O(s), one has G(D,D)≥c ε/s after shrinking ε. In fact G(ℓ,∂s)>0 follows also from the sign of G⁻¹(ds,dv). The mixed entries with unit cut vectors are O(1), and the angular block is γ_G+O(s). Taking the Schur complement gives a lower bound (1−O(s))γ_G on angular vectors modulo D. The flow acts by γ_G-isometries. The projection thus has area norm at most 1+O(s) on **all** two-planes in the slice, even though v may be unbounded. Its fibers are smooth radial curves for positive s, with fixed Φ_v(p). These arguments use only the regular product and nonexpansion of the original future horizon.

## 6. The outer cuts

Put j=|J| and take the polar direction along J if nonzero. In the original stationary end write

    g=−f(dt+ϑ)²+γ/f,
    f=1−2M/r+O₂(r⁻²),         ψ=±2j cosθ/r²+O₂(r⁻³),
    ϑ=±(2j/r) sin²θ dφ+O₂(r⁻²),      γ=dr²+r² dΩ²+O₂(r).

In the last line the orders are in scaled annular coordinates (dr/r,dω) and smooth sphere charts. These are the ordinary radial-gauge expansions used for the spin identification in quartic-ernst-spin.md, with monopole curl zero. Indeed the leading time connection is obtained by the Euclidean curl, giving ±2(J×x)·dx/r³. In the extrinsic curvature take half the symmetrized derivative. Its contraction against a radial normal and v×x is up to sign 3(v×ω)·(J×ω)/r², with trace term zero to leading order. The error is O(r⁻³) in this contraction. The ADM rotation integral after division by 8π is thus ±v·J. Reversing the sign of the leading time connection only reverses the sign of the azimuthal shift below.

Fix a number a>0. Take the sphere r=R, t=0 with λ=1−a/R, and first send R to infinity. Near this sphere put ρ=r/R, τ=Rt. Write

    d(ρ,θ)²=(aρ+2M)⁴−4j² cos²θ,
    I(ρ)=(aρ+2M)⁴−4j².

Both are positive for ρ>0 by |J|≤2M², even in the potential equality case. Since r⁴P tends to d², the metrics on fixed scaled annuli converge in C¹ to

    d(dρ²/ρ²+dΩ²) − (ρ dτ ± 2j sin²θ dφ)²/d.                     (6)

The convergence is uniform in smooth polar charts, with bounds allowed to depend on a and the annulus. In particular the scaled limit of the induced area density is

    √(d²−4j² sin²θ) sinθ = √I sinθ.

Its limit is independent of angle apart from the ordinary round density factor. The t=0 hypersurface in (6) is spacelike with radial unit normal to its sphere ρ ∂ρ/√d. Its shift is purely azimuthal and independent of φ. The trace of its extrinsic curvature on the sphere is therefore zero, by the formula in terms of the Lie derivative by the shift. The outward expansion for the sum of the future slice normal and outward unit radial vector is

    ρ I'(ρ)/(2√d I(ρ)) > 0.

Thus for R large the spheres are spacelike, have strictly positive future outward expansion and the two normal null directions have opposite radial velocities. Their areas tend to 4π√I(1).
It is useful that the original time t is temporal on the **whole** region r≥R. Indeed this is equivalent there to P>f²|ϑ|²_γ. With b=1−λ f,

    r⁴(P−f²|ϑ|²_γ)
       = (rb)⁴ (1+O_a(R⁻¹)) − 4j² + O_a(R⁻¹),
    rb = ar/R+2M+O_a(R⁻¹).

These bounds are uniform for r≥R, since b≤C_a/R and λ=1+O_a(1/R). The positive gap at r=R persists. The Cauchy time supplied by §5 need not equal t on this region.

## 7. Counting all components

For fixed large R use the particular subcritical metric just chosen. Translate the cut by a large positive T time h. On one common zero level of the Cauchy time, at depth s=η on every end, the entire cutoff sphere lies in the timelike past of the translated cut once h is large enough. This follows from timelike access, which holds with the very same curves as in the original DOC since C≥0, and from waiting on the outer sphere. Points sufficiently deep on the same end are outside that past by the infinite time cost. Each helical fiber of §5 therefore meets the past boundary in 0<s≤η.

By global hyperbolicity, the generators from these points are null geodesics normal to the outer cut, without earlier focal points. They reach the cut in the future outward direction. Indeed if they came from larger r, the last preceding crossing of r=R would have earlier t by §6, and the timelike segment of T there would give a timelike route to the cut. Normalize the future tangent by −G(T,L)=1. Its sign is fixed since T is timelike at the cut.

For every hit on the past boundary choose the segment ending at its **first** future meeting with the cut itself. The first meeting exists by compactness of the parameter interval on the given segment, and normality and the outward-direction argument apply to the shortened segment. Count only such segments. This costs no coverage.

As in LastLevel §3 the map taking the outer point to the hit of the past-directed ray on the common Cauchy section is smooth, and its area Jacobian is the null screen area ratio. On the set of directions hitting the required past boundary in one small end this ratio is at most one by the null optical equation. The images cover the respective angular spheres after projection, with the sets of directions disjoint for different ends. Explicitly, writing E_i for these sets, the hit time is smooth by Cauchy transversality (choose h so the whole cut is at positive Cauchy time). Angular differentiation of the hitting parameter contributes only a multiple of the null tangent, orthogonal to all angular Jacobi fields. The initial expansion in the past direction is negative. The null optical equation therefore gives a nonincreasing area ratio up to and including the hit, with zero if focal there. The sets E_i are Borel. Start with the closed conditions on the hit and remove the countable union of conditions that the geodesic meets the cut at an affine parameter between 1/n and the hit, measured from the chosen outer endpoint. Each of these conditions is closed by compactness and continuity of the hitting time. The area formula with §5 gives

    A_i ≤ (1+o_η(1)) ∫_{E_i} Jacobian dA_cut.

First sum over i, then let η decrease to zero at fixed R with h chosen after η. Next let R tend to infinity with a fixed, and last let a decrease to zero. It follows that

    0<A ≤ 4π √(16 M⁴−4j²).                                    (7)

In particular equality in |J|≤2M² has now been excluded. No parameter derivative of a solution of a maximal surface equation has been taken.

## 8. Strictness despite twist zeros

Suppose ψ is not identically zero on the connected timelike end. By analyticity in the strictly stationary region (Müller zum Hagen, or the analytic completion used in rotating-throat-v4.md §2 near infinity), its zero set there has measure zero. The strict spin bound from (7) ensures P at λ=1 is positive throughout a sufficiently distant end, since r⁴P→16M⁴−4j² cos²θ uniformly. Fix a large radius r₀ with f>0, df≠0 and P at λ=1 positive on r₀≤r≤2r₀. All nearby metrics are smooth and T uniformly timelike on this shell modulo translations.

Let E be the union of the sets E_i in §7. Use affine length l increasing to the past from the translated cut, with −G(T,L)=1 for the future tangent. For p∈E write l_p for the hitting value and J_p(l) for the null screen area ratio. Write j_p=J_p(l_p). For η small at fixed metric, ∫_E j_p dA_cut≥A/2. Consider the open ray segments 0<l<l_p in the outer half shell B={3r₀/2<r<2r₀}. Every counted ray spends at least c>0 affine length in B and has at least c left after every visit there, by the uniform velocity bound and crossing the inner half shell to the hit. The bound follows from the compact unit-energy null fibers for a uniformly timelike T. The constant is uniform for late parameters.

Project the ray segments over B to the stationary spatial quotient. This map is injective. All these points lie in the achronal boundary ∂I⁻(C_h) of the past of the translated cut. A common spatial point in B thus means the same event by timelikeness of T. A kink at such an interior event, continuing to the future on one segment after arriving on the other from a hit, gives a timelike route to the cut by push-up, impossible. Otherwise uniqueness and normalization give the same geodesic. The first-cut selection in §7 fixes the endpoint uniquely, so also p and l. No global achronality of the outer cut is required.

The volume Jacobian on these parameters for the quotient density |i_T dVol_G| is exactly J_p(l) dA_cut dl. Indeed the four-volume consists of T, the normalized null tangent and two screen Jacobi fields orthogonal to it, and |G(T,L)|=1. This can also be seen by a null frame determinant. The domain is Borel, the map is smooth locally before the hit, and the ordinary area formula applies by exhaustion. Thus, for any measurable bad region U in B,

    ∫_E j_p ∫_{ray in U} dl dA_cut ≤ Vol_G(U),

where the volume is the projected density. We used j_p≤J_p(l). By the measure-zero assertion and uniform bounds on this density, choose β>0 such that U={|ψ|<β}∩B has volume <cA/4 for all sufficiently late parameters. On the rest of B the strict Ricci inequality of §§2–4 gives Ric_G(L,L)≥d>0 uniformly by compactness, since dx≠0, y≠0 and T is uniformly timelike, also for the limiting metric on the shell.

For j_p>0, write θ=(log J_p)' in the past direction. We have θ(0)<0 and θ'≤−Ric_G(L,L). Integrating twice gives

    1−j_p ≥ −j_p log j_p ≥ c j_p ∫_{ray in B} Ric_G(L,L) dl.

The final bound is automatic for zero j_p. On integration, the total loss is at least c d (c A/2−c A/4)>0, independently of a,η,h,R once λ is sufficiently near one, R large and η sufficiently small for that metric. The limits of §7 now give strict inequality in (7).

## 9. Static equality

If ψ vanishes identically on the end, it does so on the entire component U of {f>0} containing the end, by strictly stationary analyticity. We show that U is the whole DOC. At any hypothetical relative boundary point T is nonzero null. Near it choose a smooth W with α(W)=1, and any smooth local field V in ker α. In U,

    α∧dα=0,      df(V)=−f dα(W,V),

by evaluation on T,W,V, using i_T dα=df. Thus the local flows of V preserve U in both directions, even right up to the boundary. Indeed the bounded logarithmic derivative prevents any first exit during a compact flow segment in the chart. The flows therefore preserve the relative boundary. On a product spatial section take the two independent horizontal fields in ker α. In coordinates write them as ∂₁+a₁∂₃ and ∂₂+a₂∂₃. Flow successively along them to make a graph through any boundary point. Both are tangent to the graph, since otherwise one further flow would give an open subset of the boundary. The local graphs agree through any common point by the flows. Their maximal immersed leaves saturated by T are pairwise disjoint null hypersurfaces. A maximally extended tangent null geodesic remains in the union since it follows the T-generator and the boundary is relatively closed, with tangent line continuous there.

This gives a spatially bounded invariant quasi-horizon, forbidden by Chruściel–Galloway [arXiv:1004.0513, Definition 2.3 and Theorem 2.5]. Here the relevant boundedness is only towards the AF end as explained after their Proposition 2.4. Hence the whole DOC is strictly stationary and static. The DOC is now analytic in stationary analytic charts, so the static classification [CC, Theorem 1.4] applies, with the three-dimensional positive energy condition on the doubled manifold as there. Equivalently use the static vacuum classification after exclusion of prehorizons. The exterior is Schwarzschild. Its horizon area is 16πM² and J=0, giving equality.

The proof of (1) uses positive mass and the optical inequality but does not assume an outermost minimal boundary in a maximal hypersurface. The argument with a helical projection at a regular horizon and a projected volume estimate on a fixed shell also works in the presence of several disconnected ends. Neither the projected volume nor the area argument gives control of the individual transformation periods.

## Appendix. Exact coefficient checks for §§3–4

Here are reproducible rational calculations. At the end the positive-side lists are constants at x=0 with general second jet e. In the negative-side check a,b,c denote h,a₀,d₀ and the last output item per row is the z-linear coefficient at w=0. The checks are finite polynomial identities and sign checks. These computations do not verify the geometric steps in a proof assistant.

```python
# Exact signs for the profile, including the transition jets
from sympy import Poly, Rational as Q, Function, symbols, diff, cancel, binomial
x,y,z=symbols('x y z')
H=Function('H')(x)
v=Function('v')(x)
P=H-x*v*y**2
X,Y=P.diff(x),P.diff(y)
Z,W,N=X.diff(x),Y.diff(x),Y.diff(y)
B1=3*X**2-4*P*Z
B2=x*(3*X*Y-4*P*W)-2*P*Y
B3=x**2*(3*Y**2-4*P*N)+4*x*P*X+4*P*(1-P)
A1=x*(X**2-P*Z)-P*X
A2=x*(X*Y-P*W)-P*Y
A3=x**2*(Y**2-P*N)+x*P*X+2*P*(1-P)
R=cancel((B1*B3-B2**2)/(x**2*P))
D=cancel((A1*A3-x*A2**2-x*X**2*P)/(x**3*P))
S=cancel((2*x**3*v+x*H.diff(x)+1-H)/(x*x))
F=[R,D,A1,B1,S]
def coeff(Q):
    p=Poly(cancel(Q),y)
    assert all(i%2==0 for (i,),a in p.terms())
    return [p.nth(i) for i in range(0,p.degree()+1,2)]
C=list(map(coeff,F))
def specialize(h,w,minus=False):
    u=x if not minus else -z
    def sub(f):return cancel(f.subs({H:h,v:w}).doit().subs(x,u))
    return [list(map(sub,c)) for c in C]
k=Q(8,3)
h=(1-x)**4
w=k-Q(16,5)*x*x+Q(23,15)*x**3
cp=specialize(h,w)
assert cp[0][0]==0
for a,n in [(cp[0][1:],2),(cp[1],3),(cp[2],2),(cp[4],0)]:
    assert all(c==0 for c in a[n+1:])
    for i in range(n+1):
        p=Poly(sum(binomial(n-j,i-j)*a[j]*h**j*(x*w)**(i-j)
                   for j in range(i+1)),x,domain='QQ')
        assert all(p(Q(t,4))>0 for t in (1,2,3))
        m=p.degree()
        for t in range(4):
            b=Poly(p.as_expr().subs(x,(t+x)/4),x)
            for l in range(m+1):
                assert sum(binomial(m-j,l-j)*b.nth(j) for j in range(l+1))>=0
        print(m,end=' ')
    print()
g=1+4*z+6*z**2+k*z**3+z**3/(1+z)
cm=specialize(g.subs(z,-x),k,True)
for a in [cm[0],cm[1],cm[2],cm[3][:1],cm[4]]:
    for c in a:
        if not c: print('-',end=' ');continue
        p,q=map(lambda t:Poly(t,z,domain='QQ'),c.as_numer_denom())
        assert q(0)>0 and min(q.all_coeffs()+p.all_coeffs())>=0
        print((p.degree(),q.degree()),end=' ')
    print()
# Origin jets, with arbitrary bounded indicated parameters.
e= symbols("e")
vv,ww=symbols('vv ww');vp=vv+ww*(x-z)+e*(x-z)**2/2
a,b,c=symbols('a b c')
u,l,m=symbols('u l m')
hm=u-l*(x+z)+m*(x+z)**2/2
jm=(1+z)**4-a*z**3
sub={u:jm,l:jm.diff(z)-b*z**2,m:jm.diff(z,2)-(6*b+c)*z}
for row in specialize(h,vp):
    print([Poly(cancel(f.subs(x,z)),z).nth(0).subs({vv:k,ww:0}) for f in row])
for row in specialize(hm,k,True):
    p=[Poly(cancel(f.subs(sub)),z) for f in row]
    print([t.nth(0) for t in p],p[0].nth(1))

```
