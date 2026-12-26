# A proper-time formula for the mass and a replacement for the maximal-graph continuation

This note gives two independent applications of an index comparison for timelike geodesics from a large sphere. In particular, it replaces the elliptic continuation of maximal graphs. It requires actual stationary spacetimes and hence does not remove the individual-period obstruction.

## 1. Statements

Use signature −+++, and timelike convergence Ric(U,U)≥0. Let a smooth globally hyperbolic spacetime have a stationary end in ℝ×{r>R₀} with r=|x|, t-translations acting by isometries of the full spacetime, ∂t future timelike near infinity. Write T for the generator and S_R(t) for the time spheres. Use the ordinary Lorentzian distance d, zero outside the causal relation, and put

    H_R(s)=max {d(p,p') : p∈S_R(0), p'∈S_R(s)}.

The maximum is finite and continuous in s by global hyperbolicity. The curves may leave the end.

**Proper-time formula.** Suppose the stationary Cartesian end has

    g_tt=−1+2M/r+O₂(r⁻²),   g_ti=O₂(r⁻²),   g_ij=δ_ij+O₂(r⁻¹),    M>0.       (1)

Then for any fixed sufficiently large R,

    H_R(s) = s − (3/2)(2π M)^{2/3} s^{1/3} + O_R(1)           as s→∞.          (2)

The same asymptotic holds with fixed spatial endpoints at any two stationary orbits in the two-way accessible region, using time separation by the flow. In particular −g(T,T)<1 throughout that region. This last conclusion does not require the sharp coefficient. For stationary vacuum the mass here is the rest-frame ADM mass by the stationary expansion. No information at an inner boundary enters (2).

**Uniform bound.** For a compact family of stationary ends uniformly η+O₂(r⁻¹) it suffices below to have

    H_R(s) ≤ C_R + 2 max(s,0)                                                   (3)

for those members which are globally hyperbolic with timelike convergence. There is no sign assumption on their mass in (3). Allow positive constant time and space rescalings depending continuously on the parameter by changing the factor 2. The initial sphere is always taken large in the common coordinates. The constant in (3) depends only on the uniform end data.

In particular on a stationary product with uniform two-way access, with finitely many regular ends admitting temporal clipping as in §6, global hyperbolicity continues throughout any smooth parameter path with timelike convergence and these asymptotics once it holds at one parameter.

## 2. The index test for an inward start

When H_R(s)>0 take any maximizing segment of proper length L=H_R(s) with unit future tangent K. Standard first variation gives orthogonality to both endpoint spheres. Its conserved energy E=−g(T,K) is positive. On S_R write N for the future unit normal in the cylinder r=R perpendicular to the sphere, and n=∇r/|∇r| for the outer normal of that cylinder. Let V=−g(T,N). Then

    K=aN ± v n,        v≥0,        a²=1+v²,        E=aV.
    V²=−g(T,T)+|T_tan|²,      |T_tan|=O(R⁻²) under (1).

Here T_tan denotes the projection into the sphere. The last bound becomes O(R⁻¹) for (3).

First assume (1) and the inward sign. We claim that when L is sufficiently large depending only on R and end data,

    E < 1 − M/(10R).                                                            (4)

Otherwise v²≥(9/5+o(1)) M/R, uniformly even as v becomes unbounded. Apply the second variation test starting at the free sphere, fixing the other endpoint. Take parallel spacelike unit vectors E₁,E₂ along the segment initially tangent to the sphere, completing to an orthonormal basis of K^⊥ by E₃ initially in span(N,n). Write 𝓡_i=g(R(E_i,K)K,E_i) in the convention Σ𝓡_i=Ric(K,K). The first two variation fields have coefficient 1 until proper time ℓ, while the third rises linearly from 0 to 1 there. All three coefficients then decrease linearly to 0 at L. They are admissible piecewise smooth variations, or one can approximate the coefficients in H¹. Maximality implies

    0 ≤ tr_S g(∇ K,·) + 1/ℓ + 3/(L−ℓ)
          + ∫₀^ℓ [1−(τ/ℓ)²] 𝓡₃ dτ − ∫₀^L Ric(K,K) dτ.                      (5)

For clarity the index contribution of a tangent start e is +g(∇_e K,e) with any normal extension of K. Indeed the boundary term in the second derivative of length is g(∇_e e,K) at the initial endpoint. The radial variation vanishes there. The negative Ricci integral, which uses no upper curvature control in the interior, is crucial.

The trace in (5) is

    −(2+o(1)) v/R,

since the n trace is 2/R+O(R⁻²) and the N trace is O(R⁻²), and a/v=O(√R). Take ℓ=(8/15)R/v. Over this entire initial portion

    r≥R/4,    𝓡₃=−2M/r³ + o(R⁻³).                                            (6)

We justify the uniformity, particularly for very large boosts. Set y=x/R, u=vτ/R on 0≤u≤8/15. On a fixed scaled annulus with y_u bounded, the time equation is dt/dτ=(E+g_ti dx^i/dτ)/(−g_tt). The stationary Christoffel formula gives Γ^i_tt=M x^i/r³+O(r⁻³), Γ^i_tj=O(r⁻³), Γ^i_jk=O(r⁻²). Consequently

    y_uu = −[M/(R v²)] y/|y|³ + o(1),       y_u(0)=−y(0)+o(1).

Indeed replacing (dt/dτ)² by 1 in the leading term costs O(M/R)+o(1), since (dt/dτ)²=1+v²+O((1+v²)/R) there. The error is uniform on bounded velocity sets. Along any sequence R→∞ take a subsequence with μ=lim M/(R v²)∈[0,5/9]. The radial limit has inward speed √(1+2μ(1/|y|−1)). Its time to radius 1/4 is at least √(9/10)·(2/3)(1−1/8)>8/15. Ordinary continuous dependence up to this smaller fixed time (stop first on a slightly larger annulus or at a large velocity) proves the radius bound.

The **bivector** K∧E₃ is initially ±N∧n, with no large boost factor, and is parallel. Its Cartesian change is o(1) since along this portion the connection coefficients are O(R⁻²) and the total coordinate length is O(R(1+a/v))=O(R^{3/2}). It remains the time-radial bivector up to o(1) by the radial limit. The full curvature is O(R⁻³). On the time-radial plane its tidal entry is −2M/r³+O(R⁻⁴), directly from −∂rr g_tt/2. This proves (6) without an error amplified by v².

Thus the first two terms of (5) sum to (−2+15/8+o(1))v/R, the radial curvature integral is nonpositive, and taking L≥100 R/v is impossible. The lower bound on v makes the length threshold uniform at fixed large R. This proves (4).

For the rough bound (3), only exclude E≥2. Then v is bounded away from zero. The same scaling has limit y_uu=0 under just the uniform O₂(r⁻¹) falloff. The bivector argument bounds |𝓡₃| by O(R⁻³), giving O(1/(v R²))=o(v/R) for the integral, with no need to determine its sign. This proves the uniform inward assertion.

## 3. Outward starts and the maximum over endpoint times

For any two points of the large sphere a future timelike curve on the stationary cylinder connects them at a fixed time cost B_R, uniform in the rough family. This follows from the asymptotics and the bounded length of shortest angular arcs. Every causal path between sphere events, including any subtrip, therefore has time change greater than −B_R by chronology. In particular H_R(s)=0 for s≤−B_R.

If a maximizing geodesic initially points strictly outward it must reach a radial maximum in the end before its first return to r=R. In the rough case E≥2 would imply a coordinate spatial speed bounded away from zero relative to dt at that point. There the radial acceleration is

    r̈ = |ẋ|²/r + O((ṫ²+|ẋ|²)/r²),

where dots are proper-time derivatives. This is strictly positive for large R, impossible. The zero radial initial speed case has E=V=1+O(R⁻¹). Thus for (3) every maximizer of length above the fixed threshold has E≤2.

We record the envelope argument. At s with a positive maximum, vary just the final endpoint by −hT along its orbit, h>0, varying the last part of any maximizing timelike segment smoothly. Timelikeness persists for small h and the first variation gives

    limsup_{h↓0} [H_R(s)−H_R(s−h)]/h ≤ E.                                   (7)

No differentiability of distance at a cut point is needed. A continuous real function with upper left derivative ≤D(s) for D continuous is bounded from above by integrating D. Subtract its primitive and a small positive slope, then take a maximum on the interval. A maximum away from the left endpoint contradicts the strict inequality. Use this separately on components where H_R exceeds the fixed threshold. Starting no earlier than −B_R gives (3).

## 4. The sharp travel time

Return to (1). At an outer turn r=A the radial acceleration is

    r̈ = |ẋ|²/A − M ṫ²/A² + O(A⁻³ ṫ² + A⁻² |ẋ|²),

using the mixed decay and the cone bound |ẋ|≤C ṫ. Since r̈≤0 there, |ẋ|²/ṫ²≤M/A+O(A⁻²). The unit condition and conserved energy then give E²≤1−M/A+O(A⁻²)<1. Thus throughout this outer excursion ṫ=1+O(1/r), |ẋ|²≤C/r, and

    ẍ=−M x/r³+O(r⁻³),           |(x×ẋ)·|≤C/r²,

where the dot outside parentheses denotes the derivative. Indeed E≤1 and the unit condition first give the speed bounds by the timelike rest frame of T. The coordinate equations then give the stated errors.

The angular momentum l=x×ẋ starts at O(R⁻¹/²) by orthogonality. At the sphere the angular covariant components of K vanish, g_ti=O(R⁻²) and the spatial leading metric is δ+O(R⁻¹), so the direct estimate is O(R⁻¹)+O(|ẋ|)=O(R⁻¹/²). While |l|≤1,

    r̈=−M/r²+O(r⁻³)≤−M/(2r²).

Integrating gives ∫r⁻²dτ ≤ (2/M)(ṙ_start−ṙ_end)=O(R⁻¹/²) on every such segment starting at the initial sphere. This closes the bootstrap through the entire first return, with a unique turn. Hence

    E=1−M/A+O(A⁻²),
    ṙ²=2M(1/r−1/A)(1+O(1/r))

on both legs, by evaluation at the turn and integration of the acceleration with respect to r. In particular the relative error at the turn is controlled, rather than estimating by an additive O(1/r²). The time spent before that first return is

    s_ext = 2∫_R^A (1+O(1/r)) dr / √(2M(1/r−1/A))
          = π A^{3/2}/√(2M) + O_R(√A).

For the whole trip s≥s_ext−B_R. With fixed R large, this implies A≤(√(2M)s/π)^{2/3}+O_R(1) for large s. Since 1−M/A+C/A² is increasing at large A, every outward maximizer has

    E ≤ 1 − (π M)^{2/3} 2^{−1/3} s^{−2/3} + O_R(s^{−4/3}).                     (8)

For bounded A use the strict bound at the turn. Formula (4) and the tangent case give (8) also for the other starts when H_R is large. It is large for all sufficiently large s just by waiting at the sphere. Apply (7) and integrate (8) to obtain the upper bound in (2), with bounded remainder.

For the lower bound follow an outgoing and returning radial spatial path on a single fixed ray, with coordinate speed |dr/dt|=√(2M(1/r−1/A)). It is timelike for large R. Choose A by continuity so the round trip takes time s, giving s=π A^{3/2}/√(2M)+O_R(1). The proper-time loss along this trial path is

    ∫ [M/r + (dr/dt)²/2 + O(r⁻²)] dt
      = 2∫_R^A (2M/r−M/A) dr / √(2M(1/r−1/A)) + O_R(1)
      = 3π √(M A/2) + O_R(1).

The integrals follow by r=A sin²θ, and the integrated r⁻² error is bounded uniformly as A→∞. This gives (2).

Fixed timelike connecting paths in both senses and cylinder arcs compare the distance for fixed accessible endpoints at flow separation s with H_R(s±C), above and below. Concatenation and the reverse triangle inequality suffice. For the same spatial point with T future timelike, the orbit gives a competing length s√(−g(T,T)). A past timelike T would already contradict chronology and two-way accessibility by taking a long negative-time orbit between two fixed connectors. The strict deficit in (2) now gives −g(T,T)<1 wherever T is timelike. It is automatic elsewhere.

## 5. A temporal function on a compact middle region of a limit

Let B=ℝ×Q be a stationary product with fixed translation T and smooth Lorentz metrics g_j→g_* on compact sets. Suppose the g_j are globally hyperbolic, timelike convergent with the uniform end data in (3). Assume two-way access for g_* to the stationary end, meaning every point lies to the timelike future and the timelike past of events on the outer cylinder. At any fixed compact set, the connecting paths can be taken with bounded times, in a common compact set, and timelike for all sufficiently large j by finite covering and openness of the timelike condition. For example connect to the centers of small coordinate boxes with a short extra timelike segment on either side and vary the endpoints inside those boxes.

Every compact spacetime set C therefore has a uniform proper-time bound for all future Lipschitz g_*-curves in C with g_*(ċ,ċ)≤−ε_c<0 almost everywhere. For each such curve the strictness and the bounded coordinate speeds imply it remains timelike for all late j. Append the two connectors for that j. The total change of the stationary time between the two cylinder events is bounded above independently of the curve. Use (3) and pass to the limit in the original segment length. This is precisely the hypothesis of Radu, arXiv:2610.09729, Lemma B.2, including the independence of the bound from the individual ε_c. Hence every compact slab has a neighborhood with a smooth temporal function. This use of the lemma needs no global hyperbolicity of g_*.

Here is how to make that function stationary where needed. Fix a compact spatial annulus K and an event o on the cylinder at time zero. Choose a>0 so for every x∈K there are timelike paths

    (−a,x) ≪ o ≪ (a,x)

lying in a common compact spacetime set. This uses time translation, waiting on the outer cylinder and the finite access families. Take a temporal function τ near that set together with [−a,a]×K, using the lemma on a larger compact set. Then τ(−a,x)<τ(o)<τ(a,x) with uniform gaps. Choose a smooth nondecreasing cutoff χ changing from 0 to 1 within those gaps. Put

    G(t,x)= t + ∫_{−a}^a χ(τ(u,x)) du.

On a neighborhood of ℝ×K, its differential is the integral of the translates of d(χ∘τ), since the integrated u derivative is 1. It is strictly temporal by convexity: the nonnegative weights are nonzero on a subinterval for each x, and the metric is stationary. Also TG=1. In particular no assumption that T is causal at x or that τ increases along its entire orbit is needed.

## 6. From compact middle to the full product

Assume each end has a stationary temporal gauge t_e, Tt_e=1, with a radial coordinate b tending to +∞, such that t_e±c b are temporal there with a common c>0 locally uniform in the metric parameter. These assumptions imply bounded radial speed in t_e. They hold in the AF end with b=r. At any smooth future horizon collar use invariant defining coordinate λ>0 and regular advanced time v with Tv=1 and g⁻¹(dv,dλ)>0 at the horizon. For clarity g⁻¹(dv,dλ)>0 just says that v increases along the future null normal g⁻¹dλ there, a condition on the horizon section. We have g⁻¹(dλ,dλ)=O(λ), g⁻¹(dv,dv)=O(1). Take b=−log λ and t_e=v+εb. For fixed small ε>0 and c=ε/2 the negative mixed term of size ε/λ dominates O(1)+O(ε²/λ). This works equally at zero and positive surface gravity, does not require circular coordinates and applies to the stationary transformed collars with the same sign. If particular circular gauges are desired, their speed bounds are also immediate from the lapse and radial inverse estimates with b=1/s_i or −log s_i for degenerate or nondegenerate ends.

Choose compact gluing interfaces, a reference cylinder event and the access families to and from the interfaces first. Their time changes and the differences of the end gauges from t there are bounded. Include their projected paths in K. Normalize G at the reference event. Evaluation along these paths bounds |G−t_e| on the interfaces by a constant B independent of later enlargement of K. Thus before constructing G we can also include in K the full transition bands on which a nonnegative smooth profile b₀(b), initially larger than B, decreases to zero with |b₀'|<c. Clamp G between t_e±b₀. The result is temporal on each smooth piece, agrees with G near the inner interfaces, and is exactly t_e beyond the bands. Smooth the stationary spatial differences only on a compact transition, leaving the ends unchanged. This preserves temporality by convexity and locally uniform strict cone margins, for instance using local convolution and the partition of unity error tending to zero.

This gives a global stationary temporal function on the limit product with the prescribed end behavior. Every level is Cauchy. Indeed finite temporal change prevents escape to infinity in an end, and on a compact spatial set the derivative on future causal vectors is bounded below by a positive constant times a fixed stationary auxiliary norm. The time then has to diverge on every inextendible causal curve in each direction. Thus the limit is globally hyperbolic.

For openness, given such a function at one parameter, use the same spatial corrections on a compact middle and the smoothly varying end times on the ends, interpolating in fixed compact transition bands. The strict inequalities persist there by compactness modulo translations. The same speed argument gives the Cauchy property. If one only knows global hyperbolicity to start, use any global temporal function and the averaging and clipping argument to make a stationary one. This proves the path assertion by open and closed continuation.

## Comparison

For comparison, the radial out-and-back phenomenon in Schwarzschild has been treated in the twin-paradox literature, e.g. Sokołowski, arXiv:1203.0748. The issue here is the **upper** bound over all causal curves in an arbitrary interior. At no point is the maximum assumed to be a radial geodesic or even to remain on the end. At infinity the same Kepler comparison coefficient governs all accessible pairs of stationary orbits.
