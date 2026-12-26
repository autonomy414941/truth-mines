# Equality on every open ray and the last radial level

This is the final part of the proposed argument in README.md. Use the flux, gauge and metric conclusions there, and the Cauchy times of CompactThroat.md. Write ℋ_q for the area of a regular horizon section for g_q. All q→0 limits in the spacetime below are on fixed compact sets. The constants in the Cauchy construction can depend arbitrarily on q>0.

## 1. The charge lower bound

At a degenerate electrovac Killing horizon write the Gaussian null form as

    2dv(dλ+λ h_A dx^A+λ² F_s dv/2)+h_AB dx^A dx^B.

Here h_A is a one-form and h_AB the angular metric. All coefficients are independent of v. Put ω=h_A dx^A/2 at λ=0. The angular Ricci equation there is

    Ric(h)_{AB}=h_A h_B/2−D_{(A}h_{B)}+Ric(g_q)_{AB}.

For example at λ=0 the extra diagonal connection entries Γ^v_{Av},Γ^λ_{Aλ} are −h_A/2,+h_A/2. The λ derivative of Γ^λ_{AB} contributes D_{(A}h_{B)} to the spacetime Ricci tensor, while the two connection squares contribute −h_A h_B/2. Terms containing transverse derivatives of the angular metric drop out by v-independence and the double zero of g^{λλ}.

Raychaudhuri along the horizon gives Ric(g_q)(K,K)=0. In the convention [R, (3.1)], Ric_{ab}=2(F_{ac}F_b{}^c−g_{ab}F_{cd}F^{cd}/4) for the real Maxwell field F=F_q. Hence its generator-screen components vanish. Write e,b for the flux densities of *F,F on the oriented section. The normal component has magnitude |e|, the tangential component has magnitude |b|, F_{cd}F^{cd}=2(b²−e²), and the angular contraction F_{Ac}F_B{}^c=b²h_AB. The tangential Ricci tensor is (e²+b²)h_AB. Taking half the trace gives the Gaussian curvature

    K_h=|ω|²−div ω+e²+b².

Consequently ∫(|ω|²+e²+b²)=4π, ∫e=4π√(1−q²) up to orientation, and Cauchy–Schwarz gives ℋ_q≥4π(1−q²). At equality for q=0 we have ω=b=0 and constant e. The area is continuous at q=0 by regularity of the horizon data.

## 2. One family of outer cuts at a fixed radius

Only the outgoing expansion is needed. We give the end calculation to specify exactly which part of [R, §4] is used. Write ρ=|y| in the completed end, R a large *fixed* number, and x=1/ρ in this section only. At q=0 the regular conformal metric is

    Ω_c g₀=−(dτ+ϑ₀)²+γ̂.

Indeed dϑ₀=−2 *_{γ̂}(m̂ dŝ−ŝ dm̂) by [R, (4.7)], analytic and closed on the completed ball. Its radial primitive is analytic, O(ρ) in Cartesian components, with no radial component. Thus a short past null cone from (τ,y)=(0,0) has generators

    τ=−l+O(l²),   y=l ξ+O(l²),     |ξ|=1,

with smooth angular remainders, using conformal affine parameter l. Their spatial map is a diffeomorphism onto a punctured neighborhood after shrinking. In the variable l ξ it is the identity plus an error with differential O(l), so is injective on the small ball and covers a smaller one. Let L be the future outward g₀-affine generator −Ω_c ∂_l. Its Killing energy is −g₀(S₀,L)=1 by conformal stationarity and normalization at the vertex. For an affine r with ∂_r=L we have rl→1. The induced metric on the screen tends to the unit sphere metric in ξ, with smooth O(l) remainder by conformal rescaling. Its area density A relative to that sphere is 1+O(l) and θ=∂_r log A=O(l²). Raychaudhuri in the future direction gives

    ∂_r θ=−θ²/2−|χ̂|²−2∑_A F₀(L,e_A)²≤0.

Thus θ≥0 and A≤1 on this cone. A change of section adds multiples of L to angular derivatives and preserves that screen calculation.

Cut at x=R, using the spatial angles ω=y/ρ, and translate by 1/R in τ. This gives τ=v_R(ω)/R with v_R=O(1/R) in every fixed angular norm. Indeed solve ρ=l+O(l²) and ω=ξ+O(l) at the cut. Denote the translated cut by C₀. It has area ≤4π and future outward expansion ≥0. There is no need to intersect two cones.

To pass to q>0 set

    L_R=1+qR,  a=qR/L_R,   z=log(x/R),   y⁰=Rτ/L_R².
    C_q is the graph z=0, y⁰=v_R(ω).

In |z|≤log 2, put B=1−a+a exp z. The metric L_R⁻² g_q equals

    −exp(2z) B⁻²(dy⁰)²+B²(dz²+dω²)

up to O(R⁻¹) in every fixed coefficient norm, including one a derivative at fixed rescaled coordinates. Here dω² denotes the round metric. For the derivative bound use [R, (4.34)–(4.35)]. More explicitly D_q/(4f)=q²+(1+q²)Ω_c+2q m̂√Ω_c. Multiply by x²/L_R², using 1/L_R=1−a and q/L_R=a/R. This gives B²+O(R⁻¹) with the same derivative estimate by the quadratic polynomial in a. The rescaled connection is

    Rϑ_q/L_R²=R(1−a−a/R)²ϑ₀+a(1−a)ϑ,

whose angular coefficients are O(R⁻¹) even after one a derivative, since ϑ₀=O(ρ²), ϑ=O(ρ) in angular components. Also x⁻²γ=dz²+dω²+O(R⁻¹) by the completed metric. This proves the assertion uniformly because B≥1/2.

Take the future normal by normalizing the orthogonal projection of ∂_{y⁰} on the normal plane, and the outward normal by orthogonalizing ∂_z against the section and that future normal. In the model at z=y⁰=0 the expansion of their sum is 2a, the radial logarithmic derivative of the area density. The expansion in the rescaled metric is a smooth expression in metric first jets and immersion second jets on a uniformly nondegenerate set. Thus the a derivative of the actual expansion is 2+O(1/R). Its value at a=0 is nonnegative, so the outward expansion is positive for all q>0 at this same R. The derivative proof uses no strict initial area deficit. The constants may depend on the spin of the given end. Neither small angular momentum nor a path to a bifurcation slice is used.

For all q the end cylinder x=R is timelike, T future timelike, and the prescribed cuts are smooth in q as compact embedded spheres of the stationary product. In x≥R there is a temporal function vanishing on C_q. Near the cylinder use y⁰−ζ(z)v_R(ω) with a cutoff ζ equal to one near zero and zero before log 2. Its correction is small in C¹ in the displayed metric. Continue by y⁰ outside, where dτ is temporal by the same metric bound at each local radius. Along cylinder generators the function increases strictly.

## 3. An area estimate retaining each local deficit

Fix q>0. Take one smooth Cauchy slice Σ={G=0} from CompactThroat.md, with TG=1, equal to the circular slice in the deep throat. Write C_h for the translate of C_q by stationary time h. For h sufficiently large C_h lies strictly to the future in G. Fix η>0 in the circular part. In each angular direction the radial segment of Σ with 0<s≤η meets ∂I⁻(C_h) for all sufficiently large h.

To prove this, the compact sphere s=η lies in I⁻(C_h) eventually. From each point timelike access to the distant timelike end holds by stationary lifting. Continue there to the cylinder x=R and wait along its timelike orbit. Openness, compactness and a further common time translation give the assertion for the entire sphere and all later h. On the other hand |ds/dG|≤Cs² until s=η, so reaching that sphere from s sufficiently close to zero would cost more G-time than max_{C_h}G, which is finite for each h. This gives the separation by continuity. No smoothness of the separating front is asserted.

Global hyperbolicity and compactness of C_h give ∂I⁻(C_h)=J⁻(C_h)∖I⁻(C_h), using closedness of the causal relation and timelike approximation. Each boundary point under consideration joins C_h by a null geodesic normal to it, without a focal point strictly between the two endpoints, by the normal first variation and null index theorem. It reaches C_h with the future outward normal. Indeed the other normal has negative transverse radial velocity, so the final preceding portion would lie in x>R. At its last earlier crossing of the cylinder the translated end temporal function of §2 would be strictly negative. Following the cylinder orbit from this crossing would give a timelike path to C_h, contradicting membership on the past boundary by push-up. The signs of the two radial velocities persist from the displayed model by the uniform perturbation bound.

Identify C_h with C_q by translation. Start from every point of C_h and follow the past-pointing negative of the future outward null normal, with the latter normalized by −g_q(S_q,L)=1. Extend each ray maximally in the open DOC, even after cut or conjugacy. Every ray hits Σ exactly once by the Cauchy property. In using this property, a maximal null geodesic with an interior endpoint as a causal curve could be extended by the local geodesic equation, for instance after normalizing its tangent by a local temporal differential. Thus the past extension is inextendible as a causal curve. The map X_h:C_q→Σ assigning the hit is smooth by smooth geodesic dependence and transversality to Σ, also at conjugate hits.

**Fixed-slice comparison.** The next argument needs only the stationary Cauchy time, access to the outer cylinder, infinite time cost at the inner end, the stated angular projection estimate, the positive initial outward expansion with the radial directions above, and null convergence. Its conclusion is (1) for every fixed regular finite patch. There is no assumption of global regularity of the front.

Let E_{h,η} consist of precisely the initial points whose hits belong to ∂I⁻(C_h) and to the closed end portion 0<s≤η in Σ. It is closed in the compact sphere. By separation and the preceding normal argument the image of E_{h,η} under π_ang∘X_h is the entire limiting angular sphere. This map is smooth on a neighborhood of that set. Let J_q(l,p) be the unsigned screen area ratio from the initial cut at affine distance l into the past and let l_h(p) be the hitting distance. Differentiating the variable hitting distance adds only a multiple of the null tangent to the Jacobi fields, which are orthogonal to that tangent by the normal initial data. Thus the area Jacobian of X_h is exactly J_q(l_h(p),p), including at a focal point where it vanishes.

With the target area form from README.md §5 we obtain

    ℋ_q ≤ (1+o_η(1)) ∫_{E_{h,η}} J_q(l_h(p),p) dA_q(p).

For an elementary justification, the critical values of the composite map have zero area by Sard. Cover the regular set by countably many open sets of injectivity and make their intersections with E_{h,η} disjoint in the domain by successive subtraction. Ordinary change of variables on these Borel pieces bounds the area of the union of their images by the sum of the Jacobian integrals. The projection estimate gives the stated factor uniformly for s≤η. Multiple images only increase the sum. The argument uses a smooth hitting map on a fixed slice and no area regularity of its image as an achronal front.

Up to and including the hit on E_{h,η}, the ratio is nonincreasing from one by null convergence, positivity of the initial future expansion, absence of earlier focal points and continuity at a possible focal endpoint. Now fix a compact patch P⊂C_q on which the unshifted rays exist through l=b and are free of focal points there and earlier. Its entire finite ray tube is compact. After sufficiently late translation it lies in G>0, so all hits on P occur after b. Therefore the integrand extended by zero off E_{h,η} is bounded by J_q(b,p) on P and by one elsewhere. Take η↓0 with h chosen sufficiently large for each η. This proves

    ℋ_q ≤ |C_q|_q − ∫_P (1−J_q(b,p)) dA_q.                  (1)

In particular ℋ_q≤|C_q|_q. No control of the late translations or the cut loci uniform in q is needed.

By §1 and §2, continuity at q=0 now gives ℋ₀=|C₀|₀=4π. Let any g₀ ray exist through a finite segment in the open DOC without focal points. Use a small closed initial patch and the same length b, with a slightly longer regular segment if necessary. Smooth dependence preserves existence and nonfocality there for all sufficiently small q>0. Letting q↓0 in (1) shows that the continuous nonnegative function 1−J₀(b,·) vanishes on the patch. Thus the area ratio is one along every such segment. A first focal point still in the DOC would contradict continuity from below. Raychaudhuri now gives vanishing of the full null second form and F₀(L,e_A)=0 on every open ray. The same identities hold on the original end side of C₀ by §2 and equality in its area bound. This proves equality on both sides without assuming global hyperbolicity at q=0.

## 4. Developing the rays

Use u for the parameter of S₀, translated from the initial cone, and the initial directions ξ on it as angular variables, transported along the rays. Denote S₀ by S′ and the norm of the asymptotic coefficient vector S of README.md §2 by J. Translate the rays by S′. The angular screen stays round, and g₀(S′,L)=−1 by Killing conservation. Thus the development is a local diffeomorphism as long as the rays exist. No injectivity has yet been assumed away from the end.

In any such chart ∂_r=L for an affine r chosen first at infinity. The metric has the form

    g₀=dω²−2du dr−f₀du²+2a_A du dx^A,

where dω² is now the round metric in the initial direction ξ, f₀=|Φ₀|²−1, and all coefficients are u-independent. We have (F₀)_{rA}=0. As in [R, (4.19)–(4.23)], with oriented unit sphere area form dA,

    F₀=du∧d Re Φ₀+(∂_r Im Φ₀)dA.

The volume density is the sphere density, (F₀)^{Au}=0 and (F₀)^{ru}=∂_r Re Φ₀. Maxwell divergence in the u-component and closure in the rAB-components give ∂_r² Re Φ₀=∂_r² Im Φ₀=0. From Φ₀=−(m̂+iŝ)/√Ω_c at infinity we have Re Φ₀/r→−1 and Im Φ₀→−S·ξ. Fix the affine origins by r=−Re Φ₀. This changes the angular tangents only by multiples of L. Then, writing c=Im Φ₀ and choosing the polar axis along S when J>0,

    Φ₀=−r−iJ cos θ,    F₀=dr∧du,   dc=*_{round} a,
    a=−J sin²θ dϕ,     Δ=r²+J²−1,
    g₀=−Δ du²−2du dr+dθ²+sin²θ(dϕ−J du)².

These identities hold throughout the open development by the same transport equations, without a continuation assumption on the original vacuum metric. In particular the spacetime is locally a product after shifting angular coordinate by −Ju.

Define the ambient endomorphism A by A^i_j=g₀^{ik}(F₀)_{kj} and P=A², and define K′=PS′, B′=(I−P)S′. These tensors are smooth on the original completed product regardless of where the development has been established. On the developed set, P is the self-adjoint projection to the Lorentzian factor, B′=−J∂ϕ and

    AS′=grad₀ r,   K′=A grad₀ r,   grad₀ r=−K′+Δ L,
    g₀⁻¹(dr,dr)=Δ,                g₀(K′,K′)=−Δ.

The first identity also follows directly from i_{S′}F₀=−dr everywhere. On Δ>0 the formula

    L=(grad₀ r+K′)/Δ                                             (2)

defines a smooth stationary ambient field, so distinct developed points at the same r cannot coincide. If they did, uniqueness of its flow back to a common sufficiently large level would contradict the embedded end chart. Different levels are distinguished by the ambient function r. The chart at infinity is embedded for all u by the spatial cone parametrization and the free stationary product. For J>0 the B′-flow on every full level has common period 2π/J, including its poles.

## 5. The last full level

The pullback of F₀ to H vanishes by b=0 from §1 and the Maxwell generator condition. The stationary field is tangent to H. Consequently r is constant there, say r_H. On E one has

    r=2 Re(1/(1−σ))−1>−1

by f<1. On the completed spatial quotient, inverse images of closed bounded r-intervals are compact, since r→∞ at the only distant end. Work throughout in the regular horizon-penetrating product of §1 of README.md.

Follow the full spheres from infinity down the connected open interval on which all rays exist in E and Δ>0. Its lower endpoint r_* is finite by r>−1. Write U for the spatial image and Λ for the set of limits as r↓r_*. This set is nonempty compact. It is exactly the boundary of U in the completed quotient. Indeed compact subintervals inside the developed interval have compact images by smooth dependence on the compact sphere, and a sequence escaping to r=∞ cannot converge there. Conversely all limit points at r_* are outside U. If Δ(r_*)>0 and Λ avoids H, the smooth stationary field (2) on a compact spatial neighborhood gives uniform continuation of the whole sphere past r_*, impossible. The time component also stays bounded on every finite continuation interval by stationarity.

We claim dr≠0 everywhere on Λ. If it vanished at one point then K′=A grad₀ r=0 there. For J=0, B′ vanishes by continuity from U, contradicting S′≠0. For J>0, B′ would equal S′ at the point and all along its complete S′-orbit by stationarity. Choose representatives of approaching points on a regular stationary time section. The corresponding B′-orbits are periodic with fixed period 2π/J in spacetime itself. They stay on the same r-level. In the regular product, |dt(B′)| is uniformly bounded over any compact spatial strip r_*≤r≤r₁ by stationarity. Hence these finite orbits stay in a common compact spacetime box. Extend the fields smoothly across H locally for flow dependence, or use the abstract stationary collar. One stationary coordinate box actually suffices. The limiting spatial point is fixed by B′ under this supposition, and S′ is a constant translation in any stationary product chart. Take a convex spatial coordinate ball about this point, using a smooth extension across the boundary where necessary, and take a time interval containing the entire limiting segment with positive margin. On a slightly smaller closed box still containing the segment in its interior the smooth field is Lipschitz with constant C. Up to first exit the distance to the limiting trajectory is at most the initial distance times exp(2πC/J). For sufficiently close starts this is smaller than the margin to all faces, excluding first exit. This is the single normed-space domain needed in LastLevel.lean, with A equal to the endomorphism used in (2), v the constant S′, and B′=v−A²v. Continuous dependence on [0,2π/J] forces the limiting S′-orbit to close. This contradicts freeness of the time translation. The argument would fail if only spatial periodicity were known.

At each interior point of Λ take a small submersion box for r. The connected half r>r_* is entirely in U, because U is relatively open and closed there and meets it. Hence Λ is the whole level locally. At a point of Λ on H the same argument applies in a boundary half-box, since r is constant on H and dr≠0. The half-box on the DOC side has r>r_* by approach from U. Thus Λ∩H is open and closed in H and no interior part of Λ accumulates there. When Δ(r_*)>0 contact with H is impossible since dr there would be a nonzero conormal to a g₀-null horizon. The extension observation then excludes Δ(r_*)>0 altogether. We have Δ(r_*)=0.

Any nonempty interior remainder of Λ is now a compact regular level in the quotient. Saturate it by stationary translations. The result is closed in E and smooth, and null also for the original metric because on T-invariant covectors

    g⁻¹(dr,dr)=(D₀/4)g₀⁻¹(dr,dr)=0

there by the linear transformation. Each connected component is invariant separately, since the time group is connected. There is a short way to conclude here. Each such component has a conormal dr of constant causal orientation. A projected future timelike loop through it exists by two-way access and waiting in the timelike end. Every crossing is transverse and has the same sign since dr is null on the component. There are finitely many crossings by compactness of the parameter circle and closedness. Their algebraic count is nonzero, contradicting simple connectivity of the spatial section. For example use a compact tubular neighborhood and integrate a transverse unit-mass bump times the differential of signed tubular distance. The result is the algebraic count and is zero since the closed one-form is exact.

Alternatively a null geodesic initially tangent is locally a generator and remains in the saturated set for its entire maximal interval in E. At any interior parameter endpoint the point remains in the closed smooth hypersurface and its velocity is tangent by continuity, so local uniqueness continues the generator. This checks the disjoint leaves, invariance, closedness and tangent-geodesic condition of [CG, Definition 2.3]. The original DOC is globally hyperbolic, stationary AF, is a product by [CC], and satisfies the null energy condition. Thus [CG, Theorem 2.5] excludes this remainder. It follows that Λ=H by nonemptiness and connectedness, and U fills the open quotient since it has no interior boundary.

In particular J≤1 by the root condition. At a pole p of H, T=K there and ∇_T T=0 there, since ∇_K Z=∇_Z K=0 at a zero of Z. Thus f=df=0 at p, and f₀=4f/D₀ has vanishing differential there as well. The limiting projection P remains self-adjoint with P²=P and trace two. Its image and kernel are complementary orthogonal nondegenerate planes, so the positive signature of the kernel persists by continuity. At p, g₀(B′,B′)=g₀(S′,S′)+Δ=0 implies B′=0. In the product, i_{K′}*_{g₀}F₀=0, an identity passing to the limit. Hence dc=i_{S′}*_{g₀}F₀=0 at p. Differentiating f₀=r²+c²−1 yields 2r_* dr=0. Since dr≠0, this excludes every J<1 and gives r_*=0, J=1.

## 6. Inverting without a pole on the ergosurface

Write t=(4/d₀)u so ∂t=T, R=r+1, φ=ϕ+∫J/Δ dr, Σ_K=R²+J²cos²θ. In these coordinates the invariant tensor γ=f g+T♭⊗T♭ is exactly [R, (4.25)], by the algebraic Harrison identity γ=f₀g₀+S♭₀⊗S♭₀. The norm and twist are [R, (4.26)]. Compare to Kerr in Boyer–Lindquist coordinates with this same t. Write α=g(T,·), α_K=g_K(T,·). Directly
S♭₀=α−f W₀/D₀=−(r²+c²−1)du−(r²+c²−1)dr/Δ−J sin²θ dφ.
Since r²+c²−1=Σ_K f and α_K=−f dt−2JR sin²θ dφ/Σ_K, the basic form
λ=(α−α_K)/f = W₀/D₀ + dt − Σ_K du − Σ_K dr/Δ − J sin²θ dφ
is smooth even at f=0, with λ(T)=0 by W₀(T)=d₀−D₀ and D₀=4/Σ_K. On f≠0 equality of γ,f and twist implies dλ=0 on both signs of f. Indeed the stationary shear dt↦dt−λ identifies the two metrics pointwise, fixes T and pulls α_K to α. It preserves orientation and acts trivially on basic forms. In α∧dα the discrepancy from the pointwise sheared Kerr expression is f α∧dλ, so equality of the twist gives α∧dλ=0 and contraction with T yields the result. Continuity gives closedness on the explicit zero set as well. The base (0,∞)×S² is simply connected, so λ=dχ and t↦t−χ gives the global stationary isometry to the Kerr exterior, including the axis by smoothness. Its time orientation is fixed at infinity.
