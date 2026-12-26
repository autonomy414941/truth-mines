# At least two nonzero component Komar masses in any disconnected configuration

Paper candidate. The input is the smooth one-ended four-dimensional stationary AF vacuum I⁺-regular class in [the rotating throat paper](../RotatingThroat/README.md), now with finitely many components. The argument uses that paper through §3 of LastLevel, the end estimates from [NonrotatingEnds](NonrotatingEnds.md) and §§1–2 of [the main note](README.md) through the construction of the Cauchy time. It does not use a spinor estimate, a last-level argument, or continuation of a global rotation.

**Claim.** If the horizon is disconnected, there must be at least two components with nonzero individual Komar mass for T. In particular there cannot be several components with all but one nonrotating degenerate, even if the exception is nondegenerate. More generally if all periods vanish, the sum of the squares of the component masses is at most the square of the ADM mass. It is strictly less if a zero mass component occurs. This last inequality is useful on its own because the ADM mass is the signed sum of the component masses.

## 1. Local collars without a bifurcate-sphere assumption

For clarity here are details for using local rigidity in a mixture of cases. The complete stationary T action on the smooth nonexpanding horizon makes it ℝ × S² as in the revised argument, T=∂t, with the time-zero section transverse to the future generators. The slicing-normalized future null generator V satisfies Vt=1 and commutes with T. Hence V=T−Y, where Y is tangential to the sections and independent of t. On the sphere Y is Killing since T and V both preserve the induced null metric. If Y=0 then T generates the horizon and the vacuum zeroth law applies. Otherwise the flow of Y is periodic with a common minimal period P. Indeed Y has a zero, and its derivative at a zero generates a nonzero skew rotation. A time returning that derivative to the identity fixes a frame and gives the identity isometry.

Take the abstract two-sided stationary tube of [the rotating throat paper](../RotatingThroat/README.md) §3. On its central hypersurface identify times modulo P. All V-orbits there have common period P. Total geodesy gives ∇_A V=ω(A)V for tangents A, and put k=ω(V). Then i_V dω=0. In fact R(V,A)V=dω(V,A)V, and the screen part of Ric(V,A) vanishes by the pair symmetries and R(X,Y)V=dω(X,Y)V for tangents. Vacuum gives the assertion. Thus ℒ_Vω=dk. Integrating the pullback by the V-flow through P proves that ∫₀ᴾ k∘Fl_s^V ds is constant. Write this constant as Pκ. The area-preserving action on the sphere shows that κ is the area average of k on any t-section, exactly the mean in the revised argument. When κ=0 use #999 on the unquotiented tube.

For κ≠0 solve V(a)+ka=κ on the quotient. The positive solution

    a(p)=κ [∫₀ᴾ exp(∫₀ˢ k(Fl_u^V p)du) ds] / [exp(Pκ)−1]

is smooth, T-invariant, and the unique periodic solution by the linear ODE. The generator K=aV has surface gravity κ. Since ∫₀ᴾ 1/a∘Fl_s^V ds=P by the logarithmic derivative equation, its time-P map upstairs is the T-translation by P.

Apply O. Lindblad Petersen arXiv:1903.09135, Corollary 2.13 and Theorems 1.4–1.5, exactly as in the proof of Theorem 1.23 on the quotient tube for this single component. The compact totally geodesic null hypersurface in the smooth time-oriented vacuum quotient has the specified constant nonzero normalization. The null time is defined by the unique transverse null field L with g(L,K)=1 orthogonal to ker(∇K) on the hypersurface. In particular this construction is invariant by T. Corollary 2.13 on a smaller tube supplies the compact Cauchy horizon used in Theorem 1.4. The extended K commutes with the null time coordinate vector and hence commutes with T by the transport formula and commutation on the horizon. The lifted flow again has time-P map Fl_P^T by the same transport. Thus Z=(T−K)/Ω with Ω=2π/P generates an effective local circle action. To get invariant sections average the original time t by this circle action. The average has both T- and K-derivatives one, and its regular levels on the horizon have the given quotient sphere metric. Choosing the invariant section on the horizon does not require the averaged time to be temporal off it.

In Gaussian null coordinates adapted to K and such a section, write λ>0 on the exterior and g_{vλ}=1. The GNC construction is invariant by the section rotations. A negative κ would give g^{λλ}=2κλ+O(λ²)<0 in a whole exterior collar, with grad λ future timelike by its limit K. No future causal path could emerge from this collar to the AF end. Hence κ>0 in this case. The same sign argument applies when T itself generates the horizon.

## 2. Periods and masses

Normalize the positive total mass to one. Orient all component sections toward the end, and define m_i by the vacuum Komar integrals with ∑ m_i=1. Put b_i equal to the average of the two values of the normalized twist ψ at the fixed poles of the component rotation, or to the constant value of ψ on a nonrotating component. With F=dT♭/2,

    ∫_{S_i} Θ₀ = 4 b_i ∫_{S_i} *F,              ∑ b_i m_i = 0.       (A)

Indeed on a rotating component the contractions on the section are Ω i_Z Θ₀=dD₀ and 2Ω i_Z *F=dψ. In meridian and azimuth coordinates the integrals are −2π ΔD₀/Ω and −π Δψ/Ω in the same orientation. The common sign is immaterial. At the poles f=0, so ΔD₀=2 b_i Δψ. This identity also covers zero differences. On a nonrotating component the pullback of T♭, hence of F, is zero and ψ is constant. The relation at infinity follows by Stokes. In particular m_i=0 implies zero period, and a configuration with only one nonzero mass has all periods zero.

Assume now all periods zero. Use the family in [the main note](README.md) with the separate component normalizations there. For 0<q≤1 it has a Cauchy time equal to the respective native times far down the inner ends. The Maxwell field has component electric flux ±4π √(1−q²) m_i and zero magnetic flux by (6) there, without choosing signs of m_i. Write A_i(q) for the area of a regular section in that metric. It has a strictly positive limit at zero by the formula A_i(q)=d_{i,q} A_i(1)/4.

## 3. A componentwise lower bound, including positive surface gravity

Fix 0<q<1 and a component, with all quantities in g_q. In Gaussian null coordinates use K_q=∂_v,

    g_q=2dv dλ+(−2κ_q λ+O(λ²))dv²+2λ h_A dv dx^A+γ_{AB} dx^A dx^B,

with v-independent coefficients. In this section e,b are the electric and magnetic flux densities on the section. With ω=h/2 as a one-form at λ=0, and D the connection of γ there, the half trace of the angular Ricci equations gives

    K_γ = e²+b² + |ω|² − div ω + (κ_q/2) tr_γ ∂_λ γ.            (B)

The additional term relative to LastLevel §1 comes from −g^{λλ} ∂_λγ_{AB}/2 in Γ^λ_{AB}, with ∂_λg^{λλ}=2κ_q at zero. No κ_q appears in the connection squares in these angular Ricci entries. Raychaudhuri and the Maxwell stress give the same angular contraction as in the degenerate case.

The outgoing null expansion of v=0, λ=εu(x) with positive u, for the normal with v-component one, equals εLu+O(ε²), where

    Lu=−Δu−div(uh)+(κ_q/2)(tr_γ ∂_λγ) u.

Indeed the angular component of that normal is −ε(grad u+u h♯)+O(ε²) and the transverse component κ_q εu+O(ε²). Differentiating the induced area along it gives the stated expression since its v-component is constant. Take a smooth positive principal eigenfunction u with Lu=μu, by the principal eigenfunction theorem for a uniformly elliptic operator on a compact connected surface. Equivalently invert a large positive shift of L, which has a compact strongly positive resolvent on continuous functions by elliptic estimates and the maximum principle. The positive eigenfunction of that resolvent is smooth by regularity.

We must have μ≥0. Otherwise one fixed small positive ε gives a compact strictly outer trapped section S in the open DOC. Timelike lifting gives future access to arbitrarily large AF coordinate cylinders. On each cylinder find a point of J⁺(S) of earliest Cauchy time. This time is bounded below by the minimum on S, and bounded time strips of that cylinder are compact since the time is stationary with unit T derivative. The minimum is achieved because the metric is globally hyperbolic and S compact. The minimizing point lies on ∂I⁺(S) and is reached by a future null normal geodesic with no earlier focal point. The ingoing direction −∂_λ cannot do this, since its geodesic ends at λ=0 without leaving the collar. With the stated outgoing normalization the negative expansion is bounded above by a fixed negative constant −c on S. Null convergence and the index theorem then bound the affine length by 2/c. On the other hand the conserved stationary energy of the ray is bounded above by a fixed constant from its initial normalization on S. On the far end the uniformly timelike stationary field bounds the absolute affine radial velocity by a constant times this energy, with constants allowed to depend on q. The final segment outside a fixed AF radius has arbitrarily large radial displacement. This contradicts the length bound.

Divide the eigenfunction equation by u, substitute (B) and integrate. The two divergence terms integrate to zero. Completing the square gives

    4π = μ A_i(q) + ∫(e²+b²+|ω+D log u|²).

Hence A_i(q)≥4π(1−q²) m_i² by Cauchy–Schwarz. The proof did not assume the existence of a bifurcation surface or of a globally minimizing horizon. When κ_q=0 one can instead integrate (B) directly.

## 4. One outer cut for all the ends

Apply LastLevel §§2–3 at one fixed outer radius, with one translated cut C_h and one common Cauchy time G. On the zero slice the angular projections in all deep inner regions have area Jacobian at most 1+o(1) to their respective limiting section measures. Here are the checks for the additional models.

* For the nondegenerate circular model the inverse meridional entries have m^{ss}>c>0 and m^{sA}=O(s), with angular block limiting to the inverse horizontal metric of the regular section away from the axis. The squared length of Z limits to its section value. Consequently the angular two-form has comass tending to one. The convergence is uniform at the poles using the smooth polar ratios in the circular computation. Equivalently remove the time and azimuthal cross terms in the meridional direction by a Schur complement in the ingoing form. The time-angular cross terms for the horizon generator are O(λ), so their squared contributions divided by the O(λ) norm tend to zero.
* In the nonrotating models the time slice has spatial metric ds²+γ_H+O(s) in the nondegenerate case and a positive multiple of (ds/s)² plus γ_H and O(s) in that coframe in the degenerate case. The divergent logarithmic rotation in the latter case acts by isometries of the leading sphere. These estimates in regular polar charts again give the comass result.

Use η small enough for all finitely many ends. Each closed admissible subset of directions hitting 0<s_i≤η on the past boundary covers its angular sphere by the separation argument. It uses |ds_i/dG|≤C_i s_i on nondegenerate ends and ≤C_i s_i² on degenerate ends, both sufficient for the infinite time cost. These compact subsets are pairwise disjoint because one past-inextendible ray has only one hit on the common Cauchy slice. Summing the Jacobian estimates before removing the cutoff yields

    ∑ A_i(q) ≤ |C_q|.

Let q↓0. Since |C₀|≤4π and every A_i(0)>0, we have

    ∑ m_i² ≤ ∑ A_i(0)/(4π) ≤ 1,

strictly in the first inequality if any mass vanishes. If only one mass is nonzero it equals one by Stokes, giving a contradiction whenever there is at least one other component. This proves the proposed claim. In particular a nonrotating degenerate component has m_i=0 by the horizon Komar formula or by the vanishing normal component of F. No claim that all nonzero masses have the same sign is needed.

This argument alone does not rule out splitting into two nonzero positive masses. The separate charge-defect argument addresses splitting when the periods vanish. Equation (A) alone does not prove that each b_i m_i is zero.
