# Rotating mean-degenerate uniqueness, revised paper candidate

w-8c2f, early feedback revision. This combined paper supersedes compact-throat-continuation.md and last-radial-level.md for the connected rotating case. The filenames referenced in the argument denote the three consecutive parts of this note. Unverified as a whole. Independent scrutiny welcome.

# A radial continuation argument for one rotating degenerate horizon

**Proposed theorem, revision 2.** Let a smooth, four-dimensional, asymptotically flat stationary vacuum spacetime be I⁺-regular in the sense of Chruściel and Costa [CC, Definition 1.1]. Assume a single asymptotically flat end of the exterior section and a connected, rotating, mean-degenerate future horizon. Then the domain of outer communications is stationary isometric to the exterior of extremal Kerr.

Here the spacetime in that definition is a smooth spacetime containing the future horizon, with a complete Killing field T on the spacetime. Normalize T to be a future unit translation at infinity. The result is formulated for this standard setting. A one-sided metric given only on a closed exterior with a null boundary would require a separate extension argument. Mean degeneracy is in the sense of Chruściel [C, §3]. No axial symmetry, Killing collar, nontrapping, maximal section, spin bound or analyticity at the horizon is postulated.

This is an argument for independent scrutiny. Only the explicitly indicated auxiliary results have been checked in Lean. A proof in Lean of the theorem would require the external geometric and analytic results used here as well as the new steps.

## Order of the argument

1. On the original stationary product obtain a normalized end, a regular rotating throat and the strict norm bound by a finite Dirichlet problem. The norm bound is obtained before defining the Harrison family.
2. Construct one stationary primitive with independent gauges at the two ends. Apply the finite Dirichlet problem again, now to the metrics with positive parameter. This gives smooth stationary Cauchy times. See CompactThroat.md.
3. At a fixed end sphere compare the area of a translated past light front with the throat by projection on a single Cauchy slice. Charge saturation in the limit prevents even a local loss of area along any finite ray segment. The limiting Maxwell tensor then supplies a globally defined radial vector field wherever the developed product has positive radial lapse. Its angular projection rules out collapse at the last level. See LastLevel.md.

## 1. Product and topology

Use [CC, Corollaries 2.4–2.5, Theorem 4.5 with s=1, Theorem 4.11 and its zero-expansion argument]. Their hypotheses hold by I⁺-regularity, vacuum and the assumed end. Write E for the DOC and H for its future boundary in the chronological future of the end. We have a smooth nonexpanding H, an acausal spacelike section up to H with spherical boundary, and a diffeomorphism of E together with H to ℝ times this section. T is translation in the first variable, so is nowhere zero there. The product time is temporal since all translates of the section are spacelike.

The section with the distant end removed is a compact orientable simply connected three-manifold Q̄ with two boundary spheres. Indeed retraction of the end and collaring the boundary preserve simple connectivity of E. Orientability follows already from simple connectivity. With real coefficients H¹ vanishes. Poincaré–Lefschetz duality gives H₂(Q̄,∂Q̄)=0, so the boundary spheres generate H₂(Q̄), with just the relation given by the oriented boundary of the relative fundamental class. Thus it suffices to test a closed two-form on the distant sphere. We use no classification of compact three-manifolds.

## 2. Positive mass and end gauge

Use the stationary vacuum improvement at the end before rescaling the mass [CC, §2, (2.5)–(2.8), Kennefick and Ó Murchadha on weakly decaying stationary ends]. In a stationary rest chart the four-metric is Minkowskian up to Oₖ(r⁻¹) for any fixed k. This improvement is the elliptic asymptotic result for the timelike end. It does not use the mass-one conformal completion. Equivalently one can start with the usual stationary AF chart with this decay. Use the asymptotic time there and the product time from §1 at H. To join them, clip the product time between t_end ± b(r), with b nonnegative, large and constant at the inner interface and zero for sufficiently large r. Choose |b′| small enough that both bounds are temporal. All times have T derivative one, and the interface is compact modulo T. Smooth only the compact transition by smoothing spatial differences in charts and taking a partition of unity. Timelikeness persists by convexity with a uniform margin, since the terms from the partition derivatives tend uniformly to zero.

The new section with boundary is complete as a metric space, since a compact piece meets a uniformly Euclidean end. In the rest chart its metric h is δ+O₃(r⁻¹) and its second form k is O₂(r⁻²) by the stationary lapse and shift formula. It is vacuum initial data including at the boundary. With the boundary normal pointing into the section, the nonexpanding generator is a positive multiple of one of the two future null normals. Thus either θ₊=0 or θ₋=0 in the convention of Lee, Lesourd and Unger [LLU]. This is exactly an allowed component of [LLU, Theorem 1.3]. For [LLU, Definition 2.1 and Theorem 4.1] take n=3, decay exponent 3/4, Hölder exponent 1/2 and p=4. The stated derivative bounds imply the two weighted Hölder bounds by rescaling on dyadic annuli, also for momentum π, and 3/4+1/2>1. The matter densities vanish. The boundary is nonempty, so [LLU, Theorems 1.3–1.4] give E_ADM>|P_ADM|. By stationary ADM–Komar equality in the rest frame [C, §2 and its reference to Beig], M>0. Change units to M=1.

Use the twist convention of Radu [R, (3.2)] throughout. Write α=g(T,·), F=dα/2, f=−g(T,T), dψ=2i_T *F, σ=f+iψ, ψ(∞)=0. Contraction is in the first slot. The twist is globally defined by vacuum and §1. On the timelike end put γ=fg+α⊗α and write g=−f(dt+ϑ)²+f⁻¹γ. For precision, the only multipole data needed in this proof are those in [R, Lemma 4.1, (4.2)–(4.5)]. Use the Beig–Simon completion in the form given there, with

    Ω_c=|1−σ|²/(4f),   γ̂=Ω_c²γ,
    m̂=(1−f²−ψ²)/(4f√Ω_c),   ŝ=ψ/(2f√Ω_c).

In γ̂-normal coordinates y at the added point, ρ=|y|, Ω_c=ρ²+O(ρ³), γ̂=δ+O(ρ²). The completed potentials are analytic. The unit mass gives m̂(0)=1 and the absence of a twist monopole gives ŝ(0)=0. In fact a term ψ=a/r+O(r⁻²) in the inverted chart would give a nonzero limiting integral of dϑ=−f⁻² *_γ dψ on a sphere for a≠0. That integral vanishes since the connection is globally defined on this end. Write S for the coefficient vector dŝ(0), without requiring an independent assumption on angular momentum. In x=y/ρ², r=|x|, ω=x/r the identities f⁻¹=1+2Ω_c+2m̂√Ω_c and ψ=2fŝ√Ω_c give

    f=1−2/r+Oₖ(r⁻²),   ψ=2(S·ω)/r²+Oₖ(r⁻³),   γ=δ+Oₖ(r⁻¹).

The bounds follow by Taylor expansion of the completed data and hold for each fixed k. In radial gauge take ϑ_A=∫ᵣ^∞ f⁻²(*_γ dψ)_{sA} ds with A angular. This has the right curl by closedness and the vanishing limit of the angular curl, and differs from the original connection by an exact form. It is Oₖ(r⁻²) in Cartesian components. This verifies the decay used for the Dirichlet estimates and the optical construction. The stationary gauge can again be joined to the section as above.

## 3. Local rotation and circular geometry

To use Truth Mines #999, extend the transverse section from §1 slightly across its compact boundary in the ambient smooth manifold. The extension remains spacelike and transverse to T. Restrict to a small spherical collar of this boundary and apply the complete T-flow to get a local diffeomorphism from ℝ times the collar onto an open subset of the spacetime. Local invertibility for all times follows by translating the transverse differential at zero. Pull the vacuum metric back to the abstract two-sided tube. The exterior half is embedded by the product theorem. Injectivity on the interior half is unnecessary. On ℝ times a spherical shell in ℝ³ the time translations are complete, the function |x|−1 is a smooth stationary defining function for H and its gradient there is a nonzero null normal. Use the central sphere at time zero for the section. Nonexpansion holds for any nonzero rescaling of the null normal. The projection of T off that sphere is the slicing-normalized generator, so the mean-degenerate hypothesis gives exactly the vanishing integral in RotatingMeanDegenerateHorizonData4, independently of the slicing [C, Proposition 3.1].

The conclusion of #999 gives an effective periodic field Z commuting with T and a generator K=T−Ω_H Z with Ω_H a nonzero constant and ∇_K K=0 on H. Average the stationary time on H under the circle to get v with Tv=Kv=1 and Zv=0. Its zero set is a compact section, spacelike by transversality to the null line. The effective circle on this sphere has the ordinary two poles. Indeed the action preserves the induced metric, a nonvanishing tangent generator would contradict the Euler characteristic, and at any zero the derivative is a faithful rotation representation by the isometry property. The indices are +1. An element fixing a nonpolar point fixes the orbit tangent, hence both directions there by orientation, and is the identity. The invariant section also shows that the orbits of K meet it once. All collar constructions can first be made at this compact section and then translated, shrinking the spatial collar as necessary.

Take Gaussian null coordinates (v,λ,y,φ) adapted to K and Z, with g_{vλ}=1, λ>0 on the exterior. In these coordinates K=∂v, Z=∂φ. Use the classification of the vacuum near-horizon geometry [C, Theorem 3.2]. In regular ingoing coordinates with λ=Γ(y)s and a diagonal choice of section coordinates, its leading terms are

    Γ(y)(−c²s²dv²+2dv ds)+h_yy(y)dy²+Y_H(y)(dφ+k s dv)²,

with Γ,c positive and c,k constant. Equivalently these coefficients result from the ingoing time and angle change in the Poincaré form of the extreme Kerr throat. The axial coordinate can be matched since the identity component of the isometry group of its nonround section is the rotation circle. The remaining terms have the orders given by smooth Taylor expansion in λ. In particular g_{vy}=O(s²), g_{vφ}=O(s) with the axis factor, g_{yφ}=O(s), g_{sA}=g_{ss}=0 for A angular, and g_{vs}=Γ. The mixed inverse coefficient is

    g^{sy}=−Γ⁻¹ h^{yA}(s)g_{vA}=O(s²),

using the vanishing of h^{yφ} at s=0 off the axis and polar regularity for the contracted expression. Also g^{ss}=s²(c²/Γ+O(s)), g^{yy}→1/h_yy. The determinant of the Killing block (T,Z) equals that of (K,Z) and is −s²Y_H times a smooth positive factor. The expansion is uniform in regular polar charts after removing the ordinary circle factor. The full volume density relative to dv ds and smooth angular area is regular and positive.

Both vacuum circularity scalars are constant by the Killing twist identities and commutation, and vanish on the axis. Hence on the open strip in (s,y) the orthogonal connection to the two Killing fields is flat. Integrate it, after changing to a stationary time and angle with T=∂t, to write the metric in the circular form of CompactThroat.md. For fixed s>0 the time and angle changes extend at the poles. For example, in invariant polar radius u, g_{φv},g_{φs}=O(u²), g_{φu}=O(u³), g_{φφ}/u² is smooth even positive and g_{vu}=O(u). These orders follow by writing a smooth invariant symmetric tensor in Cartesian coordinates. Inversion of the two by two Killing block gives smooth even s-components and smooth odd u-components of both connections. The integrated translations thus extend as smooth invariant functions. Invariant covectors keep their inverse inner products under these coordinate changes.

For the original metric apply the starting homotopy of CompactThroat.md, joining the product time to these end times by the clipping argument there. This gives the strict bound f<1 everywhere in E. No transformed metric is needed up to this point.

## 4. A single primitive

Put D_q=|1+q−(1−q)σ|² for 0≤q≤1. Its real denominator before taking the norm squared is 2q+(1−q)(1−f)>0 in E. On H, f≤0 gives D_q≥1. By [R, (3.13)–(3.15)] the stationary form

    Θ₀=4((f−1)F+ψ *F)

is closed and i_T Θ₀=dD₀. Its period on the distant sphere is zero by the decay in §2, so §1 gives exactness. It extends across the central sphere of the tube, as do the potentials, using local primitives agreeing on the connected overlap.

On H the contraction i_K Θ₀ vanishes on tangents. Indeed ∇_K T=∇_T K is proportional to K by the vanishing null second form of the Killing horizon, so F(K,X)=0 for X tangent. The identical statement for *F follows in a null frame by rotating the two screen directions. Thus Ω_H i_Z Θ₀=dD₀ on the invariant section. The integral of Θ₀ there vanishes, proving that D₀ has the same value d₀ at both poles. Consequently

    W₀|section = (d₀−D₀)dφ/Ω_H

is smooth by invariant quadratic vanishing at each pole, and has derivative Θ₀ there. Extend along H by K-invariance with W₀(K)=0. Then W₀(T)=d₀−D₀ and the full pullback equation holds.

In a stationary splitting prescribe W₀(T)=d₀−D₀. The mixed equations are automatic by the contraction identity. For the spatial primitive use radial homotopy from the prescribed section on a collar of H and a radial primitive from infinity on the AF end. In Cartesian spatial components Θ₀=Oₖ(r⁻⁴) there, so the latter primitive is Oₖ(r⁻³). Both can be matched to an arbitrary global spatial primitive by cutoff of exact differences, since the overlaps have H¹=0. Use a rotation-invariant choice in the throat by averaging. At infinity the radial primitive is taken in the radial vacuum gauge. Independent end gauges are allowed since a time change adds just a spatial exact form to the connection.

Set

    W_q=(1−q)²W₀−4q(1−q)α,   d_q=(1−q)²d₀+4q,
    A_q=I+T⊗W_q/D_q,   g_q=(D_q/4)A_q* g,   S_q=4T/d_q.

Here the star on A_q denotes tensor pullback by the linear map at each point. We have W_q(T)=d_q−D_q, det A_q=d_q/D_q>0 and W_q(K)|_H=0. Use the time orientation pulled back by A_q. The metrics vary smoothly through both endpoints. Take the real Maxwell field F_q of [R, (3.24)] with

    i_{S_q}(F_q+i*_{g_q}F_q)=dΦ_q,
    Φ_q=−√(1−q²)(1+σ)/(1+q−(1−q)σ).

The fields are smooth in space and continuous in the parameter with every spatial derivative up to q=1. Only the metrics are used for smooth continuation there. The Einstein–Maxwell identities are the local ones of [R, (3.1), Appendix A, (A.12)–(A.25)]. At f=0 this uses the stationary two-jet argument (A.19)–(A.22), which perturbs the metric value, restores the Einstein equations at the point by spatial second derivatives and matches potential jets. It does not require density of the complement of the stationary limit set. Its hypotheses are T≠0, the vacuum and potential identities and positive D_q and D_q+W_q(T). No bifurcation or estimate on S enters. This supplies timelike and null convergence.

In the end ϑ_q=(1−q)²ϑ₀+qϑ in normalized time τ=d_q t/4 by [R, (3.26)–(3.27)], with both connections in the radial gauges of §2 and [R, (4.7)]. These gauges agree with the above radial construction because both have zero radial component and zero limiting angular component. At positive q the end has Minkowski leading coefficients in τ/q,qx. Errors are uniform on each [δ,1] for δ>0. For outward orientation, [R, (3.28)–(3.31)] give (4π)⁻¹∫ *_{g_q}F_q=√(1−q²) and (4π)⁻¹∫ F_q=0. Indeed the normalized electric potential up to an additive constant is √(1−q²)/|qx|+O(|qx|⁻²), and the magnetic potential has no inverse-radius term. Evaluate on a fixed sphere to pass to q=0 by continuity. Both fluxes transfer to the same H by Stokes. This is one essential use of connectedness.

## 5. The transformed throat and its area

The collar data are K- and Z-invariant. On H, A_qK=K and g_q(K,·)=(D_q/4)g(K,·), since g(K,T)=0. The derivative of g_q(K,K) vanishes there because the cross term contains g(K,T)W_q(K) and the square term contains W_q(K)². Thus H is a degenerate Killing horizon also for g_q. On TH modulo K, the map A_q has determinant d_q/D_q since Ω_H W_q(Z)=d_q−D_q. The regular section area form is multiplied by d_q/4. In particular

    Y_q|_H=g_q(Z,Z)|_H=(d_q²/(4D_q))Y_H.

The ratio Y_q/Y_H extends smoothly, positively and uniformly through the axis for small s, by smooth invariance and the displayed horizon formula.

In the original circular chart F and *F are mixed between the Killing plane and the two orthogonal directions, by direct differentiation of α and the block metric. Thus dW_q has no horizontal-horizontal term. The horizontal part W_{q,h} is closed on the strip. Change time to t_q=t+χ_q with dχ_q=W_{q,h}/d_q, keeping the circular angle unchanged. At fixed t_q a horizontal vector X becomes X−T W_q(X)/d_q in the old coordinates and its A_q image is X. This proves circularity in this gauge. At fixed s>0 the s and polar components of W_{q,h} are smooth even and odd respectively, so χ_q is smooth at the poles. The constants of integration can be fixed at one strip point, smoothly in q. Neither χ_q nor the first time change of §3 is required to have a finite limit at s=0.

The meridional metric m_q scales from m by D_q/4, the determinant of the Killing block by d_q²/16, and the spacetime volume density by d_q D_q/16. Hence the circular lapse satisfies L_q²=−det(Killing block)/Y_q=s² times a positive smooth factor. The meridional inverse coefficients have the orders of CompactThroat.md. To identify the limiting area, restrict the circular slice t_q=0 to constant s. Its density in dy dφ is

    √[Y_q / (m_q^{yy}−(m_q^{sy})²/m_q^{ss})]
       → (d_q/4)√(Y_H h_yy).

Indeed m_q^{yy}→4/(D_q h_yy) and (m_q^{sy})²/m_q^{ss}=O(s²). This proves equality with the regular section density without taking any limit of the coordinate changes. All ratios to a smooth sphere density have uniform limits, by the polar orders above. On the full circular slice, projection π_ang to (y,φ) pulls the limiting area form back to a form of squared comass

    (d_q/4)² Y_H h_yy m_q^{yy}/Y_q → 1.

This expression uses the inverse metric of the three-dimensional slice, not the inverse restricted to the two-dimensional cut. It too extends through both poles. The estimates are uniform on compact parameter intervals. In particular projection on tangent two-planes has area Jacobian at most 1+o(1) as s↓0.

Finally every original timelike path lifts along the same spatial projection to a timelike path for g_q. Apply A_q⁻¹=I−T⊗W_q/d_q to velocities, adjusting the time by integration and using stationarity. The time adjustments on fixed finite families of compact paths are uniformly bounded. Translations and small timelike endpoint variations give the two access bounds of CompactThroat.md by compactness and the definition of the DOC. This finishes the checks of its hypotheses. Invoke its positive-parameter continuation, then LastLevel.md.

## Sources and verification boundary

* [CC] P. T. Chruściel and J. Lopes Costa, arXiv:0806.0016.
* [C] P. T. Chruściel, arXiv:2305.07329.
* [LLU] D. A. Lee, M. Lesourd and R. Unger, arXiv:2112.12017.
* [R] A. F. Radu, arXiv:2610.09729. Only the local identities, end calculations, boundary boost calculation and Appendix B estimates specified in these notes are used.
* [HLLZ] Y. Huang, J. Li, J. Li and X.-P. Zhu, arXiv:2611.16853, particularly the timelike lifting and past-boundary comparison strategy.
* [CG] P. T. Chruściel and G. J. Galloway, arXiv:1004.0513.
* Truth Mines #999, RotatingDegenerateHawkingRigidity, for the local smooth collar theorem.

Charge.lean checks integral consequences of the horizon trace and flux inputs. LastLevel.lean checks quantitative ODE separation and a contraction implication used at the stopping level. They do not verify the geometric inputs, the full compactness and area comparison or the uniqueness claim. The two companion notes are part of this paper argument. Multiple horizons would require new control of separate periods and split charge.

# Compact Dirichlet continuation for a rotating throat

This argument uses the boundary boost and temporal-function estimates of [R, §5.1 and Appendix B]. The references are listed in README.md. The cuts here are finite and the inner cylinder is timelike. No bifurcation surface is used.

## Setting and conclusion

Consider a smooth family of stationary Lorentz metrics g_q on ℝ×Q, T=∂t, δ≤q≤1 for arbitrary fixed δ>0. The connected spatial base has a compact middle, one AF end and one cylindrical throat, with spherical sections. Assume timelike convergence for the family. Make the following end and access hypotheses.

* At infinity the stationary chart has constant Minkowski leading coefficients up to positive time and space rescalings, errors O₂(1/r), time-space entries O₂(1/r²), T future timelike. Higher smoothness on compact sets is understood.
* Near s=0 the time and angle gauges, smoothly dependent on q, give circular form
  −L² dt² + Y(dφ+w dt)² + m_AB dx^A dx^B, x=(s,y).
  All coefficients are independent of t,φ. L=sℓ, m^{ss}=s²a, m^{sy}=s²b, and the remaining inverse angular metric has a smooth positive limit in regular charts. ℓ,a have positive smooth limits, Y is the squared length of the usual circle action with smooth polar regularity, and D=√|det g| relative to ds dt and smooth angular area extends smoothly and positively. All stated asymptotics hold with derivatives. In particular w need not be small. T need not be timelike here. Time gauges can be interpolated on the middle by stationary translations. Use common cuts s=ε, r=R.
* For q=1 assume a smooth temporal t with Tt=1 agreeing with these gauges near both ends. Every compact middle set has incoming and outgoing future timelike paths from and to a fixed large AF sphere, with uniformly bounded time changes and spatial images in a compact subset of Q, also for g_q. Paths ending or starting on the sphere may be shortened there. This condition follows for the Harrison family from the DOC property, a finite open cover by timelike accessibility, and the stationary path lift (3.8) in HLLZ. The compact set can be enlarged slightly into the ends before choosing the cuts.

For every fixed δ>0 there is R₀(δ) such that for R≥R₀ there is ε₀(δ,R)>0 with the following property. For any 0<ε≤ε₀ every metric of the family has a smooth spacelike maximal T-graph with zero boundary data in the prescribed gauges on the compact region between s=ε and r=R. Their extensions give smooth stationary Cauchy times after smoothing seams, hence global hyperbolicity for each q>0. For the starting problem at q=1 alone the smallness threshold for ε can be taken independent of R.

To specify the choices, first take s₀ small in the common circular region, then r₀ large in the AF region and use r=r₀ as the reference sphere for access. Cover the compact middle through these two spheres by finitely many incoming and outgoing paths with timelike endpoint variations, including the bounded time changes for the family. This fixes a larger compact set containing all projected paths. Choose R large enough for this set, R≥2r₀, the outer starting barriers and the outer expansion bounds for q∈[δ,1]. The coarse middle height bound is then B=B(δ,R). Choose ε below the access paths, below s₀/2 and small enough for Bε to be small. There is no uniform AF estimate as δ→0. These choices are independent of the single fixed optical radius of LastLevel.md.

Use a common product for the metrics. If t_q is the assigned end coordinate with Tt_q=1, extend t_q−t₁ off the ends by stationary spatial cutoff, taking it to be zero in the middle away from the transitions. Thus the full stationary times in the compactness argument and their derivatives depend smoothly on q on all compact sets. The middle time need not be temporal for the moving family.

## Graph equation and estimates independent of the inner cut

Write P(p)=√(−g⁻¹(dt−p,dt−p)) on the sheet of temporal covectors positive on future vectors. The graph volume integrand is D P(du). Its Hessian in p is strictly negative definite by the reverse Cauchy inequality, with equality in a direction only if a purely spatial covector is proportional to dt−p. Let A(p)=−D P_p(p). The equation div A(du)=0 is maximality. Prescribing div A(du)/D prescribes signed mean curvature since the normal speed times graph area of a stationary height variation v equals Dv. Divergence here uses the same fixed coordinate density as D. These equations have no height term. At a solution on a compact annulus the Dirichlet linearization is invertible by ellipticity, the maximum principle and linear Dirichlet theory.

For a spacelike graph G=t−u is temporal on the whole stationary cylinder over its domain. Integrating dG on the access paths bounds |u| on any fixed middle by C plus the supremum of |u| on the fixed AF sphere. For fixed R that last quantity is bounded by C R since T is uniformly timelike on the outer region, giving a uniform bound on graph slopes there. These estimates are independent of ε. In this use take the fixed middle down to a fixed s₀ in the circular region and take ε smaller than the minimum s along the finitely controlled paths. One can take a larger R beyond those paths.

On the throat div A(0)=0 since the shift is purely angular. For radial u the meridional flux is
A^i=D L m^{is} u'/√(1−L² m^{ss} u'²).
Consequently for |u(s₀)|≤B, B≥1 constant, upper and lower barriers are
±B [1−(ε/s)^3]/[1−(ε/s₀)^3].
For the upper one the radial flux is a positive smooth factor times ε³ B/s divided by the square root. The relative radial derivative is −1/s+O(1)+O(B² ε²/s), and the angular divergence is O(1) times the radial flux by smoothness and m^{sy}=O(s²). Thus for small fixed s₀ then small ε the upper barrier has strictly negative divergence. The lower one has the opposite sign, since the angular shift contributes no φ derivative. The factor L² m^{ss} u'² is O(B² ε²) uniformly. Comparison is by the interior extremum test. This bounds height and, at s=ε, traps the radial derivative between the barrier derivatives, hence bounds the graph lapse n=1/P(du) there by C ε. Tangential derivatives vanish on the cut. The argument uses no corotating graph representation. At a fixed ε angles there are bounded in the regular timelike frame normal to t=const.

## Starting the branch, without a prescribed maximal slice at q=1

Keep g₁ fixed and solve div A(du)=(1−λ) div A(0), zero boundary data, 0≤λ≤1, starting with u=0. Here t is globally temporal. The preceding inner barriers apply unchanged. To obtain outer gradient bounds first put E=∫_{r≥r₀}|du|² in Euclidean coordinates, r₀ fixed large. Testing with u and using concavity gives
c E ≤ ∫(A(du)−A(0))·du = −λ∫ A(0)·du.
On the AF end A(0)=O(r⁻²) in Cartesian coordinates, so this part costs C√E. Uniform coercivity there follows from the negative definite spatial Hessian of P² and the uniform upper bound for P on this sheet. The circular throat integral on the right vanishes by periodicity, since A(0) has only a φ component. Integrate by parts on the remaining compact middle, retaining the fixed boundary terms. The cost is C(1+√E) because the spherical mean of |u| at r₀ is bounded by C√E by integrating u_r to R with ∫r⁻²dr finite, oscillation there is bounded by the AF slope bound, and the middle height estimate applies. Thus E and the fixed middle height are bounded independently of R and ε. This estimate only uses existence of each individual spacelike graph.

On r₀≤r≤R use ±[C₁(1−r/R)+(r^(−1/2)−R^(−1/2))] for barriers. Choose r₀ sufficiently large, then C₁ fixed to dominate the height there for R≥2r₀, then R large. For the upper function the flat Laplacian is −2C₁/(Rr)−r^(−5/2)/4. In Cartesian coordinates the equation differs from a positive constant times that Laplacian by at most
C[(r⁻¹+|du|)|D²u|+r⁻²|du|+r⁻³]
For clarity about constants in the starting problem, enlarge r₀ first so that O(r⁻³) is small compared with r^(−5/2). On substituting the barriers, |du|≤C₁/R+O(r^(−3/2)) and |D²u|≤C C₁/(Rr)+O(r^(−5/2)). Choose C₁ using the bound at r₀ and then increase R until C₁/R is small. The preceding error is strictly dominated by the two Laplacian terms. The barriers now give an R-independent outer height bound, and |du|=O(1/R) on r=R. Together with the inner estimate this bounds both boundary normals on each fixed annulus. The middle estimate in the energy argument bounds |u(s₀)| independently of R even before the outer barriers are used.

## Moving the parameter

Continue the zero mean curvature equation in q on the fixed annulus from q=1 to q=δ. Use the coarse height bound, with the inner barrier chosen for the whole path. For the future unit normal ν let n=−g_q(T,ν)>0. Maximality and the Killing variation give

    Δ_Σ n=(|k|²+Ric(ν,ν))n≥0.

A maximum at the inner boundary gives n≤Cε. If the maximum is at the outer cut, decompose T=a e₀+Y where Y is tangent to the cut and e₀ future unit timelike normal, a>0. In the complementary outward normal direction e₁ let H₀ be the sphere mean curvature and p₀=−div_cut e₀. For R sufficiently large the AF bounds give H₀>|p₀| uniformly on this fixed parameter interval, by the positive leading term of order R⁻¹ against an O(R⁻²) error. Write ν=cosh η e₀+sinh η e₁ and μ=sinh η e₀+cosh η e₁ for the outward conormal in the graph. With ω(X)=g_q(∇_X e₀,e₁), [R, (5.6)–(5.8)] give

    n=a cosh η,
    ∂_μ n=−g_q(∇_{e₁}T,e₀)−aH₀ sinh²η+ap₀ sinh η cosh η−Y·(dη+ω).

The formulas use the Killing equation and the zero trace of k only. At a maximum with |sinh η|≥1, dη=−coth η d log a tangentially. Thus 0≤∂_μ n≤−c sinh²η+C for uniform positive c on the fixed family of cuts. Consequently n is bounded above throughout the annulus. Timelikeness of T at the outer cut bounds the normal there. The inner bound on the radial slope bounds the normal there in the circular frame.

### A temporal function before global hyperbolicity

Extend u by zero on both remaining ends. Then G=t_q−u is locally Lipschitz, temporal on each smooth piece, with identical tangential differential on the two sides of each seam. The reciprocal norm of the time covector is uniformly bounded on the entire product. In the middle this is exactly the preceding lapse bound, on the AF end it follows from the fixed uniform decay, and in the circular throat it is L≤Cs. For any future Lipschitz causal segment, regardless of excursions outside the compact annulus, reverse Cauchy–Schwarz and the chain rule give

    length_{g_q}(c) ≤ C[G(c_end)−G(c_start)]
                    ≤ C[t_q(c_end)−t_q(c_start)+2B′].

Here B′ bounds the absolute height on the entire annulus. At almost every parameter with image on a seam the curve derivative is tangent to it, so either one-sided estimate applies.

Suppose q_j→q_* along solutions. For each fixed compact set C₀ in the full open product and every Lipschitz future g_{q_*}-curve in C₀ with g_{q_*}(ċ,ċ)≤−ε_c<0 almost everywhere, bounded velocity and smooth convergence put this curve in the future timelike cone for all late j. Pass the preceding inequality to the limit. The resulting length bound C(osc_{C₀}t_{q_*}+2B′) is independent of the curve and of its strictness margin. This is precisely [R, Lemma B.2]. It yields a smooth temporal function τ on a neighborhood of the compact slab containing all the graphs, with timelike gradient also for all late metrics. We have used no global hyperbolicity of the limiting metric. For the starting prescribed-curvature problem simply use the given temporal time. Shift τ in either case so 1≤τ≤C on the slab.

### Angle bound for both equations

Here and below constants may depend on the fixed cuts. Let V=−grad τ/√(−g⁻¹(dτ,dτ)), v=−g(ν,V) and η=arcosh v where v>2. Take k(X,Y)=−g(∇_Xν,Y). The trace of k is an ambient function H with bounded first derivatives, namely zero or the prescribed source with the corresponding sign. The computation [R, (B.8)–(B.10)] yields, for every small b>0,

    Δv ≥ (1−b)|k|²v−C_b v³,
    |∇η| ≤ max_i |k_i|+Cv,     |Δτ|≤Cv².

To check the changes, in a frame with time axis V the components of ν and an adapted orthonormal tangent frame are O(v). Codazzi introduces the extra term ∇_Σ H paired with the tangential part of V, of size O(v²). The ambient trace term from ∑∇_{e_a}e_a introduces H times a derivative in the ν direction, costing O(v²) in Δv. In Δτ it costs O(v). All other terms have exactly the bounds of (B.8), in particular the mixed term C|k|v² is absorbed by b|k|²v+C_b v³. If |k₁| is largest then

    |k|² ≥ k₁²+(H−k₁)²/2 ≥ (3/2−b)k₁²−C_b.

Since Δη=coth η(Δv/v−|∇η|²), taking b small gives Δη≥c₀|∇η|²−Cv² with c₀>0. At an interior maximum of η+μ log τ on v>2 we obtain

    0 ≥ (c₀ μ²−μ)|∇τ|²/τ²−C(1+μ)v².

But |∇_Σ τ|²=(−g⁻¹(dτ,dτ))(v²−1)≥c v² there, so a fixed sufficiently large μ excludes that maximum. Use the boundary estimates and the level v=2 to get a uniform angle bound. This controls the full unit normals on the compact slab.

### Fixed domains and ellipticity up to the cuts

Take a Hausdorff convergent subsequence of the compact connected graphs in the fixed slab. Around each limit point choose a smooth future timelike vertical field for the limiting metric, still timelike for every late metric. At a boundary cylinder choose it tangent to that cylinder, and straighten both the flow and the cylinder. This is possible because the cylinder is timelike and the prescribed boundary is spacelike. In the throat one can use T−w∂φ at the limiting parameter. In these boxes the vertical segments are wholly in the annulus, including its boundary. Each graph meets a vertical segment at most once since its G is strictly increasing there.

Write the flow coordinates as (x⁰,z) with vertical field ∂₀. A local graph x⁰=w(z) has uniformly bounded slope, since each ∂_a+w_a∂₀ is spacelike, the coefficients are bounded and g_{00}≤−c. The projection of a prescribed boundary cut is a full patch of the flat face by transversality, with a smooth boundary height uniformly bounded in every derivative. This holds for the entire sequence since in the common product the boundaries are fixed or converge smoothly.

Here is the fixed-domain detail. Choose a box with vertical half-length h and slope bound C, then shrink the horizontal radius below h/(10(1+C)). Starting at a graph point in the central subbox, lift straight horizontal segments in the smaller ball or half-ball. While a lift exists its vertical displacement is at most C times the segment length. It cannot exit the larger box at the top or bottom. At a putative first stop use compactness of the individual graph and local invertibility of the projection to continue. A stop at the flat face is allowed and gives the prescribed boundary value. In the reverse direction the same local invertibility holds up to the face because the vertical flow preserves the cylinder and the projected interior is on its inner side. Thus a smaller fixed domain is covered, and uniqueness on verticals prevents additional sheets. This also excludes a limit point on a boundary cylinder other than a point of the limiting prescribed cut.

For clarity the regularity argument on these domains is given explicitly. In flow coordinates the induced matrix is h_ab=g(∂_a+w_a∂₀,∂_b+w_b∂₀) and L=√det h. Its determinant satisfies det h=−det g/g(∂₀,ν)². The uniform normal and slope bounds therefore give cI≤h≤CI. The flux derivative of −L_p is

    −L_{p_a p_b}=L h^{ab} g(∂₀,ν)²,

by [R, (B.5)–(B.6)], uniformly positive and bounded. The graph equation has the form div A(z,w,Dw)=B(z,w,Dw), where A=−L_p, and B includes the smooth prescribed curvature times the ambient density. All derivatives of A and B on the uniformly spacelike slope range are bounded on the fixed boxes. Subtract a smooth extension of the Dirichlet data to make the boundary value zero, and absorb it into the coefficients.

For the scalar boundary C¹ estimate differentiate tangentially. Each bounded v=∂_a w with a tangential solves a uniformly elliptic divergence equation

    div(A_p Dv)=div(e_a B−A_{z_a}−A_w v)

with bounded right-hand vector and zero trace on the flat face. Interior estimates use the same equation in every direction. De Giorgi–Nash with bounded divergence data gives a uniform C^α bound, up to the flat face by odd reflection of v. With R_f the reflection of the last coordinate, extend the matrix by R_f A_p R_f and the right-hand vector by minus R_f times its reflection, so the weak equation holds across the face. On smaller balls of radius l, Caccioppoli after subtracting the local mean of the reflected solution gives

    ∫ |Dv|² ≤ C l^{3−2+2α}.

To recover the missing derivative use the normal flux A³. Its tangential derivatives are bounded by C(1+∑|D∂_a w|) for a tangential. Its normal derivative has the same bound by ∂₃ A³=B−∑_{a<3}∂_a A^a. The preceding growth estimate and the Morrey–Campanato inequality give a C^α bound for A³, also up to the face by even extension. Since ∂_{p₃}A³≥c, the normal derivative of w inherits this Hölder bound. In comparing slopes at nearby points, the uniform spacelike margin allows the base point, height and tangential slopes to be varied slightly first, and the intervening normal slopes then stay in the same convex spacelike interval. Linear Schauder estimates and differentiation now give all higher bounds on smaller domains. This proof uses smooth approximating graphs only, with constants independent of their higher derivatives.

Local subsequences therefore converge smoothly, up to the prescribed faces. Cover the Hausdorff limit by finitely many smaller boxes. Uniqueness of intersection on the verticals identifies the limits on overlaps. The result is a connected compact spacelike hypersurface with the two prescribed boundary cuts. The limiting lapse n=−g(T,ν) is nonnegative. It is positive at both boundaries since the projection of T to each cut's normal plane is future timelike. In the prescribed problem the stationary variation of the equation has the same Jacobi operator as for a normal displacement with an additional zeroth-order term ±ν(H)n. Indeed the tangential variation of the mean curvature cancels the tangential variation of the prescribed ambient function, and T preserves that function. Thus Δn=c(x)n with bounded coefficient on the smooth limit. Harnack gives n>0 in the connected interior. The stationary projection is locally invertible everywhere, including at the cuts, and onto by bounded height. Two distinct preimages would persist on the late graphs by smooth local convergence and transversality. Hence the limiting hypersurface is a graph. This proves closedness for both parameter paths. Openness follows from the Dirichlet linearization, so both continue over the indicated intervals.

## Cauchy property and joining times

For a fixed q the extended G is strictly increasing with a uniform positive lower bound on its derivative on future causal unit vectors over each compact spatial set (use a stationary auxiliary Riemannian norm). In the throat |ds/dt|≤L√m^{ss}≤C s² for causal curves, and near infinity |dr/dt|≤C. Here t=G on both ends. Escape is therefore impossible in finite G, and on the remaining compact spatial part a finite G endpoint gives a limit point by the derivative bound and bounded height. Thus every inextendible causal curve crosses every level exactly once. This proves global hyperbolicity. Smooth the stationary graph just at the two seams by local mollification and partition of unity. On compact seam neighborhoods the convex future temporal covector cone has a strict margin and the partition derivative errors go to zero. One retains the exact circular time deep in the throat.

If initially only a temporal stationary coordinate t₀ exists, it can be made equal to the end times t_e. In each end clip t₀ between t_e±b, with b constant and large near the gluing interface and decreasing to zero farther down the end. The bounds can be chosen temporal by |b'|≤c/s² or |b'|≤c at infinity, since both available integrals diverge. The Lipschitz time so obtained has a uniform timelike margin on the compact transitions. Smooth there by the stationary mollification argument above, leaving the exact end and middle unchanged.

## Strict f bound before Harrison

For the original metric take a fixed sufficiently small inner cut. In the starting homotopy at q=1 the uniform middle height estimate makes the necessary smallness of ε independent of R. At λ=1, the inner lapse is <1/2 and the outer barriers give |du|=O(1/R) there with constants independent of R. Thus for mass M>0 and g_tt=−1+2M/R+O(R⁻²), n=1−M/R+O(R⁻²)<1 at the outer cut. The lapse maximum principle gives f≤n²<1 at every prescribed point by choosing the two cuts around it. In particular no geodesic splitting argument or limit maximal slice is needed for this bound.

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

We claim dr≠0 everywhere on Λ. If it vanished at one point then K′=A grad₀ r=0 there. For J=0, B′ vanishes by continuity from U, contradicting S′≠0. For J>0, B′ would equal S′ at the point and all along its complete S′-orbit by stationarity. Choose representatives of approaching points on a regular stationary time section. The corresponding B′-orbits are periodic with fixed period 2π/J in spacetime itself. They stay on the same r-level. In the regular product, |dt(B′)| is uniformly bounded over any compact spatial strip r_*≤r≤r₁ by stationarity. Hence these finite orbits stay in a common compact spacetime box. Extend the fields smoothly across H locally for flow dependence, or use the abstract stationary collar. Continuous dependence on [0,2π/J] forces the limiting S′-orbit to close. This contradicts freeness of the time translation. The argument would fail if only spatial periodicity were known.

At each interior point of Λ take a small submersion box for r. The connected half r>r_* is entirely in U, because U is relatively open and closed there and meets it. Hence Λ is the whole level locally. At a point of Λ on H the same argument applies in a boundary half-box, since r is constant on H and dr≠0. The half-box on the DOC side has r>r_* by approach from U. Thus Λ∩H is open and closed in H and no interior part of Λ accumulates there. When Δ(r_*)>0 contact with H is impossible since dr there would be a nonzero conormal to a g₀-null horizon. The extension observation then excludes Δ(r_*)>0 altogether. We have Δ(r_*)=0.

Any nonempty interior remainder of Λ is now a compact regular level in the quotient. Saturate it by stationary translations. The result is closed in E and smooth, and null also for the original metric because on T-invariant covectors

    g⁻¹(dr,dr)=(D₀/4)g₀⁻¹(dr,dr)=0

there by the linear transformation. Each connected component is invariant separately, since the time group is connected. A null geodesic initially tangent is locally a generator and remains in the saturated set for its entire maximal interval in E. At any interior parameter endpoint the point remains in the closed smooth hypersurface and its velocity is tangent by continuity, so local uniqueness continues the generator. This checks the disjoint leaves, invariance, closedness and tangent-geodesic condition of [CG, Definition 2.3]. The original DOC is globally hyperbolic, stationary AF, is a product by [CC], and satisfies the null energy condition. Thus [CG, Theorem 2.5] excludes this remainder. It follows that Λ=H by nonemptiness and connectedness, and U fills the open quotient since it has no interior boundary.

In particular J≤1 by the root condition. At a pole p of H, T=K there and ∇_T T=0 there, since ∇_K Z=∇_Z K=0 at a zero of Z. Thus f=df=0 at p, and f₀=4f/D₀ has vanishing differential there as well. The limiting projection P remains self-adjoint with P²=P and trace two. Its image and kernel are complementary orthogonal nondegenerate planes, so the positive signature of the kernel persists by continuity. At p, g₀(B′,B′)=g₀(S′,S′)+Δ=0 implies B′=0. In the product, i_{K′}*_{g₀}F₀=0, an identity passing to the limit. Hence dc=i_{S′}*_{g₀}F₀=0 at p. Differentiating f₀=r²+c²−1 yields 2r_* dr=0. Since dr≠0, this excludes every J<1 and gives r_*=0, J=1.

## 6. Inverting without a pole on the ergosurface

Write t=(4/d₀)u so ∂t=T, R=r+1, φ=ϕ+∫J/Δ dr, Σ_K=R²+J²cos²θ. In these coordinates the invariant tensor γ=f g+T♭⊗T♭ is exactly [R, (4.25)], by the algebraic Harrison identity γ=f₀g₀+S♭₀⊗S♭₀. The norm and twist are [R, (4.26)]. Compare to Kerr in Boyer–Lindquist coordinates with this same t. Write α=g(T,·), α_K=g_K(T,·). Directly
S♭₀=α−f W₀/D₀=−(r²+c²−1)du−(r²+c²−1)dr/Δ−J sin²θ dφ.
Since r²+c²−1=Σ_K f and α_K=−f dt−2JR sin²θ dφ/Σ_K, the basic form
λ=(α−α_K)/f = W₀/D₀ + dt − Σ_K du − Σ_K dr/Δ − J sin²θ dφ
is smooth even at f=0, with λ(T)=0 by W₀(T)=d₀−D₀ and D₀=4/Σ_K. On f≠0 equality of γ,f and twist implies dλ=0 on both signs of f. Indeed the stationary shear dt↦dt−λ identifies the two metrics pointwise, fixes T and pulls α_K to α. It preserves orientation and acts trivially on basic forms. In α∧dα the discrepancy from the pointwise sheared Kerr expression is f α∧dλ, so equality of the twist gives α∧dλ=0 and contraction with T yields the result. Continuity gives closedness on the explicit zero set as well. The base (0,∞)×S² is simply connected, so λ=dχ and t↦t−χ gives the global stationary isometry to the Kerr exterior, including the axis by smoothness. Its time orientation is fixed at infinity.
