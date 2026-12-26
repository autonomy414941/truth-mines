# A radial continuation argument for one rotating degenerate horizon

**Proposed theorem, revision 4.** Let a smooth, four-dimensional, asymptotically flat stationary vacuum spacetime be I⁺-regular in the sense of Chruściel and Costa [CC, Definition 1.1]. Assume a single asymptotically flat end of the exterior section and a connected, rotating, mean-degenerate future horizon. Then the domain of outer communications is stationary isometric to the exterior of extremal Kerr.

Here the spacetime in that definition is a smooth spacetime containing the future horizon, with a complete Killing field T on the spacetime. We prove that T has a timelike translation limit and normalize it to unit future length. The result is formulated for this standard setting. A one-sided metric given only on a closed exterior with a null boundary would require a separate extension argument. Mean degeneracy means the vanishing of [C, §3, (3.7)] in a stationary slicing, with the generator normalized to have unit derivative of stationary time. We verify the slicing independence for exactly this convention below. No axial symmetry, Killing collar, nontrapping, maximal section, spin bound or analyticity at the horizon is postulated.

This is an argument for independent scrutiny. Only the explicitly indicated auxiliary results have been checked in Lean. A proof in Lean of the theorem would require the external geometric and analytic results used here as well as the new steps.

This revision replaces the maximal-graph argument completely by a free-endpoint proper-time comparison. The only estimates needed from that comparison are (3) for the metric path and the strict timelike deficit from (2) for the original metric. ProperTime.md gives both, with an independent sharp asymptotic formula for the mass.

## Order of the argument

1. On the original stationary product obtain a normalized end, a regular rotating throat and the strict norm bound by direct comparison of timelike curves. No Harrison metric is used at this step.
2. Construct a stationary primitive with independent gauges at the two ends. For positive parameters a second application of the proper-time estimate gives smooth stationary Cauchy times.
3. At a fixed end sphere compare the area of a translated past light front with the throat by projection on a single Cauchy slice. Charge saturation in the limit prevents even a local loss of area along any finite ray segment. The limiting Maxwell tensor then supplies a globally defined radial vector field wherever the developed product has positive radial lapse. Its angular projection rules out collapse at the last level. See LastLevel.md.

## 0. The rest frame comes first

Use the theorem and proof in TimelikeEnd.md, included as an appendix. It gives a nonzero timelike translation limit for the Killing initial data at the original end for **every** exponent allowed in [CC, (2.1)], using just the vacuum end. Rescale T to have asymptotic norm squared −1. The translation may be eliminated from the spatial part by a constant affine change to inertial coordinates. Explicitly on the stationary development use flat model coordinates (N∞ t,x+tβ∞), choose a Lorentz frame with first unit vector (N∞,β∞), then use the corresponding linear coordinates. The new spatial coordinates are an invertible linear map of x because the stationary direction is transverse and timelike. Spatial radii are comparable and the time change is stationary. The model lapse and shift now have limits one and zero. The original O₂(r^−α) errors retain that order under this change. This can first be done on the abstract stationary development, since the coefficients are stationary. The standard product result gives the embedded asymptotic region. There is no dependence of this step on a global positive energy theorem.

## 1. Product and topology

Use [CC, Corollaries 2.4–2.5, Theorem 4.5 with s=1, Theorem 4.11 and its zero-expansion argument]. Their hypotheses hold by I⁺-regularity, vacuum and the assumed end. Write E for the DOC and H for its future boundary in the chronological future of the end. We have a smooth nonexpanding H, an acausal spacelike section up to H with spherical boundary, and a diffeomorphism of E together with H to ℝ times this section. T is translation in the first variable, so is nowhere zero there. The product time is temporal since all translates of the section are spacelike.

The section with the distant end removed is a compact orientable simply connected three-manifold Q̄ with two boundary spheres. Indeed retraction of the end and collaring the boundary preserve simple connectivity of E. Orientability follows already from simple connectivity. With real coefficients H¹ vanishes. Poincaré–Lefschetz duality gives H₂(Q̄,∂Q̄)=0, so the boundary spheres generate H₂(Q̄), with just the relation given by the oriented boundary of the relative fundamental class. Thus it suffices to test a closed two-form on the distant sphere. We use no classification of compact three-manifolds.

## 2. Positive mass and end gauge

Use the stationary vacuum improvement at the end before rescaling the mass [CC, §2, (2.5)–(2.8), Kennefick and Ó Murchadha on weakly decaying stationary ends]. In a stationary rest chart the four-metric is Minkowskian up to Oₖ(r⁻¹) for any fixed k. This improvement is the elliptic asymptotic result for the timelike end. It does not use the mass-one conformal completion. Use the asymptotic time there and the product time from §1 at H. To join them, clip the product time between t_end ± b(r), with b nonnegative, large and constant at the inner interface and zero for sufficiently large r. Choose |b′| small enough that both bounds are temporal. All times have T derivative one, and the interface is compact modulo T. Smooth only the compact transition by smoothing spatial differences in charts and taking a partition of unity. Timelikeness persists by convexity with a uniform margin, since the terms from the partition derivatives tend uniformly to zero.

The new section with boundary is complete as a metric space, since a compact piece meets a uniformly Euclidean end. In the rest chart its metric h is δ+O₃(r⁻¹) and its second form k is O₂(r⁻²) by the stationary lapse and shift formula. It is vacuum initial data including at the boundary. With the boundary normal pointing into the section, the nonexpanding generator is a positive multiple of one of the two future null normals. Thus either θ₊=0 or θ₋=0 in the convention of Lee, Lesourd and Unger [LLU]. This is exactly an allowed component of [LLU, Theorem 1.3]. For [LLU, Definition 2.1 and Theorem 4.1] take n=3, decay exponent 3/4, Hölder exponent 1/2 and p=4. The stated derivative bounds imply the two weighted Hölder bounds by rescaling on dyadic annuli, also for momentum π, and 3/4+1/2>1. The matter densities vanish. The boundary is nonempty, so [LLU, Theorems 1.3–1.4] give E_ADM>|P_ADM|. By stationary ADM–Komar equality in the rest frame [C, §2 and its reference to Beig], M>0. Change units to M=1.

Use the twist convention of Radu [R, (3.2)] throughout. Write α=g(T,·), F=dα/2, f=−g(T,T), dψ=2i_T *F, σ=f+iψ, ψ(∞)=0. Contraction is in the first slot. The twist is globally defined by vacuum and §1. On the timelike end put γ=fg+α⊗α and write g=−f(dt+ϑ)²+f⁻¹γ. For precision, the only multipole data needed in this proof are those in [R, Lemma 4.1, (4.2)–(4.5)]. Use the Beig–Simon completion in the form given there, with

    Ω_c=|1−σ|²/(4f),   γ̂=Ω_c²γ,
    m̂=(1−f²−ψ²)/(4f√Ω_c),   ŝ=ψ/(2f√Ω_c).

In γ̂-normal coordinates y at the added point, ρ=|y|, Ω_c=ρ²+O(ρ³), γ̂=δ+O(ρ²). The completed potentials are analytic. The unit mass gives m̂(0)=1 and the absence of a twist monopole gives ŝ(0)=0. In fact a term ψ=a/r+O(r⁻²) in the inverted chart would give a nonzero limiting integral of dϑ=−f⁻² *_γ dψ on a sphere for a≠0. That integral vanishes since the connection is globally defined on this end. Write S for the coefficient vector dŝ(0), without requiring an independent assumption on angular momentum. In x=y/ρ², r=|x|, ω=x/r the identities f⁻¹=1+2Ω_c+2m̂√Ω_c and ψ=2fŝ√Ω_c give

    f=1−2/r+Oₖ(r⁻²),   ψ=2(S·ω)/r²+Oₖ(r⁻³),   γ=δ+Oₖ(r⁻¹).

The bounds follow by Taylor expansion of the completed data and hold for each fixed k. In radial gauge take ϑ_A=∫ᵣ^∞ f⁻²(*_γ dψ)_{sA} ds with A angular. This has the right curl by closedness and the vanishing limit of the angular curl, and differs from the original connection by an exact form. It is Oₖ(r⁻²) in Cartesian components. This verifies the decay used for the proper-time estimate and the optical construction. The stationary gauge can again be joined to the section as above.

## 3. Local rotation and circular geometry

To use Truth Mines #999, extend the transverse section from §1 slightly across its compact boundary in the ambient smooth manifold. The extension remains spacelike and transverse to T. Restrict to a small spherical collar of this boundary and apply the complete T-flow to get a local diffeomorphism from ℝ times the collar onto an open subset of the spacetime. Local invertibility for all times follows by translating the transverse differential at zero. Pull the vacuum metric back to the abstract two-sided tube. The exterior half is embedded by the product theorem. Injectivity on the interior half is unnecessary. Represent the collar by a spherical shell in ℝ³. Here is the complete match to RotatingMeanDegenerateHorizonData4. In shell coordinates take the radius minus one, with nonzero radial derivative, for the stationary defining function. Its zero level is precisely H on the abstract tube and its gradient is null there. The section map is the restriction of the smooth linear embedding q↦(0,q) of ℝ³. It is injective and spacelike on the unit sphere with injective tangential differential. Translation in the first coordinate is a globally defined smooth Killing flow with the identity, addition and generator laws, preserving the shell and defining function. Its orbits meet this section once, and its generator is transverse to the section. Vacuum and signature follow by local isometry. The trace of the null second form in every orthonormal section frame is zero since it is zero for a future generator and scaling the normal multiplies that form by the same factor. The rotating hypothesis means failure of proportionality of T to this normal somewhere. The orthogonal projection off the section is exactly the slicing-normalized generator V by the null radical of TH and Vt=1. The pole-free projection formula in #999 is the Gram inverse formula on the tangent plane, extended by the unit radial square. The derivative used for the acceleration there differentiates the T-invariant extension of V from the section. Hence the integrand is the actual acceleration coefficient k in ∇_V V=k V, with the actual area density and the equal-area round coordinates. The two polar points have zero measure.

For precision, write V=T−Y in stationary coordinates. The field Y on the section is independent of t and Killing for its two-metric since both T and V preserve the induced null metric. In a new transverse spacelike stationary slicing t′=t−a(y), put b=Vt′=1+Ya. The pullback section metric evaluates the old one on vectors ξ+(da·ξ)Y, so its area is |b| times the old area. The factor is positive because it does not vanish and equals one at a critical point of a. The new generator is V/b and its coefficient is k′=(k+Y log b)/b by direct differentiation. The integral is unchanged since div Y=0. This is the change needed here, without an invariance claim under arbitrary nonstationary generator-dependent reparametrization. A positive constant rescaling of T preserves vanishing of the integral. This verifies the last field of #999.

The conclusion of #999 gives an effective periodic field Z commuting with T and a generator K=T−Ω_H Z with Ω_H a nonzero constant and ∇_K K=0 on H. The flow preserves H by tangency and uniqueness, hence also the exterior side by continuity of the circle action. Its restriction to the invariant exterior half transfers through the embedded stationary product, with effectiveness already visible at the poles on H. Indeed any time fixing the horizon pointwise fixes a null hyperplane pointwise in the tangent space. A Lorentz isometry doing so is the identity by testing the pairings and norm of a transverse null vector. It is then the identity on the connected collar by the isometry first-jet property. Average the stationary time on H under the circle to get v with Tv=Kv=1 and Zv=0. Its zero set is a compact section, spacelike by transversality to the null line. The effective circle on this sphere has the ordinary two poles. Indeed the action preserves the induced metric, a nonvanishing tangent generator would contradict the Euler characteristic, and at any zero the derivative is a faithful rotation representation by the isometry property. The indices are +1. An element fixing a nonpolar point fixes the orbit tangent, hence both directions there by orientation, and is the identity. The invariant section also shows that the orbits of K meet it once. All collar constructions can first be made at this compact section and then translated, shrinking the spatial collar as necessary.

Take Gaussian null coordinates (v,λ,y,φ) adapted to K and Z, with g_{vλ}=1, λ>0 on the exterior. In these coordinates K=∂v, Z=∂φ. Use the classification of the vacuum near-horizon geometry [C, Theorem 3.2]. In regular ingoing coordinates with λ=Γ(y)s and a diagonal choice of section coordinates, its leading terms are

    Γ(y)(−c²s²dv²+2dv ds)+h_yy(y)dy²+Y_H(y)(dφ+k s dv)²,

with Γ,c positive and c,k constant. Equivalently these coefficients result from the ingoing time and angle change in the Poincaré form of the extreme Kerr throat. The axial coordinate can be matched since the identity component of the isometry group of its nonround section is the rotation circle. The remaining terms have the orders given by smooth Taylor expansion in λ. In particular g_{vy}=O(s²), g_{vφ}=O(s) with the axis factor, g_{yφ}=O(s), g_{sA}=g_{ss}=0 for A angular, and g_{vs}=Γ. The mixed inverse coefficient is

    g^{sy}=−Γ⁻¹ h^{yA}(s)g_{vA}=O(s²),

using the vanishing of h^{yφ} at s=0 off the axis and polar regularity for the contracted expression. Also g^{ss}=s²(c²/Γ+O(s)), g^{yy}→1/h_yy. The determinant of the Killing block (T,Z) equals that of (K,Z) and is −s²Y_H times a smooth positive factor. The expansion is uniform in regular polar charts after removing the ordinary circle factor. The full volume density relative to dv ds and smooth angular area is regular and positive.

For reference the coefficient orders used in this argument are as follows. At a pole write u for smooth section polar distance. A subscript u or φ indicates a coordinate component off the pole, with the displayed factors removed before estimating uniformly. Smooth axisymmetric tensor expressions are understood in regular Cartesian polar charts.

| Quantity | In the ingoing frame | In the circular metric on s>0 | In the transformed circular metric |
| --- | --- | --- | --- |
| g(K,∂u), g(K,Z) | O(s²u), O(su²) | meridional cross term removed, azimuthal order O(su²) | cross term removed, azimuthal order O(su²) |
| angular uφ, φφ | O(su³), u² times a positive even factor | first removed, second unchanged | first removed, second times a smooth positive even factor |
| inverse ss, su, uu on invariant covectors | s² times a positive factor, O(s²u), positive even limit | unchanged | each multiplied by 4/D_q |
| determinant of the (K,Z) block | −s²u² times a positive factor | unchanged | multiplied by d_q²/16 |
| full volume relative to smooth angular area | positive even limit | unchanged | multiplied by d_q D_q/16 |

In the first row of the last column we are in the connected normalization with W_q(K)=0 at s=0. For the uφ order, the leading sphere metric is diagonal at s=0 and the mixed rotational tensor carries the factors from u du and u²dφ. The same g^{su} estimate follows in the inverse even though g_{vφ} is only first order in s. Positivity of the leading determinant coefficient follows from the throat model. Since no singular time change enters the invariant inverse coefficients, estimating them separately in this way avoids differentiating singular coordinate changes on the limiting sphere.

Both vacuum circularity scalars are constant by the Killing twist identities and commutation, and vanish on the axis. Hence on the open strip in (s,y) the orthogonal connection to the two Killing fields is flat. Integrate it, after changing to a stationary time and angle with T=∂t, to write the metric in the circular form −L²dt²+Y(dφ+w dt)²+m_AB dx^A dx^B, x=(s,y), with m^{AB}=g^{AB} on these invariant covectors. For fixed s>0 the time and angle changes extend at the poles. For example, in invariant polar radius u, g_{φv},g_{φs}=O(u²), g_{φu}=O(u³), g_{φφ}/u² is smooth even positive and g_{vu}=O(u). These orders follow by writing a smooth invariant symmetric tensor in Cartesian coordinates. Inversion of the two by two Killing block gives smooth even s-components and smooth odd u-components of both connections. The integrated translations thus extend as smooth invariant functions. Invariant covectors keep their inverse inner products under these coordinate changes.

Apply ProperTime.md (2) to the original metric using the expansion from §2. Global hyperbolicity and two-way access hold by hypothesis and vacuum gives timelike convergence. Thus f<1 everywhere in E. No transformed metric, maximal section or boundary value problem is needed up to this point.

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

The meridional metric m_q scales from m by D_q/4, the determinant of the Killing block by d_q²/16, and the spacetime volume density by d_q D_q/16. Hence the circular lapse satisfies L_q²=−det(Killing block)/Y_q=s² times a positive smooth factor. The meridional inverse coefficients have the orders in §3. To identify the limiting area, restrict the circular slice t_q=0 to constant s. Its density in dy dφ is

    √[Y_q / (m_q^{yy}−(m_q^{sy})²/m_q^{ss})]
       → (d_q/4)√(Y_H h_yy).

Indeed m_q^{yy}→4/(D_q h_yy) and (m_q^{sy})²/m_q^{ss}=O(s²). This proves equality with the regular section density without taking any limit of the coordinate changes. All ratios to a smooth sphere density have uniform limits, by the polar orders above. On the full circular slice, projection π_ang to (y,φ) pulls the limiting area form back to a form of squared comass

    (d_q/4)² Y_H h_yy m_q^{yy}/Y_q → 1.

This expression uses the inverse metric of the three-dimensional slice, not the inverse restricted to the two-dimensional cut. It too extends through both poles. The estimates are uniform on compact parameter intervals. In particular projection on tangent two-planes has area Jacobian at most 1+o(1) as s↓0.

Finally every original timelike path lifts along the same spatial projection to a timelike path for g_q. Apply A_q⁻¹=I−T⊗W_q/d_q to velocities, adjusting the time by integration and using stationarity. The time adjustments on fixed finite families of compact paths are uniformly bounded. Translations and small timelike endpoint variations give the two access bounds in ProperTime.md by compactness and the definition of the DOC. Apply its §§5–6 separately on each [δ,1], starting at q=1. For the transformed circular gauge t_q one has |ds/dt_q|≤L_q√(m_q^{ss})≤C s², so t_q±c/s are temporal near the horizon for small c>0. The corresponding end condition at infinity holds with t±cr. We may therefore prescribe the circular gauge deep in the throat when clipping. We have proved the Cauchy-time assertion needed for LastLevel.md without taking a limit slice at q=0.

## Sources and verification boundary

* [CC] P. T. Chruściel and J. Lopes Costa, arXiv:0806.0016.
* [C] P. T. Chruściel, arXiv:2305.07329.
* [LLU] D. A. Lee, M. Lesourd and R. Unger, arXiv:2112.12017.
* [R] A. F. Radu, arXiv:2610.09729. Only the local identities, end calculations, horizon computations and Lemma B.2 specified in these notes are used.
* [HLLZ] Y. Huang, J. Li, J. Li and X.-P. Zhu, arXiv:2611.16853, particularly the timelike lifting and past-boundary comparison strategy.
* [CG] P. T. Chruściel and G. J. Galloway, arXiv:1004.0513.
* Radu arXiv:2609.23872 and Truth Mines #1523, SmoothExtremalKerrUniqueness, for comparison with the orthogonal nontrapping approach. The latter takes a collar and the global nontrapping condition as data. We use neither as data. We do use the actual DOC and its access properties.
* Zhou arXiv:2611.11495v2, Theorem 1.1, concerns finite determination with a spacelike graph in a limiting orbit geometry. The inequality on p. 2 forces positive cosmological constant there. It does not settle the vacuum AF rotating case here.
* Truth Mines #999, RotatingDegenerateHawkingRigidity, for the local smooth collar theorem.

Charge.lean checks integral consequences of the horizon trace and flux inputs. LastLevel.lean checks quantitative ODE separation and a contraction implication used at the stopping level. The vacuum-end null translation exclusion, starting from the normalized lapse and shift chart, is also proved in Lean in WeakStationaryEnd. The quoted initial-data asymptotic theorem and coordinate change are separate. These checks do not verify the full geometric inputs, comparison or uniqueness claim. TimelikeEnd.md, ProperTime.md and LastLevel.md are part of this paper argument. Multiple horizons would require control of separate periods and split charge.
