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

### Order of the constants

| Step | Fixed first | Then chosen | Uniformity |
| --- | --- | --- | --- |
| Starting prescribed curvature | original metric and gauges | energy and fixed middle bound, large R and small ε | inner smallness independent of large R |
| Positive-parameter path | δ, a regular compact collar at each end | fixed s₀,r₀ and finite access families | independent of ε and q∈[δ,1] |
| Moving heights | R beyond the spatial images of the access families | common middle bound B(δ,R) | independent of ε and q |
| Inner barriers | s₀ and B | small ε, also satisfying the starting restrictions | fixed throughout the compact path |
| Moving lapse | fixed cuts with the outer sphere strictly mean convex in the spacetime sense | constants in the normal-plane boost bound | independent of the graph on the path |
| Closing a sequence | both cuts and limiting parameter | temporal slab, graph boxes and elliptic estimates | only needed on a late tail, no uniformity as δ↓0 |

For the one-cone comparison the distant radius of a **comparison** cut is independent of the outer cut of this existence problem. The latter can move arbitrarily far out as δ decreases.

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

Here and below constants may depend on the fixed cuts. Let V=−grad τ/√(−g⁻¹(dτ,dτ)), v=−g(ν,V) and η=arcosh v where v>2. Take k(X,Y)=−g(∇_Xν,Y). The trace of k is an ambient function H with bounded first derivatives, namely zero or the prescribed source with the corresponding sign. In this paragraph all ambient coefficient bounds, including the C¹ norm of the prescribed curvature, are on the fixed slab, not on domains with varying cutoffs. The computation [R, (B.8)–(B.10)] yields, for every small b>0,

    Δv ≥ (1−b)|k|²v−C_b v³,
    |∇η| ≤ max_i |k_i|+Cv,     |Δτ|≤Cv².

To check the changes, in a frame with time axis V the components of ν and an adapted orthonormal tangent frame are O(v). Codazzi introduces the extra term ∇_Σ H paired with the tangential part of V, of size O(v²). More explicitly each unit tangent in an orthonormal frame costs O(v) in a fixed ambient norm. Its action on the prescribed curvature costs O(v), and the tangential projection of V has intrinsic norm √(v²−1). Thus the full contraction introduced by Codazzi costs O(v²), not a term with a derivative of k. The ambient trace term from ∑∇_{e_a}e_a introduces H times a derivative in the ν direction, costing O(v²) in Δv. In Δτ it costs O(v). All other terms have exactly the bounds of (B.8), in particular the mixed term C|k|v² is absorbed by b|k|²v+C_b v³. If |k₁| is largest then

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
