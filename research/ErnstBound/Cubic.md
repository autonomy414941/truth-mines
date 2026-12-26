# A cubic Ernst bound without any period condition

w-8c2f, paper candidate in the multiple-component setting. Use the one-ended smooth stationary AF vacuum black hole hypotheses of rotating-throat-v3.md, allowing an arbitrary finite number of spherical horizon components, without imposing rotation or degeneracy. Use the same conventions

    α=g(T,·),   F=dα/2,    f=−g(T,T),    dψ=2i_T *F,    ψ(∞)=0,

with T future unit at infinity and ADM mass scaled to one. The regular product and mass arguments through §2 work as stated with several boundary spheres. Use the local Killing collars of komar-support.md §1 and the starting Dirichlet problem of vanishing-periods.md §2 (only the original vacuum problem, with the barriers in nonrotating-finite-cuts.md). In particular f<1 on the DOC. No section or spacelike-graph hypothesis is added here.

**Claim.** Everywhere in the DOC,

    (1−f)³ > f ψ² .                                               (1)

There is a smooth stationary time u, Tu=1, with

    −g⁻¹(du,du) > 3−3f+f²+ψ².                                    (2)

These statements concern the original vacuum metric. None of the individual periods has to vanish. In particular a critical comparison can be made even when the ordinary Harrison transform fails to exist as a global spacetime with nonperiodic time. The proof does not show that the periods vanish.

## 1. The comparison metrics

For 0≤λ≤1 put

    P=(1−λ f)³−λ³ fψ²,   C=3λ−3λ² f+λ³(f²+ψ²),   P=1−f C.
    G_λ=√P g−(C/√P) α⊗α.                                         (3)

Use this formula only where P>0. The metric is smooth and Lorentzian by the rank-one determinant formula and continuous scaling of the rank-one term, since P+f C=1. Its cones contain the original timelike cone, since C≥0. This gives the time orientation. In particular every original timelike curve still works with exactly the same coordinates. We have

    −G_λ(T,T)=f/√P,   G_λ(T,·)=α/√P,    G_λ⁻¹=(g⁻¹+C T⊗T)/√P.

In the timelike region the connection ϑ and invariant metric γ are unchanged,

    g=−f(dt+ϑ)²+γ/f,      G_λ=−(f/√P)(dt+ϑ)²+(√P/f)γ.

In contrast to the local Harrison metrics used in the next proof, (3) is a globally defined tensor wherever P>0, including across the zeros of f.

## 2. Timelike convergence by two spacelike reductions

Fix λ>0. Put c=1/λ, q=(c−1)/(c+1), j=1/(c+1)=(1−q)/2, Q=√(1−q²)=2j√c. Let A=c−f, d=A²+ψ², E=2j(A−iψ), D=|E|². All denominators are strictly positive where used since f<1. Take any small stationary chart with g=h+2a dt−f dt², a spatial. Take a **local** Harrison primitive W=W_q with W(T)=d_q−D, d_q positive constant, and the metric and field of rotating-throat-v3.md §4. No equality of the choices on different charts will be needed. Set

    τ=d_q t/4,    θ=dτ+w,   w=W|section/4,   U=f/(j²d).

Thus W=4θ−(4D/d_q)dτ. The local Harrison metric and a real Maxwell potential are

    g_q=j²d h+2a θ−U θ²,       A_em=Q a/2+Bθ,   B=√c A/(j d).

Indeed use the pullback formula for the metric and take the real part of vanishing-periods.md (6). The latter gives potential Qα/2 + Q Re(W/E)/(2(1−q)), differing from A_em by the constant form −2Qc dτ/d_q. In particular dA_em=F_q, and in these conventions Ric_q=2(F_q·F_q−g_q F_q²/4), where the dot contracts the second indices and F_q² is the full contraction.

On the product with a line coordinate χ put

    g₅=g_q+(dχ+A_em)².

The Killing field ∂_τ keeping χ fixed is spacelike, since

    R=B²−U=(A³−f ψ²)/(j²d²)=c³P/(j²d²)>0.

For its quotient take the four-dimensional Einstein metric in the sense of the conformal factor in dimensional reduction (Einstein frame). This is the square root of R times the orthogonal quotient:

    G′=√R [ j²d h+ξ²−(a+Bξ)²/R ],      ξ=dχ+Qa/2.

Substitution of dχ=−j c^(3/2) dt yields **G′=j c^(3/2) G_λ**. To check the cancellation, the bracket divided by j²d equals h+2a dt−f dt²−(C/P)(a−f dt)². In particular w has disappeared completely. These polynomial equalities after clearing denominators also hold for f=0. They were checked independently by symbolic expansion.

Here are details for the curvature sign. For a spacelike Killing direction with metric m+s²(dz+β)², write e for the vertical unit vector, horizontal lifts implicitly, and L=dβ. The Ricci formulas are

    Ric_tot,ij = Ric_m,ij−s⁻¹ Hess_m(s)_ij−s²(L·L)_ij/2,
    Ric_tot,ee = −s⁻¹Δ_m s+s² L²/4.

For example the horizontal connection on lifts X,Y is the base connection with added vertical part −s L(X,Y)e/2, ∇_X e=s L(X,·)♯/2, ∇_e X=∇_X e+(X log s)e and ∇_e e=−grad log s. Tracing gives the formulas, and for s=1 the mixed component is a signed half divergence of L.

First apply this to χ. The mixed component is zero by Maxwell. The two diagonal blocks of Ric₅ are (3/2)F_q·F_q−g_q F_q²/2 and F_q²/4. Equivalently, with H=*_{g_q}F_q pulled back from the base,

    Ric₅=(3/2)(H·H−g₅ H²/6),

by the four-dimensional Lorentzian duality identities. Next apply the formulas to τ, now with s=√R and m the bracket in G′. The four-dimensional conformal Ricci law for G′=s m gives

    Ric_G′ = Ric₅|hor + (Ric₅,ee/2)m
              + (3/2)dlog s⊗dlog s + (s²/2)(L·L−m L²/4).

Decompose H=H₀+ℓ∧e♭ in this second orthogonal splitting. The sum of the first two terms becomes

    (3/2)(H₀·H₀−m H₀²/4+ℓ⊗ℓ).

Every term is nonnegative on timelike vectors, by the sum of squares for Maxwell stress in a unit rest frame. The constant homothety gives timelike convergence for (3). This argument is entirely local and works also at λ=1. At λ=0 use vacuum.

## 3. Uniform end controls through the critical parameter

At any horizon P≥1. On a rotating collar all quantities in (3) are invariant under the axial field, since the axial derivative of ψ is constant and vanishes at the axis. The same K_i is null normal there. In fact α(K_i)=0 on the horizon, and the covector and first norm derivative for K_i are both multiplied there by √P. Thus κ_i is unchanged. In circular coordinates of vanishing-periods.md §2 the meridional metric is multiplied by √P, the two-Killing determinant is unchanged, and

    Y_new=Y(1−C L²)/√P,   L_new²=L²√P/(1−C L²),

where Y is the azimuthal coefficient and L the circular lapse. Thus the area density on the horizon is unchanged. The same circular time remains temporal on a small collar, and the product L_new² m_new^{ss}=L²m^{ss}/(1−C L²) has the same leading term. All the orders for radial barriers in that note and rotating-throat-v3.md persist uniformly. On a nonrotating collar the horizon has P=1. In either coframe of nonrotating-finite-cuts.md the one-form α is O(s) and P=1+O(s²). In the nondegenerate expansion the orders of tt, ts, tA are preserved including the coefficient −κ_i² of s² in tt, by direct substitution. In the degenerate expansion the leading coframe metric is unchanged. This suffices for the same barriers and contains no assertion of exact circularity there.

At infinity work in the radial vacuum gauge of rotating-throat-v3.md §2. Write B=1−λ+2λ/r. Uniformly for 0≤λ≤1,

    B≥min(1,2/r),    P=B³(1+O₂(1/r)).

Here estimates with two derivatives are in scaled annuli. In particular λ³ ψ²/B³=O₂(r⁻¹). The one-form ϑ is O₂(r⁻²). On such an annulus the relative tilt of t=constant is O₂(r⁻²/√P)=O₂(r^−1/2). Thus this time remains temporal. For a direct check of the spherical expansion at a large radius r₀, freeze B₀=B(r₀), scale the metric by 1/(r₀² B₀^(3/2)), x by 1/r₀ and t by 1/(r₀ B₀^(3/2)). In these coordinates with ρ=r/r₀ the metric differs in C² by O(r₀^−1/2) from

    −b^(-3/2) dt_scaled²+b^(3/2)(dρ²+ρ² dω²),
    b=1−β+β/ρ,    β=(2λ/r₀)/B₀ ∈ [0,1].

The model at ρ=1 has outward mean curvature 2−3β/2≥1/2 and zero trace along the future unit normal to the time slice. Hence H₀>|p₀| uniformly in this scaling, for the boost frame based on the projection of T as well. That projection in the scaled unit direction stays timelike. Fix once and for all a sufficiently large **finite** cut radius R. After undoing the scaling, the bounds on this fixed outer boundary are uniform in λ.

## 4. Continuation up to the first zero

A first zero of P, if any for λ≤1, occurs at some λ_* >0 in a fixed compact middle by §3. Work initially below λ_*. The same reasoning applies up to and including 1 if there is no zero. The following uniformity matters for the contradiction.

Start the maximal graph problem at λ=0 on a fixed compact annulus with one small cut s=ε on each end and the fixed distant sphere. Use the gauges above. Make R large enough for the original existence argument and the chosen finite families of access curves. These curves can be fixed using the original metric independently of λ, with no change at all in spatial projection or time change. Thus all spacelike stationary graphs zero on the outer cut have a common height bound on the fixed middle through s=s₀ on each end, independently of λ<λ_*. Indeed the cylinder from the large reference sphere to R also has a uniform bound on spatial slopes by the timelike chart and §3. Choose ε sufficiently small for the starting argument, for these finite access paths, and for the inner barriers with that common middle bound. By §3 these barriers give uniform height bounds on the remaining parts and n≤C₁ ε at the inner cuts for graph lapse n=−G_λ(T,ν). The first-zero set is outside all inner collars and inside the fixed outer cut.

Continue maximal graphs on every closed parameter interval below λ_*. For clarity about this invocation of rotating-throat-v3.md, the signed normal variation n obeys

    Δ_graph n=(|k|²+Ric_G(ν,ν)) n≥0.

The outer boost estimate of that paper uses only the strictly signed mean curvature vector, a timelike projection of T and fixed smooth cut geometry. All hold by §3 with constants independent of λ<λ_*. Hence n≤C₂ independent even of approach to the first zero. For existence on each compact parameter interval one needs also interior spacelikeness and compactness. The proper time estimate before the temporal-function lemma [Radu arXiv:2610.09729, Lemma B.2] only needs a bound for curves in **each compact subset** of the full product. Extend the graphs by the native times as in the paper. On such a subset the lapse is bounded, by the preceding estimate on the annulus and compactness on the remaining ends. Thus the lemma applies exactly as there. The angle, elliptic compactness and openness proofs on the fixed annulus need only the chosen closed parameter interval. This argument also works for an interval containing λ=1 when P is everywhere positive. It requires no uniform control of the lapse on the unbounded end at the critical parameter.

A first zero would have f>0. On its fixed spatial point, all previous graphs satisfy

    f/√P=−G_λ(T,T)≤n²≤C₂²,

an impossibility as λ increases to λ_*. This proves (1). Complete the continuation through λ=1. Smoothing the seams of the extended temporal time preserves Tu=1 and timelikeness, by convexity in stationary charts. Formula (3) for the inverse gives (2).

## 5. Limits of this comparison

No global hyperbolicity is claimed for G₁. Radial travel in the exterior can have finite stationary time cost at infinity. At λ=1 the areas of the distant comparison spheres grow like a constant times r^(1/2), so this argument by itself gives no finite throat area equality. The condition is automatic where f≤0. In inverse Ernst variables r_E+1=2(1−f)/|1−σ|², z_E=2ψ/|1−σ|², (1) says z_E²<2(r_E+1), by multiplying by |1−σ|⁴/4. In particular the estimate has a nontrivial effect in the timelike region, even with arbitrary horizon periods.
