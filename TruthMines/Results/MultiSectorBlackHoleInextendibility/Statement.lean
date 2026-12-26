module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Maximal
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import TruthMines.Results.AsymptoticallyKasnerInextendibility.Statement
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.Statement

/-!
# Symmetry-Free Particle-Horizon Contracting Singularities, Exterior-Complete Boundary Trapping, and Global Multi-Sector Black-Hole `C⁰ ∩ W^{1,s}_loc` (`1 < s ≤ ∞`) Inextendibility

This module specifies `Claim.multisector_black_hole_w1s_inextendibility`, unifying four geometric
and analytic advances toward the four-dimensional Strong Cosmic Censorship Conjecture in
`C⁰ ∩ W^{1,2}_loc` (**Christodoulou**, *The Formation of Black Holes in General Relativity*, EMS
Monographs, 2009, Prologue pp. 7–11; **Dafermos & Luk**, `arXiv:1710.01722`, Conjecture 3, p. 21)
and low-regularity cosmological / gravitational-collapse singularity inextendibility:

1. **Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`) Obstruction for Sub-Ballistic Contracting /
   Particle-Horizon Singularities (Advancing Graf & van den Beld-Serrano `arXiv:2409.13799` Table 1
   and Sbierski `arXiv:2007.12049` Theorem 3.7 from `C^{0,1}_loc` down to `C⁰ ∩ W^{1,1}_loc`):**
   For four-dimensional contracting singularities with a finite-time Big Bang / Big Crunch and a
   particle horizon (`∫_0^{T₀} a_min(τ)⁻¹ dτ < ∞`, transverse two-area `ω_area(τ) → 0` as `τ ↓ 0⁺`),
   including spatially flat (`K = 0`) and hyperbolic (`K = -1`) FLRW spacetimes with scale factor
   `a(τ) = τ^p` (`0 < p < 1`, covering scalar-field `p = 1/3`, radiation `p = 1/2`, and
   Oppenheimer–Snyder dust `p = 2/3`) as well as inhomogeneous anisotropic tidally-contracting
   black-hole interior collars (**Van de Moortel**, `arXiv:2510.07431v2`, Theorem I & Conjectures
   1.1, 1.3), prior symmetry-free inextendibility results in the external literature reached only
   locally Lipschitz regularity `C^{0,1}_loc = W^{1,∞}_loc` (**Sbierski**, *Duke Math. J.* **171**
   (2022), Theorem 3.7; see **Graf & van den Beld-Serrano**, `arXiv:2409.13799`, Table 1 p. 8, where
   lower-regularity results required strongly spherically symmetric or strongly axisymmetric
   candidate extensions).
   Combining an Euler–Lagrange / Koszul Grönwall bound on the spatial covariant observer momenta
   `J_i = g(∂_{x^i}, ∂_t)` along vertical boundary-chart rays with four-dimensional metric volume
   collapse (`∫_0^{τ_max(ε)} a_min(s) ω_area(s) ds = o(ε)` against `Ω(ε)` in four dimensions, where
   `d - 1 = 2 > 0` provides transverse area collapse unavailable in `1 + 1` dimensions), we prove
   that for **every** `1 ≤ s ≤ ∞` (already at the `s = 1` endpoint `C⁰ ∩ W^{1,1}_loc`, and hence in
   Christodoulou's `C⁰ ∩ W^{1,2}_loc`) and **every** proper `C⁰ ∩ W^{1,s}_loc` extension (imposing
   no symmetry, time-orientability, or field equation on `(M_ext, g_ext)` and no spatial
   compactness), `volume (subBallisticContractingExitSet4 B C) = 0`, and global `(0, T₀) × ℝ³`
   spacetimes satisfy `futureBoundary4 g T g_ext ι = ∅` (and time-dually `pastBoundary4 = ∅`).

2. **Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`) Exit-Measure Vanishing at Positive-Area
   Double-Null Corners (`PositiveAreaDoubleNullCorner4`):**
   Generalizes the positive-radius double-null corner exclusion of **Y. Li** (`hexagon:2612.01235v1`,
   Lemma 2.11, proved there for spherically symmetric warped products using three `SO(3)` rotational
   Killing fields) to arbitrary four-dimensional symmetry-free curved incoming-shift metrics
   `g = -2 Ω² (du ⊗ dv + dv ⊗ du) + γ_{AB} (dϑ^A - b_v^A dv) ⊗ (dϑ^B - b_v^B dv)` approaching
   `(u, v) → (u_f⁻, 0⁻)`, bounding both observer null momenta `b_L = -g(∂_t, L)` and
   `b_u = -g(∂_t, ∂_u)` linewise without Killing fields via AM–GM control `√q ≤ C (u̇ + v̇)` and
   comparing `O(ε²)` corner four-volume against `Ω(ε)` chart four-volume.

3. **Exterior Timelike-Completeness Black-Hole Boundary Trapping and Global Unconfined Multi-Sector
   Black-Hole `C⁰ ∩ W^{1,s}_loc` (`1 < s ≤ ∞`) Inextendibility:**
   - Generalizing **Galloway, Ling & Sbierski** (*Commun. Math. Phys.* **359** (2018), 937–949 /
     `arXiv:1704.00353`, Theorems 1, 3.3 & 3.6) from globally timelike-complete spacetimes to
     black-hole spacetimes with an open future interior `B_int ⊆ M` whose exterior `M \ B_int` is
     future timelike geodesically complete for trajectories not entering `B_int`
     (`IsExteriorTimelikeCompleteOutside4 g T B_int`), every nonempty `futureBoundary4 g T g_ext ι`
     produces an adapted Lipschitz `UnderGraphBoundaryChart4 g T g_ext ι` whose **entire**
     under-graph open region maps into `ι '' B_int` (recovering Galloway–Ling–Sbierski's global
     `C⁰`-inextendibility theorem when `B_int = ∅`).
   - Combining exterior boundary trapping with countable interior sector exhaustion across
     anisotropic/vacuum Kasner crushing collars (`AsymptoticallyKasnerCollar4`), sub-ballistic
     contracting collars (`SubBallisticContractingCollar4`), positive-area double-null corners
     (`PositiveAreaDoubleNullCorner4`), and total-`ℓ = 2` spherical spin-`2` Cauchy-horizon collars
     (`SphericalSpin2CauchyHorizon4`, **Luk & Sbierski**, `arXiv:2604.04877v1`), we obtain
     **unconfined** global future inextendibility `futureBoundary4 g T g_ext ι = ∅` across all
     `1 < s ≤ ∞` (in particular `s = 2`, eliminating the connected-component confinement hypothesis
     of `TruthMines.Results.BlackHoleCauchyHorizonInextendibility`).

4. **Satisfiability and Sharpness Witnesses (Flat/Hyperbolic FLRW for `0 < p < 1` vs. 4D Pure
   Einstein Vacuum `Ric(g) = 0` Milne Cone at `p = 1`):**
   - Certifies global satisfiability of `SubBallisticContractingCollar4` and
     `IsGlobalSubBallisticContractingSpacetime4` on `(0, 1) × ℝ³` for every power-law FLRW exponent
     `p ∈ (0, 1)` (yielding symmetry-free `C⁰ ∩ W^{1,1}_loc` inextendibility).
   - Certifies exact sharpness of the particle-horizon threshold `∫_0^1 a_min(τ)⁻¹ dτ < ∞` at the
     critical exponent `p = 1`: on `(0, 1) × ℝ³`, the algebraic four-dimensional pure Einstein
     vacuum (`g.IsVacuum`, `Ric(g) = 0`) Milne spacetime
     `g = -dτ² + τ² (δ_{ij} - y_i y_j / (1 + ‖y‖²)) dy^i dy^j` is globally hyperbolic with all
     three spatial directions contracting to zero (`a_min(τ) = τ → 0`, `ω_area(τ) = τ² → 0`) yet
     admits a proper smooth (`s = ⊤`, hence `C⁰ ∩ W^{1,∞}_loc`) isometric extension into 4D
     Minkowski space `(ℝ⁴, η)` with `(futureBoundary4 g T η_ext Ψ).Nonempty`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology BigOperators NNReal ENNReal

namespace TruthMines.Results.MultiSectorBlackHoleInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility
/-! ### 1. Sub-Ballistic Contracting / Particle-Horizon Collars and Exit Sets -/

/-- Four-dimensional sub-ballistic contracting (particle-horizon) metric collar
`g = -N(τ, x)² dτ² + h_{ij}(τ, x) dx^i dx^j` on `(0, T₀)_τ × U_sp` (`U_sp ⊆ ℝ³` open, no spatial
compactness or symmetry assumed), oriented so that `τ ↓ 0⁺` in the future direction
(`g(T, -∂_τ) < 0`), with lower scale `a_min(τ) > 0` satisfying the particle-horizon condition
`∫_0^{T₀} a_min(τ)⁻¹ dτ < ∞` and boundedness `a_min(τ) ≤ A_max`, and transverse two-area factor
`ω_area(τ) → 0` as `τ ↓ 0⁺` such that `det h(τ, x) ≤ C_h² a_min(τ)² ω_area(τ)²` locally. -/
structure SubBallisticContractingCollar4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g) where
  chart : OpenPartialHomeomorph M Vec4
  chart_mem : chart ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M
  T₀ : ℝ
  hT₀_pos : 0 < T₀
  U_sp : Set Vec3
  hU_open : IsOpen U_sp
  htarget : chart.target = {y : Vec4 | y 0 ∈ Set.Ioo 0 T₀ ∧ spatialProj4 y ∈ U_sp}
  N_lapse : ℝ → Vec3 → ℝ
  h_sp : ℝ → Vec3 → Matrix (Fin 3) (Fin 3) ℝ
  a_min : ℝ → ℝ
  ω_area : ℝ → ℝ
  hN_smooth : ContDiffOn ℝ (⊤ : ℕ∞)
    (fun y : Vec4 => N_lapse (y 0) (spatialProj4 y)) chart.target
  hh_smooth : ∀ i j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞)
    (fun y : Vec4 => h_sp (y 0) (spatialProj4 y) i j) chart.target
  hN_pos : ∀ τ ∈ Set.Ioo 0 T₀, ∀ x ∈ U_sp, 0 < N_lapse τ x
  hh_symm : ∀ τ ∈ Set.Ioo 0 T₀, ∀ x ∈ U_sp, ∀ i j : Fin 3, h_sp τ x i j = h_sp τ x j i
  hmetric : ∀ y ∈ chart.target,
    let τ := y 0
    let x := spatialProj4 y
    let q := chart.symm y
    let e := fun μ : Fin 4 => AtlasChart.field chart (basisVec4 μ) q
    g.form q (e 0) (e 0) = -(N_lapse τ x) ^ 2 ∧
    (∀ i : Fin 3, g.form q (e 0) (e i.succ) = 0) ∧
    (∀ i j : Fin 3, g.form q (e i.succ) (e j.succ) = h_sp τ x i j)
  hfuture_crushing : ∀ y ∈ chart.target,
    let q := chart.symm y
    g.form q (T.field q) (-AtlasChart.field chart (basisVec4 0) q) < 0
  ha_cont : ContinuousOn a_min (Set.Ioo 0 T₀)
  ha_pos : ∀ τ ∈ Set.Ioo 0 T₀, 0 < a_min τ
  ha_bdd : ∃ A_max : ℝ, 0 < A_max ∧ ∀ τ ∈ Set.Ioo 0 T₀, a_min τ ≤ A_max
  ha_particle_horizon : IntegrableOn (fun τ => (a_min τ)⁻¹) (Set.Ioo 0 T₀) volume
  hω_cont : ContinuousOn ω_area (Set.Ioo 0 T₀)
  hω_nonneg : ∀ τ ∈ Set.Ioo 0 T₀, 0 ≤ ω_area τ
  hω_zero : Tendsto ω_area (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
  hlocal_bounds : ∀ x_star ∈ U_sp,
    ∃ (r_loc T_loc c_N C_N c_h C_h : ℝ) (M_sp : ℝ → ℝ),
      0 < r_loc ∧ T_loc ∈ Set.Ioc (0 : ℝ) T₀ ∧
      0 < c_N ∧ c_N ≤ C_N ∧ 0 < c_h ∧ c_h ≤ C_h ∧
      Metric.ball x_star r_loc ⊆ U_sp ∧
      ContinuousOn M_sp (Set.Ioo 0 T_loc) ∧
      (∀ τ ∈ Set.Ioo 0 T_loc, 0 ≤ M_sp τ) ∧
      IntegrableOn (fun τ => (1 + M_sp τ) / a_min τ) (Set.Ioo 0 T_loc) volume ∧
      (∀ τ ∈ Set.Ioo 0 T_loc, ∀ x ∈ Metric.ball x_star r_loc,
        c_N ≤ N_lapse τ x ∧ N_lapse τ x ≤ C_N ∧
        (∀ ξ : Vec3, c_h * (a_min τ) ^ 2 * ‖ξ‖ ^ 2 ≤
          ∑ i : Fin 3, ∑ j : Fin 3, h_sp τ x i j * ξ i * ξ j) ∧
        (∀ i : Fin 3, h_sp τ x i i ≤ C_h) ∧
        (h_sp τ x).det ≤ C_h ^ 2 * (a_min τ) ^ 2 * (ω_area τ) ^ 2 ∧
        (∀ k : Fin 3,
          |fderiv ℝ (fun y => N_lapse τ y) x (EuclideanSpace.single k (1 : ℝ))| ≤ M_sp τ) ∧
        (∀ k : Fin 3, ∀ ξ : Vec3,
          |∑ i : Fin 3, ∑ j : Fin 3,
            fderiv ℝ (fun y => h_sp τ y i j) x (EuclideanSpace.single k (1 : ℝ)) * ξ i * ξ j| ≤
            M_sp τ * (∑ i : Fin 3, ∑ j : Fin 3, h_sp τ x i j * ξ i * ξ j)))

/-- Boundary-chart spatial parameters `y ∈ B(0, r)` whose vertical exit curve `(t, y)` (`t ↑ f(y)`)
enters `C.chart.source` and approaches the contracting boundary `{0} × C.U_sp`. -/
def subBallisticContractingExitSet4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (C : SubBallisticContractingCollar4 g T) : Set Vec3 :=
  {y ∈ Metric.ball (0 : Vec3) B.r |
    ∃ (t₀ : ℝ) (x_lim : Vec3) (γ_exit : ℝ → M),
      -B.ε₀ < t₀ ∧ t₀ < B.f y ∧ x_lim ∈ C.U_sp ∧
      (∀ t ∈ Set.Ico t₀ (B.f y),
        γ_exit t ∈ C.chart.source ∧ ι (γ_exit t) = B.c.symm (joinTimeSpatial4 t y)) ∧
      Tendsto (fun t => (C.chart (γ_exit t)) 0)
        (nhdsWithin (B.f y) (Set.Iio (B.f y))) (nhds 0) ∧
      Tendsto (fun t => spatialProj4 (C.chart (γ_exit t)))
        (nhdsWithin (B.f y) (Set.Iio (B.f y))) (nhds x_lim)}

/-- Global non-compact sub-ballistic contracting spacetime structure on `(0, T₀) × ℝ³` satisfying
quadratic-radial spatial coercivity `c_glob * a_min(τ)² / (1 + ‖x‖²) * ‖ξ‖² ≤ h_sp(τ, x)(ξ, ξ)`
and `N_lapse(τ, x) ≤ C_glob` (covering both spatially flat `K = 0` and Beltrami-hyperbolic `K = -1`
FLRW models with a finite-time Big Crunch / Big Bang and particle horizon, as well as global
inhomogeneous perturbations). -/
structure IsGlobalSubBallisticContractingSpacetime4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    (C : SubBallisticContractingCollar4 g T) : Prop where
  hsource_univ : C.chart.source = Set.univ
  hU_univ : C.U_sp = Set.univ
  hglobal_drift :
    ∃ (c_glob C_glob : ℝ), 0 < c_glob ∧ 0 < C_glob ∧
      ∀ τ ∈ Set.Ioo 0 C.T₀, ∀ x ξ : Vec3,
        C.N_lapse τ x ≤ C_glob ∧
        c_glob * (C.a_min τ) ^ 2 / (1 + ‖x‖ ^ 2) * ‖ξ‖ ^ 2 ≤
          ∑ i : Fin 3, ∑ j : Fin 3, C.h_sp τ x i j * ξ i * ξ j

/-! ### 2. Symmetry-Free Positive-Area Double-Null Corners -/

/-- Symmetry-free four-dimensional incoming-shift double-null corner collar
`g = -2 Ω² (du ⊗ dv + dv ⊗ du) + γ_{AB} (dϑ^A - b_v^A dv) ⊗ (dϑ^B - b_v^B dv)` on
`(u_min, u_f) × (-δ₀, 0) × S²` whose metric nondegeneracy, tangential derivatives, and integrable
transverse incoming lapse/screen-derivative envelope `h_corner ∈ L¹(-v₁, 0)` hold uniformly up to
the upper corner `(u, v) → (u_f⁻, 0⁻)` (requiring no `SO(3)` symmetries and no curvature blow-up). -/
structure PositiveAreaDoubleNullCorner4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2) where
  ι_S2 : S2 → Vec3
  hS2_round : IsUnitRoundTwoSphereEmbedding2 h_S2 ι_S2
  u_min : ℝ
  u_f : ℝ
  δ₀ : ℝ
  hu_lt : u_min < u_f
  hδ₀_pos : 0 < δ₀
  collarSet : Set M
  hcollar_open : IsOpen collarSet
  Φ : ℝ → ℝ → S2 → M
  u_coord : M → ℝ
  v_coord : M → ℝ
  ϑ_coord : M → S2
  hΦ_smooth : ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, Vec4) ∞
    (fun p : Vec2 × S2 => Φ (p.1 0) (p.1 1) p.2)
    ({uv : Vec2 | uv 0 ∈ Set.Ioo u_min u_f ∧ uv 1 ∈ Set.Ioo (-δ₀) 0} ×ˢ Set.univ)
  hu_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) ∞ u_coord collarSet
  hv_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, ℝ) ∞ v_coord collarSet
  hϑ_smooth : ContMDiffOn 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec2) ∞ ϑ_coord collarSet
  hΦ_mem : ∀ u ∈ Set.Ioo u_min u_f, ∀ v ∈ Set.Ioo (-δ₀) 0, ∀ ϑ : S2, Φ u v ϑ ∈ collarSet
  hΦ_left_inv : ∀ u ∈ Set.Ioo u_min u_f, ∀ v ∈ Set.Ioo (-δ₀) 0, ∀ ϑ : S2,
    let q := Φ u v ϑ
    u_coord q = u ∧ v_coord q = v ∧ ϑ_coord q = ϑ
  hΦ_right_inv : ∀ q ∈ collarSet,
    u_coord q ∈ Set.Ioo u_min u_f ∧ v_coord q ∈ Set.Ioo (-δ₀) 0 ∧
    Φ (u_coord q) (v_coord q) (ϑ_coord q) = q
  Ω_sq : ℝ → ℝ → S2 → ℝ
  b_v : ℝ → ℝ → (ϑ : S2) → TangentSpace 𝓘(ℝ, Vec2) ϑ
  γ_screen : ℝ → ℝ → (ϑ : S2) →
    TangentSpace 𝓘(ℝ, Vec2) ϑ →L[ℝ] TangentSpace 𝓘(ℝ, Vec2) ϑ →L[ℝ] ℝ
  hΩ_pos : ∀ u ∈ Set.Ioo u_min u_f, ∀ v ∈ Set.Ioo (-δ₀) 0, ∀ ϑ : S2, 0 < Ω_sq u v ϑ
  hΩ_smooth : ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
    (fun p : Vec2 × S2 => Ω_sq (p.1 0) (p.1 1) p.2)
    ({uv : Vec2 | uv 0 ∈ Set.Ioo u_min u_f ∧ uv 1 ∈ Set.Ioo (-δ₀) 0} ×ˢ Set.univ)
  hb_v_smooth : ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) ∞
    (fun p : Vec2 × S2 =>
      TotalSpace.mk' (E := TangentSpace 𝓘(ℝ, Vec2)) Vec2 p.2 (b_v (p.1 0) (p.1 1) p.2))
    ({uv : Vec2 | uv 0 ∈ Set.Ioo u_min u_f ∧ uv 1 ∈ Set.Ioo (-δ₀) 0} ×ˢ Set.univ)
  hγ_symm : ∀ (u v : ℝ) (ϑ : S2) (w₁ w₂ : TangentSpace 𝓘(ℝ, Vec2) ϑ),
    γ_screen u v ϑ w₁ w₂ = γ_screen u v ϑ w₂ w₁
  hγ_pos : ∀ u ∈ Set.Ioo u_min u_f, ∀ v ∈ Set.Ioo (-δ₀) 0, ∀ ϑ : S2,
    ∀ w : TangentSpace 𝓘(ℝ, Vec2) ϑ, w ≠ 0 → 0 < γ_screen u v ϑ w w
  hγ_smooth : ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2))
    (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ)) ∞
    (fun p : Vec2 × S2 =>
      TotalSpace.mk'
        (E := fun ϑ : S2 => TangentSpace 𝓘(ℝ, Vec2) ϑ →L[ℝ] TangentSpace 𝓘(ℝ, Vec2) ϑ →L[ℝ] ℝ)
        (Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ) p.2 (γ_screen (p.1 0) (p.1 1) p.2))
    ({uv : Vec2 | uv 0 ∈ Set.Ioo u_min u_f ∧ uv 1 ∈ Set.Ioo (-δ₀) 0} ×ˢ Set.univ)
  hmetric : ∀ u ∈ Set.Ioo u_min u_f, ∀ v ∈ Set.Ioo (-δ₀) 0, ∀ ϑ : S2,
    let q := Φ u v ϑ
    let du_vec := curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => Φ s v ϑ) u
    let dv_vec := curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => Φ u s ϑ) v
    let ι_tan := mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec4) (fun z => Φ u v z) ϑ
    let L_vec := dv_vec + ι_tan (b_v u v ϑ)
    g.form q du_vec du_vec = 0 ∧
    g.form q L_vec L_vec = 0 ∧
    g.form q du_vec L_vec = -2 * Ω_sq u v ϑ ∧
    (∀ w : TangentSpace 𝓘(ℝ, Vec2) ϑ,
      g.form q du_vec (ι_tan w) = 0 ∧ g.form q L_vec (ι_tan w) = 0) ∧
    (∀ w₁ w₂ : TangentSpace 𝓘(ℝ, Vec2) ϑ,
      g.form q (ι_tan w₁) (ι_tan w₂) = γ_screen u v ϑ w₁ w₂)
  hfuture_null : ∀ u ∈ Set.Ioo u_min u_f, ∀ v ∈ Set.Ioo (-δ₀) 0, ∀ ϑ : S2,
    let q := Φ u v ϑ
    let du_vec := curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => Φ s v ϑ) u
    let dv_vec := curveVelocity (I := 𝓘(ℝ, Vec4)) (fun s => Φ u s ϑ) v
    let ι_tan := mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec4) (fun z => Φ u v z) ϑ
    g.form q (T.field q) du_vec < 0 ∧
    g.form q (T.field q) (dv_vec + ι_tan (b_v u v ϑ)) < 0
  k_charts : ℕ
  e_chart : Fin k_charts → OpenPartialHomeomorph S2 Vec2
  he_atlas : ∀ i : Fin k_charts, e_chart i ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec2) ∞ S2
  he_cover : (⋃ i : Fin k_charts, (e_chart i).source) = Set.univ
  hcorner_regularity : ∀ (i : Fin k_charts) (v₁ u₁ : ℝ) (K_ang : Set Vec2),
    -δ₀ < v₁ → v₁ < 0 → u_min < u₁ → u₁ < u_f →
    IsCompact K_ang → K_ang.Nonempty → K_ang ⊆ (e_chart i).target →
    ∃ (c_0 c_γ C_H : ℝ) (h_corner : ℝ → ℝ),
      0 < c_0 ∧ c_0 ≤ C_H ∧ 0 < c_γ ∧ c_γ ≤ C_H ∧
      ContinuousOn h_corner (Set.Ioo v₁ 0) ∧
      IntegrableOn h_corner (Set.Ioo v₁ 0) volume ∧
      (∀ v ∈ Set.Ioo v₁ 0, 1 ≤ h_corner v) ∧
      (∀ u ∈ Set.Ioo u₁ u_f, ∀ v ∈ Set.Ioo v₁ 0, ∀ y ∈ K_ang,
        let ϑ := (e_chart i).symm y
        let dsymm := mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec2) (e_chart i).symm y
        let bv_c : ℝ → ℝ → Vec2 → Vec2 := fun u' v' y' =>
          mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec2) (e_chart i) ((e_chart i).symm y')
            (b_v u' v' ((e_chart i).symm y'))
        let Ω_c : ℝ → ℝ → Vec2 → ℝ := fun u' v' y' => Ω_sq u' v' ((e_chart i).symm y')
        let γ_c : Fin 2 → Fin 2 → ℝ → ℝ → Vec2 → ℝ := fun (A B : Fin 2) u' v' y' =>
          let dsymm' := mfderiv 𝓘(ℝ, Vec2) 𝓘(ℝ, Vec2) (e_chart i).symm y'
          γ_screen u' v' ((e_chart i).symm y')
            (dsymm' (EuclideanSpace.single A (1 : ℝ)))
            (dsymm' (EuclideanSpace.single B (1 : ℝ)))
        c_0 ≤ Ω_sq u v ϑ ∧ Ω_sq u v ϑ ≤ C_H ∧
        (∀ w : Vec2,
          c_γ * ‖w‖ ^ 2 ≤ γ_screen u v ϑ (dsymm w) (dsymm w) ∧
          γ_screen u v ϑ (dsymm w) (dsymm w) ≤ C_H * ‖w‖ ^ 2) ∧
        ‖bv_c u v y‖ ≤ C_H ∧
        ‖deriv (fun s => bv_c s v y) u‖ ≤ C_H ∧
        ‖fderiv ℝ (fun y' => bv_c u v y') y‖ ≤ C_H ∧
        |deriv (fun s => Ω_c s v y) u| ≤ C_H ∧
        ‖fderiv ℝ (fun y' => Ω_c u v y') y‖ ≤ C_H ∧
        (∀ A B : Fin 2,
          |deriv (fun s => γ_c A B s v y) u| ≤ C_H ∧
          ‖fderiv ℝ (fun y' => γ_c A B u v y') y‖ ≤ C_H) ∧
        |deriv (fun s => Ω_c u s y) v| ≤ h_corner v ∧
        (∀ A B : Fin 2, |deriv (fun s => γ_c A B u s y) v| ≤ h_corner v))

/-- Boundary-chart spatial parameters `x ∈ B(0, r)` whose vertical exit curve `(t, x)` (`t ↑ f(x)`)
approaches the positive-area double-null corner `{u = u_f, v = 0}` of `P`. -/
def positiveAreaCornerExitSet4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (P : PositiveAreaDoubleNullCorner4 g T h_S2) : Set Vec3 :=
  {x ∈ Metric.ball (0 : Vec3) B.r |
    ∃ (t₀ : ℝ) (ϑ_lim : S2) (γ_exit : ℝ → M),
      -B.ε₀ < t₀ ∧ t₀ < B.f x ∧
      (∀ t ∈ Set.Ico t₀ (B.f x),
        γ_exit t ∈ P.collarSet ∧ ι (γ_exit t) = B.c.symm (joinTimeSpatial4 t x)) ∧
      Tendsto (fun t => P.v_coord (γ_exit t))
        (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds 0) ∧
      Tendsto (fun t => P.u_coord (γ_exit t))
        (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds P.u_f) ∧
      Tendsto (fun t => P.ϑ_coord (γ_exit t))
        (nhdsWithin (B.f x) (Set.Iio (B.f x))) (nhds ϑ_lim)}
/-! ### 3. Exterior Timelike Completeness and Multi-Sector Black-Hole Interior Exhaustion -/

/-- An open future set `B_int ⊆ M` (modeling an open black-hole interior region behind an event
horizon): open in `M` and closed under future-directed causal curves (`p ∈ B_int`,
`T.Causal p q ⟹ q ∈ B_int`). -/
def IsOpenFutureSet4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} (T : TimeOrientation g) (B_int : Set M) : Prop :=
  IsOpen B_int ∧ ∀ p ∈ B_int, ∀ q : M, T.Causal p q → q ∈ B_int

/-- Exterior future timelike geodesic completeness outside `B_int ⊆ M`: for the smooth
metric-compatible torsion-free Levi-Civita connection `(D, hreg)` of `g`, every future-directed
timelike initial tangent vector `u` based in `M \ B_int` whose forward maximal geodesic trajectory
never enters `B_int` is defined for all nonnegative affine times `[0, ∞)`. When `B_int = ∅`, this
coincides with global future timelike geodesic completeness (`GeodesicFlow.FutureTimelikeGeodesicallyComplete`). -/
def IsExteriorTimelikeCompleteOutside4
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g) (B_int : Set M) : Prop :=
  ∃ (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _))
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U),
    g.toPseudoRiemannianMetric.Compatible D ∧ D.torsion = 0 ∧
    ∀ u : TangentBundle 𝓘(ℝ, Vec4) M,
      u.1 ∉ B_int →
      T.FutureTimelikeAt u.1 u.2 →
      (∀ t : ℝ, 0 ≤ t → t ∈ GeodesicFlow.geodesicTimeDomain D hreg u →
        GeodesicFlow.maximalGeodesic D hreg u t ∉ B_int) →
      ∀ t : ℝ, 0 ≤ t → t ∈ GeodesicFlow.geodesicTimeDomain D hreg u

/-- Countable multi-sector exhaustion of future-inextendible finite-speed timelike trajectories
inside an open future black-hole interior `B_int ⊆ M` by:
1. anisotropic / vacuum Kasner crushing collars (`AsymptoticallyKasnerCollar4`),
2. sub-ballistic contracting / particle-horizon collars (`SubBallisticContractingCollar4`),
3. symmetry-free positive-area double-null corners (`PositiveAreaDoubleNullCorner4`), and
4. total-`ℓ = 2` spherical spin-`2` Cauchy-horizon collars (`SphericalSpin2CauchyHorizon4`).
This specification is purely intrinsic to `(M, g, T)` and makes no reference to any candidate
extension `(M_ext, g_ext, ι)`. -/
structure MultiSectorBlackHoleInterior4
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2) (B_int : Set M) where
  hB_future : IsOpenFutureSet4 T B_int
  kasner_sector : ℕ → Option (AsymptoticallyKasnerCollar4 g T)
  contract_sector : ℕ → Option (SubBallisticContractingCollar4 g T)
  corner_sector : ℕ → Option (PositiveAreaDoubleNullCorner4 g T h_S2)
  ch_sector : ℕ → Option (SphericalSpin2CauchyHorizon4 g T h_S2)
  hexhaust :
    ∀ (t_a t_f c_speed C_speed : ℝ) (γ_ray : ℝ → M),
      t_a < t_f → 0 < c_speed → c_speed ≤ C_speed →
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ_ray (Set.Ioo t_a t_f) →
      (∀ t ∈ Set.Ioo t_a t_f,
        γ_ray t ∈ B_int ∧
        c_speed ≤ -g.form (γ_ray t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ_ray t)
          (curveVelocity (I := 𝓘(ℝ, Vec4)) γ_ray t) ∧
        -g.form (γ_ray t) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ_ray t)
          (curveVelocity (I := 𝓘(ℝ, Vec4)) γ_ray t) ≤ C_speed ∧
        g.form (γ_ray t) (T.field (γ_ray t))
          (curveVelocity (I := 𝓘(ℝ, Vec4)) γ_ray t) < 0) →
      (∀ q : M, ¬ Tendsto γ_ray (nhdsWithin t_f (Set.Iio t_f)) (nhds q)) →
      (∃ (k : ℕ) (C : AsymptoticallyKasnerCollar4 g T) (x_lim : Vec3) (t₁ : ℝ),
        kasner_sector k = some C ∧ x_lim ∈ C.U_sp ∧ t₁ ∈ Set.Ioo t_a t_f ∧
        (∀ t ∈ Set.Ico t₁ t_f, γ_ray t ∈ C.chart.source) ∧
        Tendsto (fun t => C.chart (γ_ray t))
          (nhdsWithin t_f (Set.Iio t_f)) (nhds (joinTimeSpatial4 0 x_lim))) ∨
      (∃ (k : ℕ) (C : SubBallisticContractingCollar4 g T) (x_lim : Vec3) (t₁ : ℝ),
        contract_sector k = some C ∧ x_lim ∈ C.U_sp ∧ t₁ ∈ Set.Ioo t_a t_f ∧
        (∀ t ∈ Set.Ico t₁ t_f, γ_ray t ∈ C.chart.source) ∧
        Tendsto (fun t => (C.chart (γ_ray t)) 0)
          (nhdsWithin t_f (Set.Iio t_f)) (nhds 0) ∧
        Tendsto (fun t => spatialProj4 (C.chart (γ_ray t)))
          (nhdsWithin t_f (Set.Iio t_f)) (nhds x_lim)) ∨
      (∃ (k : ℕ) (P : PositiveAreaDoubleNullCorner4 g T h_S2) (ϑ_lim : S2) (t₁ : ℝ),
        corner_sector k = some P ∧ t₁ ∈ Set.Ioo t_a t_f ∧
        (∀ t ∈ Set.Ico t₁ t_f, γ_ray t ∈ P.collarSet) ∧
        Tendsto (fun t => P.v_coord (γ_ray t))
          (nhdsWithin t_f (Set.Iio t_f)) (nhds 0) ∧
        Tendsto (fun t => P.u_coord (γ_ray t))
          (nhdsWithin t_f (Set.Iio t_f)) (nhds P.u_f) ∧
        Tendsto (fun t => P.ϑ_coord (γ_ray t))
          (nhdsWithin t_f (Set.Iio t_f)) (nhds ϑ_lim)) ∨
      (∃ (k : ℕ) (H : SphericalSpin2CauchyHorizon4 g T h_S2) (u_lim : ℝ) (ϑ_lim : S2) (t₁ : ℝ),
        ch_sector k = some H ∧ u_lim ∈ Set.Ioo H.u_min H.u_f ∧ t₁ ∈ Set.Ioo t_a t_f ∧
        (∀ t ∈ Set.Ico t₁ t_f, γ_ray t ∈ H.collarSet) ∧
        Tendsto (fun t => H.v_coord (γ_ray t))
          (nhdsWithin t_f (Set.Iio t_f)) (nhds 0) ∧
        Tendsto (fun t => H.u_coord (γ_ray t))
          (nhdsWithin t_f (Set.Iio t_f)) (nhds u_lim) ∧
        Tendsto (fun t => H.ϑ_coord (γ_ray t))
          (nhdsWithin t_f (Set.Iio t_f)) (nhds ϑ_lim))

/-! ### 4. Main Theorem Specification -/

/-- **Main Claim — Symmetry-Free `C⁰ ∩ W^{1,1}_loc` Particle-Horizon Contracting & Corner
Obstructions, Exterior-Complete Boundary Trapping, Global Unconfined Multi-Sector Black-Hole
`C⁰ ∩ W^{1,s}_loc` (`1 < s ≤ ∞`) Inextendibility, and Pure-Vacuum `p = 1` Sharpness**:
1. (*Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`) Particle-Horizon Contracting Obstruction*):
   For every `s ≥ 1`, every 4D smooth time-oriented Lorentzian spacetime `(M, g, T)`, every
   sub-ballistic contracting collar `C : SubBallisticContractingCollar4 g T`, and every proper
   `C⁰ ∩ W^{1,s}_loc` extension `(M_ext, g_ext, ι)`, `volume (subBallisticContractingExitSet4 B C) = 0`
   on every adapted Lipschitz under-graph future boundary chart `B`; and when `(M, g, T)` is
   globally hyperbolic and `IsGlobalSubBallisticContractingSpacetime4 C` holds on `(0, T₀) × ℝ³`,
   `futureBoundary4 g T g_ext ι = ∅`.
2. (*Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`) Positive-Area Double-Null Corner Obstruction*):
   For every `s ≥ 1`, every positive-area double-null corner `P : PositiveAreaDoubleNullCorner4 g T h_S2`,
   and every proper `C⁰ ∩ W^{1,s}_loc` extension `(M_ext, g_ext, ι)`,
   `volume (positiveAreaCornerExitSet4 B P) = 0` on every `B : UnderGraphBoundaryChart4 g T g_ext ι`.
3. (*Exterior-Complete Boundary Trapping & Unconfined Multi-Sector Black-Hole `C⁰ ∩ W^{1,s}_loc`
   (`1 < s ≤ ∞`) Inextendibility*):
   - For every globally hyperbolic 4D spacetime `(M, g, T)`, every open future set `B_int ⊆ M`
     satisfying `IsExteriorTimelikeCompleteOutside4 g T B_int`, and every proper `C⁰` extension
     `(M_ext, g_ext, ι)` with `(futureBoundary4 g T g_ext ι).Nonempty`, there exists
     `B_ug : UnderGraphBoundaryChart4 g T g_ext ι` whose entire open under-graph region maps into
     `ι '' B_int` (in particular, `B_int = ∅` implies `futureBoundary4 g T g_ext ι = ∅`).
   - Whenever `B_int` additionally carries a countable multi-sector interior exhaustion
     `MultiSectorBlackHoleInterior4 g T h_S2 B_int`, for every `s > 1` (including Christodoulou's
     `s = 2`) and every proper `C⁰ ∩ W^{1,s}_loc` extension `(M_ext, g_ext, ι)`,
     `futureBoundary4 g T g_ext ι = ∅`.
4. (*Satisfiability & Exact `p = 1` Pure-Vacuum Particle-Horizon Sharpness*):
   - For every power-law FLRW exponent `p ∈ (0, 1)`, there exists a globally hyperbolic 4D
     spacetime `(M, g, T)` on `(0, 1) × ℝ³` carrying `C : SubBallisticContractingCollar4 g T` with
     `C.a_min τ = τ^p` and `IsGlobalSubBallisticContractingSpacetime4 C`.
   - There exist a globally hyperbolic 4D spacetime `(M, g, T)` over `(S2, h_S2)`, a positive-area
     corner `P : PositiveAreaDoubleNullCorner4 g T h_S2`, and a proper `C⁰ ∩ W^{1,1}_loc` extension
     `(M_ext, g_ext, ι)` with `(futureBoundary4 g T g_ext ι).Nonempty` (while every corner exit set
     has measure zero).
   - At the critical horizon-divergent exponent `p = 1`, there exists a globally hyperbolic **4D
     pure Einstein vacuum (`g.IsVacuum`, `Ric(g) = 0`)** contracting spacetime `(M, g, T)` on
     `(0, 1) × ℝ³` (the algebraic Milne cone `N ≡ 1`, `c_h τ² / (1 + ‖x‖²) ‖ξ‖² ≤ h(τ, x)(ξ, ξ) ≤ τ² ‖ξ‖²`,
     `det h(τ, x) ≤ τ⁶ → 0`, violating only `∫_0^1 τ⁻¹ dτ < ∞`) that admits a proper `C⁰ ∩ W^{1,∞}_loc`
     (`s = ⊤`) Lorentzian extension `(M_ext, g_ext, ι)` with `(futureBoundary4 g T g_ext ι).Nonempty`. -/
def Claim.multisector_black_hole_w1s_inextendibility : Prop :=
  (∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    (C : SubBallisticContractingCollar4 g T)
    (s : ℝ≥0∞), (1 : ℝ≥0∞) ≤ s →
    ∀ (M_ext : Type) [TopologicalSpace M_ext] [T2Space M_ext]
      [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext] [ConnectedSpace M_ext]
      (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
      IsProperC0W1pLocExtension4 s g g_ext ι →
      (∀ B : UnderGraphBoundaryChart4 g T g_ext ι,
        volume (subBallisticContractingExitSet4 B C) = 0) ∧
      (IsGloballyHyperbolicSpacetime4 g T →
        IsGlobalSubBallisticContractingSpacetime4 C →
        futureBoundary4 g T g_ext ι = ∅)) ∧
  (∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    (S2 : Type) [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2)
    (P : PositiveAreaDoubleNullCorner4 g T h_S2)
    (s : ℝ≥0∞), (1 : ℝ≥0∞) ≤ s →
    ∀ (M_ext : Type) [TopologicalSpace M_ext] [T2Space M_ext]
      [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext] [ConnectedSpace M_ext]
      (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
      IsProperC0W1pLocExtension4 s g g_ext ι →
      ∀ B : UnderGraphBoundaryChart4 g T g_ext ι,
        volume (positiveAreaCornerExitSet4 B P) = 0) ∧
  (∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g),
    IsGloballyHyperbolicSpacetime4 g T →
    ∀ (B_int : Set M),
      IsOpenFutureSet4 T B_int →
      IsExteriorTimelikeCompleteOutside4 g T B_int →
      (∀ (M_ext : Type) [TopologicalSpace M_ext] [T2Space M_ext]
        [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext] [ConnectedSpace M_ext]
        (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
        IsProperC0Extension4 g g_ext ι →
        (futureBoundary4 g T g_ext ι).Nonempty →
        ∃ B_ug : UnderGraphBoundaryChart4 g T g_ext ι,
          ∀ x ∈ Metric.ball (0 : Vec3) B_ug.r, ∀ t ∈ Set.Ioo (-B_ug.ε₀) (B_ug.f x),
            B_ug.c.symm (joinTimeSpatial4 t x) ∈ ι '' B_int) ∧
      (∀ (S2 : Type) [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
        [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
        [MeasurableSpace S2] [BorelSpace S2]
        (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2),
        Nonempty (MultiSectorBlackHoleInterior4 g T h_S2 B_int) →
        ∀ (s : ℝ≥0∞), (1 : ℝ≥0∞) < s →
          ∀ (M_ext : Type) [TopologicalSpace M_ext] [T2Space M_ext]
            [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext] [ConnectedSpace M_ext]
            (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
            IsProperC0W1pLocExtension4 s g g_ext ι →
            futureBoundary4 g T g_ext ι = ∅)) ∧
  ((∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (M : Type) (tsM : TopologicalSpace M),
        letI : TopologicalSpace M := tsM
        ∃ (_ : T2Space M) (csM : ChartedSpace Vec4 M),
          letI : ChartedSpace Vec4 M := csM
          ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
            (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
            (C : SubBallisticContractingCollar4 g T),
            IsGloballyHyperbolicSpacetime4 g T ∧
            IsGlobalSubBallisticContractingSpacetime4 C ∧
            (∀ τ ∈ Set.Ioo (0 : ℝ) C.T₀, C.a_min τ = Real.rpow τ p)) ∧
    (∃ (M : Type) (tsM : TopologicalSpace M),
      letI : TopologicalSpace M := tsM
      ∃ (_ : T2Space M) (csM : ChartedSpace Vec4 M),
        letI : ChartedSpace Vec4 M := csM
        ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
          (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
          (S2 : Type) (tsS : TopologicalSpace S2),
          letI : TopologicalSpace S2 := tsS
          ∃ (_ : T2Space S2) (_ : SecondCountableTopology S2)
            (_ : ConnectedSpace S2) (_ : CompactSpace S2)
            (csS : ChartedSpace Vec2 S2),
            letI : ChartedSpace Vec2 S2 := csS
            ∃ (_ : IsManifold 𝓘(ℝ, Vec2) ∞ S2) (msS : MeasurableSpace S2),
              letI : MeasurableSpace S2 := msS
              ∃ (_ : BorelSpace S2)
                (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2)
                (P : PositiveAreaDoubleNullCorner4 g T h_S2)
                (M_ext : Type) (tsE : TopologicalSpace M_ext),
                letI : TopologicalSpace M_ext := tsE
                ∃ (_ : T2Space M_ext) (csE : ChartedSpace Vec4 M_ext),
                  letI : ChartedSpace Vec4 M_ext := csE
                  ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_ext) (_ : ConnectedSpace M_ext)
                    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
                    P.collarSet = Set.univ ∧
                    IsGloballyHyperbolicSpacetime4 g T ∧
                    IsProperC0W1pLocExtension4 (1 : ℝ≥0∞) g g_ext ι ∧
                    (futureBoundary4 g T g_ext ι).Nonempty) ∧
    (∃ (M : Type) (tsM : TopologicalSpace M),
      letI : TopologicalSpace M := tsM
      ∃ (_ : T2Space M) (csM : ChartedSpace Vec4 M),
        letI : ChartedSpace Vec4 M := csM
        ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
          (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
          (c : OpenPartialHomeomorph M Vec4)
          (h_sp : ℝ → Vec3 → Matrix (Fin 3) (Fin 3) ℝ)
          (M_ext : Type) (tsE : TopologicalSpace M_ext),
          letI : TopologicalSpace M_ext := tsE
          ∃ (_ : T2Space M_ext) (csE : ChartedSpace Vec4 M_ext),
            letI : ChartedSpace Vec4 M_ext := csE
            ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_ext) (_ : ConnectedSpace M_ext)
              (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
              g.IsVacuum ∧
              IsGloballyHyperbolicSpacetime4 g T ∧
              c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M ∧
              c.source = Set.univ ∧
              c.target = {y : Vec4 | y 0 ∈ Set.Ioo (0 : ℝ) 1} ∧
              (∀ y ∈ c.target,
                let τ := y 0
                let x := spatialProj4 y
                let q := c.symm y
                let e := fun μ : Fin 4 => AtlasChart.field c (basisVec4 μ) q
                g.form q (e 0) (e 0) = -1 ∧
                (∀ i : Fin 3, g.form q (e 0) (e i.succ) = 0) ∧
                (∀ i j : Fin 3, g.form q (e i.succ) (e j.succ) = h_sp τ x i j) ∧
                g.form q (T.field q) (-e 0) < 0 ∧
                (h_sp τ x).det ≤ τ ^ 6 ∧
                (∀ ξ : Vec3,
                  τ ^ 2 / (1 + ‖x‖ ^ 2) * ‖ξ‖ ^ 2 ≤
                    ∑ i : Fin 3, ∑ j : Fin 3, h_sp τ x i j * ξ i * ξ j ∧
                  ∑ i : Fin 3, ∑ j : Fin 3, h_sp τ x i j * ξ i * ξ j ≤ τ ^ 2 * ‖ξ‖ ^ 2)) ∧
              IsProperC0W1pLocExtension4 (⊤ : ℝ≥0∞) g g_ext ι ∧
              (futureBoundary4 g T g_ext ι).Nonempty))

end TruthMines.Results.MultiSectorBlackHoleInextendibility
