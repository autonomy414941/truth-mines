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
# Symmetry-Free `C⁰ ∩ W^{1,1}_loc` Particle-Horizon Contracting Inextendibility, with Supporting Two-Sided `L¹` Corner and Conditional Multi-Sector Black-Hole Globalization

This module specifies `Claim.multisector_black_hole_w1s_inextendibility`. Its **primary standalone
mathematical contribution** is **Part 1** (paired with Witnesses 4a and 4c): lowering symmetry-free
inextendibility for four-dimensional particle-horizon / sub-ballistic contracting singularities from
locally Lipschitz regularity `C^{0,1}_loc` down to `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`, without
monotonicity of `a_min`), together with its sharp critical `p = 1` four-dimensional pure Einstein
vacuum (`Ric(g) = 0`) Milne-cone `C^∞` extendibility threshold. **Parts 2 and 3** (paired with
Witnesses 4b-i and 4b-ii) provide **supporting globalization components and a conditional
multi-sector synthesis** toward the four-dimensional Strong Cosmic Censorship Conjecture in
`C⁰ ∩ W^{1,2}_loc` (**Christodoulou**, *The Formation of Black Holes in General Relativity*, EMS
Monographs, 2009, Prologue pp. 7–11; **Dafermos & Luk**, `arXiv:1710.01722`, Conjecture 3, p. 21),
building directly on **Y. Li** (`hexagon:2612.01346v1`, `hexagon:2612.01235v1`,
`hexagon:2612.02652v1`, Dec 2026) and **Galloway, Ling & Sbierski** (`arXiv:1704.00353`) while
explicitly excluding zero-area transition corners (`γ_screen → 0`, **Van de Moortel**,
`arXiv:2510.07431v2`, p. 8):

1. **Primary Standalone Result — Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`) Obstruction for
   Sub-Ballistic Contracting / Particle-Horizon Singularities (Advancing Sbierski `arXiv:2007.12049`
   Theorem 3.7 and Graf & van den Beld-Serrano `arXiv:2409.13799` Table 1 from `C^{0,1}_loc` down to
   `C⁰ ∩ W^{1,1}_loc`):**
   For four-dimensional contracting singularities with a finite-time Big Crunch or Big Bang and a
   particle horizon (`∫_0^{T₀} a_min(τ)⁻¹ dτ < ∞`, transverse two-area `ω_area(τ) → 0` as `τ ↓ 0⁺`),
   including spatially flat (`K = 0`) and hyperbolic (`K = -1`) FLRW spacetimes with scale factor
   `a(τ) = τ^p` (`0 < p < 1`, covering scalar-field `p = 1/3`, radiation `p = 1/2`, and
   Oppenheimer–Snyder dust `p = 2/3`) as well as inhomogeneous anisotropic contracting collars with
   uniformly integrable `(1 + M_sp(τ)) / a_min(τ)` envelopes, prior symmetry-free inextendibility
   results in the literature reached only locally Lipschitz regularity `C^{0,1}_loc = W^{1,∞}_loc`
   (**Sbierski**, *Duke Math. J.* **171** (2022), Theorem 3.7, p. 13 / `arXiv:2007.12049`; see
   **Graf & van den Beld-Serrano**, `arXiv:2409.13799`, Table 1 p. 8, where lower-regularity `C⁰`
   results require strongly spherically symmetric or strongly axisymmetric candidate extensions;
   pure symmetry-free `C⁰` inextendibility without `W^{1,1}_loc` remains open, and decelerating
   `0 < p ≤ 1` particle-horizon models are `C⁰`-extendible across `τ = 0`).
   Combining an Euler–Lagrange / Koszul Grönwall bound on the spatial covariant observer momenta
   `J_i = g(∂_{x^i}, ∂_t)` along vertical boundary-chart rays with four-dimensional terminal-band
   volume collapse (`A(τ) = ∫_0^τ a_min(ξ) dξ ≤ K_vel ε` forcing `o(ε)` metric four-volume against
   `Ω(ε)` chart four-volume in `1 + 3` dimensions, without assuming monotonicity of `a_min`), we
   prove that for **every** `1 ≤ s ≤ ∞` (already at `s = 1`, hence in Christodoulou's
   `C⁰ ∩ W^{1,2}_loc`) and **every** proper `C⁰ ∩ W^{1,s}_loc` extension (imposing no symmetry,
   time-orientability, or field equation on `(M_ext, g_ext)` and no spatial compactness),
   `volume (subBallisticContractingExitSet4 B C) = 0`, and globally hyperbolic `(0, T₀) × ℝ³`
   spacetimes satisfy both `futureBoundary4 g T g_ext ι = ∅` under Big Crunch orientation
   `g(T, -∂_τ) < 0` and `pastBoundary4 g T_past g_ext ι = ∅` under Big Bang orientation
   `g(T_past, ∂_τ) < 0`.

2. **Supporting Globalization Component — Two-Sided `L¹`-Singular Symmetry-Free Positive-Area
   Double-Null Corner Obstruction (`PositiveAreaDoubleNullCorner4`):**
   Adapts the symmetry-free `W^{1,1}_loc` vertical-ray momentum method and one-shift double-null
   corner ray-exclusion mechanism of **Y. Li** (`hexagon:2612.01346v1`, §2, Lemmas 2.1–2.2, p. 4,
   which assumed `L^∞`-bounded opposite-strip longitudinal derivatives with controlled `∂_v b_v` or
   `SO(3)` Killing angular momenta, and `hexagon:2612.01235v1`, Lemma 2.11 in spherical symmetry) to
   **two-sided `L¹`-singular** curved incoming-shift positive-area corners over any compact smooth
   2-manifold `S2` (`g = -2 Ω² (du ⊗ dv + dv ⊗ du) + γ_{AB} (dϑ^A - b_v^A dv) ⊗ (dϑ^B - b_v^B dv)`
   approaching `(u, v) → (u_f⁻, 0⁻)` with singular integrable envelopes `h_u ∈ L¹(u₁, u_f)` on
   `|∂_u Ω²|, |∂_u γ_{AB}|` and `h_corner ∈ L¹(v₁, 0)` on `|∂_v Ω²|, |∂_v γ_{AB}|`, without upper
   bounds on `∂_v b_v`), proving `volume (positiveAreaCornerExitSet4 B P) = 0` under
   `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`).

3. **Supporting Globalization Component & Conditional Multi-Sector Synthesis — Exterior
   Timelike-Completeness Boundary Trapping and Conditional Black-Hole `C⁰ ∩ W^{1,s}_loc`
   (`1 < s ≤ ∞`) Assembly:**
   - Adapting the `C⁰` boundary-geodesic trapping and exterior-completeness localization strategy of
     **Galloway, Ling & Sbierski** (*Commun. Math. Phys.* **359** (2018), 937–949 /
     `arXiv:1704.00353`, Theorems 1, 3.3 & 3.6, pp. 9–14), **Sbierski** (`arXiv:2007.12049`,
     Proposition 2.11, p. 10), and **Y. Li** (`hexagon:2612.01235v1`, Proposition 5.3 & §6, p. 19;
     `hexagon:2612.02652v1`, Theorem 9.2) to any globally hyperbolic 4D spacetime `(M, g, T)`
     carrying an open future interior `B_int ⊆ M` whose complement `M \ B_int` is future timelike
     geodesically complete for trajectories not entering `B_int`
     (`IsExteriorTimelikeCompleteOutside4 g T B_int`), every nonempty `futureBoundary4 g T g_ext ι`
     produces an adapted Lipschitz `UnderGraphBoundaryChart4 g T g_ext ι` whose entire open
     under-graph maps into `ι '' B_int` (recovering Galloway–Ling–Sbierski's global
     `C⁰`-inextendibility theorem when `B_int = ∅`).
   - **Conditional synthesis (excluding zero-area transition corners):** Conditionally on an
     assumed countable interior collar exhaustion (`MultiSectorBlackHoleInterior4`) of finite-speed
     future-inextendible timelike rays in `B_int` across `AsymptoticallyKasnerCollar4`,
     `SubBallisticContractingCollar4`, `PositiveAreaDoubleNullCorner4`, and
     `SphericalSpin2CauchyHorizon4` (**Luk & Sbierski**, `arXiv:2604.04877v1`), countable
     measure-zero union yields `futureBoundary4 g T g_ext ι = ∅` for all `1 < s ≤ ∞` without
     connected-component confinement. Zero-area transition corners (`γ_screen → 0` or Kasner
     exponents degenerating toward `(1, 0, 0)` where spacelike and null boundary sectors meet, as
     highlighted in **Van de Moortel**, `arXiv:2510.07431v2`, p. 8 and `arXiv:2501.13180v2`, §7.1)
     and symmetry-free rotating vacuum Cauchy horizons lie outside `PositiveAreaDoubleNullCorner4`
     / `SphericalSpin2CauchyHorizon4` and remain open.

4. **Concrete Satisfiability and Exact `p = 1` 4D Pure-Vacuum (`Ric(g) = 0`) Milne Sharpness Witnesses:**
   - Explicit power-law spatially flat FLRW metrics `-dτ² + τ^{2p} (dx₁² + dx₂² + dx₃²)` on
     `(0, 1) × ℝ³` inhabiting `SubBallisticContractingCollar4` and
     `IsGlobalSubBallisticContractingSpacetime4` for every `p ∈ (0, 1)`.
   - Both (i) a genuinely two-sided `L¹`-singular (`∂_u Ω² → -∞`, `∂_v Ω² → -∞`) nonzero-shift
     (`b_v ≠ 0`) `PositiveAreaDoubleNullCorner4` witness admitting a proper `C⁰ ∩ W^{1,1}_loc`
     extension whose corner boundary point `(u_f, 0, ϑ_0)` lies in `futureBoundary4` (while every
     corner exit set has measure zero), and (ii) a nontrivial exterior-complete open-future-split
     globally hyperbolic spacetime (`∅ ≠ B_int ≠ Set.univ`) simultaneously inhabiting
     `IsExteriorTimelikeCompleteOutside4` and `MultiSectorBlackHoleInterior4`.
   - Exact critical-exponent (`p = 1`, where `a_min(τ)⁻¹ = τ⁻¹ ∉ L¹(0, 1)` fails the particle-horizon
     integrability threshold even with bounded spatial derivative ratio `M_sp`) sharpness: on
     `(0, 1) × ℝ³`, the closed-form 4D pure Einstein vacuum (`g.IsVacuum`, `Ric(g) = 0`) Milne cone
     `g = -dτ² + τ² (δ_{ij} - x_i x_j / (1 + ‖x‖²)) dx^i dx^j` is globally hyperbolic with
     `a_min(τ) = τ → 0` and `det h(τ, x) ≤ τ⁶ → 0`, yet embeds smoothly and isometrically (`s = ⊤`)
     into 4D Minkowski space `(Vec4, η)` with `(0 : Vec4) ∈ futureBoundary4 g T η_ext Ψ`.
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

/-! ### 2. Two-Sided `L¹`-Singular Symmetry-Free Positive-Area Double-Null Corners -/

/-- Symmetry-free four-dimensional incoming-shift double-null corner collar
`g = -2 Ω² (du ⊗ dv + dv ⊗ du) + γ_{AB} (dϑ^A - b_v^A dv) ⊗ (dϑ^B - b_v^B dv)` on
`(u_min, u_f) × (-δ₀, 0) × S2` over any compact connected smooth 2-manifold `S2`, whose metric
nondegeneracy, angular/shift regularity, and **two-sided** integrable lapse/screen-derivative
envelopes `h_u ∈ L¹(u₁, u_f)` and `h_corner ∈ L¹(v₁, 0)` hold up to the corner
`(u, v) → (u_f⁻, 0⁻)` (requiring no `SO(3)` symmetries and allowing two-sided weak-null
singularities at both `{u = u_f}` and `{v = 0}`). -/
structure PositiveAreaDoubleNullCorner4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    (S2 : Type*) [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2] where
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
    ∃ (c_0 c_γ C_H : ℝ) (h_u h_corner : ℝ → ℝ),
      0 < c_0 ∧ c_0 ≤ C_H ∧ 0 < c_γ ∧ c_γ ≤ C_H ∧
      ContinuousOn h_u (Set.Ioo u₁ u_f) ∧
      IntegrableOn h_u (Set.Ioo u₁ u_f) volume ∧
      (∀ u ∈ Set.Ioo u₁ u_f, 1 ≤ h_u u) ∧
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
        |deriv (fun s => Ω_c s v y) u| ≤ h_u u ∧
        ‖fderiv ℝ (fun y' => Ω_c u v y') y‖ ≤ C_H ∧
        (∀ A B : Fin 2,
          |deriv (fun s => γ_c A B s v y) u| ≤ h_u u ∧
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
    (B : UnderGraphBoundaryChart4 g T g_ext ι)
    (P : PositiveAreaDoubleNullCorner4 g T S2) : Set Vec3 :=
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

/-- Conditional countable multi-sector exhaustion of future-inextendible finite-speed timelike
trajectories inside an open future black-hole interior `B_int ⊆ M` by:
1. anisotropic / vacuum Kasner crushing collars (`AsymptoticallyKasnerCollar4`),
2. sub-ballistic contracting / particle-horizon collars (`SubBallisticContractingCollar4`),
3. two-sided `L¹`-singular symmetry-free positive-area double-null corners
   (`PositiveAreaDoubleNullCorner4`), and
4. total-`ℓ = 2` spherical spin-`2` Cauchy-horizon collars (`SphericalSpin2CauchyHorizon4`).
This conditional exhaustion hypothesis is purely intrinsic to `(M, g, T)` (making no reference to
any candidate extension `(M_ext, g_ext, ι)`), while excluding zero-area transition corners where
`γ_screen → 0`. -/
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
  corner_sector : ℕ → Option (PositiveAreaDoubleNullCorner4 g T S2)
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
      (∃ (k : ℕ) (P : PositiveAreaDoubleNullCorner4 g T S2) (ϑ_lim : S2) (t₁ : ℝ),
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

/-- **Main Claim — Symmetry-Free `C⁰ ∩ W^{1,1}_loc` Particle-Horizon Contracting Inextendibility
(Primary Standalone Result), with Supporting Two-Sided `L¹` Corner Obstruction, Exterior-Complete
Boundary Trapping, Conditional Multi-Sector Black-Hole `C⁰ ∩ W^{1,s}_loc` (`1 < s ≤ ∞`) Assembly,
and Pure-Vacuum `p = 1` Milne Sharpness**:
1. (*Primary Standalone Result — Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`) Particle-Horizon
   Contracting Obstruction, Both Future Big Crunch and Time-Dual Past Big Bang*):
   For every `s ≥ 1`, every 4D smooth time-oriented Lorentzian spacetime `(M, g, T)`, every
   sub-ballistic contracting collar `C : SubBallisticContractingCollar4 g T`, and every proper
   `C⁰ ∩ W^{1,s}_loc` extension `(M_ext, g_ext, ι)`, `volume (subBallisticContractingExitSet4 B C) = 0`
   on every adapted Lipschitz under-graph future boundary chart `B`; and when `(M, g, T)` is
   globally hyperbolic and `IsGlobalSubBallisticContractingSpacetime4 C` holds on `(0, T₀) × ℝ³`,
   both `futureBoundary4 g T g_ext ι = ∅` (Big Crunch orientation `g(T, -∂_τ) < 0`) and
   `pastBoundary4 g T_past g_ext ι = ∅` for every Big Bang orientation `T_past`
   (`g(T_past, ∂_τ) < 0`).
2. (*Supporting Globalization Component — Two-Sided `L¹`-Singular Symmetry-Free `C⁰ ∩ W^{1,1}_loc`
   (`1 ≤ s ≤ ∞`) Positive-Area Double-Null Corner Obstruction, adapting Y. Li `hexagon:2612.01346v1`
   §2 and `hexagon:2612.01235v1` Lemma 2.11*):
   For every `s ≥ 1`, every compact connected smooth 2-manifold `S2`, every positive-area
   double-null corner `P : PositiveAreaDoubleNullCorner4 g T S2`, and every proper
   `C⁰ ∩ W^{1,s}_loc` extension `(M_ext, g_ext, ι)`, `volume (positiveAreaCornerExitSet4 B P) = 0`
   on every `B : UnderGraphBoundaryChart4 g T g_ext ι`.
3. (*Supporting Globalization Component & Conditional Multi-Sector Synthesis — Exterior-Complete
   Boundary Trapping & Conditional Black-Hole `C⁰ ∩ W^{1,s}_loc` (`1 < s ≤ ∞`) Assembly, adapting
   Galloway–Ling–Sbierski `arXiv:1704.00353` Theorems 1 & 3.3 and Y. Li `hexagon:2612.01235v1`
   Prop. 5.3 / §6 & `hexagon:2612.02652v1` Theorem 9.2, excluding zero-area transition corners*):
   - For every globally hyperbolic 4D spacetime `(M, g, T)`, every open future set `B_int ⊆ M`
     satisfying `IsExteriorTimelikeCompleteOutside4 g T B_int`, and every proper `C⁰` extension
     `(M_ext, g_ext, ι)` with `(futureBoundary4 g T g_ext ι).Nonempty`, there exists
     `B_ug : UnderGraphBoundaryChart4 g T g_ext ι` whose entire open under-graph region maps into
     `ι '' B_int` (in particular, `B_int = ∅` implies `futureBoundary4 g T g_ext ι = ∅`).
   - Whenever `B_int` additionally carries a conditional countable multi-sector interior exhaustion
     `MultiSectorBlackHoleInterior4 g T h_S2 B_int`, for every `s > 1` (including Christodoulou's
     `s = 2`) and every proper `C⁰ ∩ W^{1,s}_loc` extension `(M_ext, g_ext, ι)`,
     `futureBoundary4 g T g_ext ι = ∅`.
4. (*Concrete Satisfiability & Exact `p = 1` Pure-Vacuum Milne-Cone Sharpness Witnesses*):
   - (*Power-Law Spatially Flat FLRW for every `p ∈ (0, 1)`*): Explicit globally hyperbolic 4D
     spacetime on `(0, 1) × ℝ³` with `C.T₀ = 1`, `C.N_lapse τ x = 1`,
     `C.h_sp τ x = Matrix.diagonal (fun _ => (Real.rpow τ p) ^ 2)`, `C.a_min τ = Real.rpow τ p`,
     `C.ω_area τ = (Real.rpow τ p) ^ 2`, and `IsGlobalSubBallisticContractingSpacetime4 C`.
   - (*Singular Nonzero-Shift Two-Sided Corner Witness & Nontrivial Exterior-Complete Open-Future
     Multi-Sector Witness*):
     (i) A globally hyperbolic 4D spacetime `(M, g, T)` carrying `P : PositiveAreaDoubleNullCorner4 g T S2`
     with `P.collarSet = Set.univ`, genuinely nonzero incoming shift `P.b_v u v ϑ ≠ 0`, two-sided
     unbounded corner lapse derivatives `∂_u Ω² → -∞` (`u ↑ u_f⁻`) and `∂_v Ω² → -∞` (`v ↑ 0⁻`),
     and a proper `C⁰ ∩ W^{1,1}_loc` extension `(M_ext, g_ext, ι)` admitting a genuine corner
     boundary point `p_corner ∈ futureBoundary4 g T g_ext ι` approached along `(u, v) → (P.u_f, 0)`;
     and (ii) a globally hyperbolic 4D spacetime with a nontrivial open future set
     `∅ ≠ B_int ≠ Set.univ` satisfying both `IsExteriorTimelikeCompleteOutside4 g T B_int` and
     `Nonempty (MultiSectorBlackHoleInterior4 g T h_S2 B_int)`.
   - (*Critical `p = 1` Closed-Form 4D Pure Einstein Vacuum `Ric(g) = 0` Milne Cone into 4D
     Minkowski Space*): Globally hyperbolic 4D pure-vacuum (`g.IsVacuum`) spacetime on
     `(0, 1) × ℝ³` with exact spatial metric
     `h_sp τ x i j = τ ^ 2 * ((if i = j then (1 : ℝ) else 0) - x i * x j / (1 + ‖x‖ ^ 2))`
     admitting a proper smooth (`s = ⊤`) isometric embedding into 4D Minkowski space `(Vec4, η)`
     with `(0 : Vec4) ∈ futureBoundary4 g T η_ext ι`. -/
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
        futureBoundary4 g T g_ext ι = ∅ ∧
        ∀ T_past : TimeOrientation g,
          (∀ y ∈ C.chart.target,
            let q := C.chart.symm y
            g.form q (T_past.field q) (AtlasChart.field C.chart (basisVec4 0) q) < 0) →
          pastBoundary4 g T_past g_ext ι = ∅)) ∧
  (∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    (S2 : Type) [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    (P : PositiveAreaDoubleNullCorner4 g T S2)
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
            C.T₀ = 1 ∧
            (∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Vec3,
              C.N_lapse τ x = 1 ∧
              C.h_sp τ x = Matrix.diagonal (fun _ : Fin 3 => (Real.rpow τ p) ^ 2) ∧
              C.a_min τ = Real.rpow τ p ∧
              C.ω_area τ = (Real.rpow τ p) ^ 2)) ∧
    ((∃ (M : Type) (tsM : TopologicalSpace M),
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
                  (P : PositiveAreaDoubleNullCorner4 g T S2)
                  (ϑ₀ : S2)
                  (M_ext : Type) (tsE : TopologicalSpace M_ext),
                  letI : TopologicalSpace M_ext := tsE
                  ∃ (_ : T2Space M_ext) (csE : ChartedSpace Vec4 M_ext),
                    letI : ChartedSpace Vec4 M_ext := csE
                    ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_ext) (_ : ConnectedSpace M_ext)
                      (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext)
                      (p_corner : M_ext) (γ_c : ℝ → M),
                      P.collarSet = Set.univ ∧
                      IsGloballyHyperbolicSpacetime4 g T ∧
                      (∃ u ∈ Set.Ioo P.u_min P.u_f, ∃ v ∈ Set.Ioo (-P.δ₀) 0, ∃ ϑ : S2,
                        P.b_v u v ϑ ≠ 0) ∧
                      Tendsto (fun u => deriv (fun s => P.Ω_sq s (-P.δ₀ / 2) ϑ₀) u)
                        (nhdsWithin P.u_f (Set.Iio P.u_f)) atBot ∧
                      Tendsto (fun v => deriv (fun s => P.Ω_sq ((P.u_min + P.u_f) / 2) s ϑ₀) v)
                        (nhdsWithin 0 (Set.Iio 0)) atBot ∧
                      IsProperC0W1pLocExtension4 (1 : ℝ≥0∞) g g_ext ι ∧
                      p_corner ∈ futureBoundary4 g T g_ext ι ∧
                      (∀ s ∈ Set.Ico (0 : ℝ) 1, γ_c s ∈ P.collarSet) ∧
                      Tendsto (ι ∘ γ_c) (nhdsWithin 1 (Set.Iio 1)) (nhds p_corner) ∧
                      Tendsto (P.u_coord ∘ γ_c) (nhdsWithin 1 (Set.Iio 1)) (nhds P.u_f) ∧
                      Tendsto (P.v_coord ∘ γ_c) (nhdsWithin 1 (Set.Iio 1)) (nhds 0)) ∧
      (∃ (M : Type) (tsM : TopologicalSpace M),
        letI : TopologicalSpace M := tsM
        ∃ (_ : T2Space M) (csM : ChartedSpace Vec4 M),
          letI : ChartedSpace Vec4 M := csM
          ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
            (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
            (B_int : Set M)
            (S2 : Type) (tsS : TopologicalSpace S2),
            letI : TopologicalSpace S2 := tsS
            ∃ (_ : T2Space S2) (_ : SecondCountableTopology S2)
              (_ : ConnectedSpace S2) (_ : CompactSpace S2)
              (csS : ChartedSpace Vec2 S2),
              letI : ChartedSpace Vec2 S2 := csS
              ∃ (_ : IsManifold 𝓘(ℝ, Vec2) ∞ S2) (msS : MeasurableSpace S2),
                letI : MeasurableSpace S2 := msS
                ∃ (_ : BorelSpace S2)
                  (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2),
                  B_int.Nonempty ∧
                  B_int ≠ Set.univ ∧
                  IsGloballyHyperbolicSpacetime4 g T ∧
                  IsOpenFutureSet4 T B_int ∧
                  IsExteriorTimelikeCompleteOutside4 g T B_int ∧
                  Nonempty (MultiSectorBlackHoleInterior4 g T h_S2 B_int))) ∧
    (∃ (M : Type) (tsM : TopologicalSpace M),
      letI : TopologicalSpace M := tsM
      ∃ (_ : T2Space M) (csM : ChartedSpace Vec4 M),
        letI : ChartedSpace Vec4 M := csM
        ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
          (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
          (c : OpenPartialHomeomorph M Vec4)
          (h_sp : ℝ → Vec3 → Matrix (Fin 3) (Fin 3) ℝ)
          (g_ext : ContinuousLorentzianMetric4 Vec4) (ι : M → Vec4),
          g.IsVacuum ∧
          IsGloballyHyperbolicSpacetime4 g T ∧
          c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M ∧
          c.source = Set.univ ∧
          c.target = {y : Vec4 | y 0 ∈ Set.Ioo (0 : ℝ) 1} ∧
          (∀ τ : ℝ, ∀ x : Vec3, ∀ i j : Fin 3,
            h_sp τ x i j =
              τ ^ 2 * ((if i = j then (1 : ℝ) else 0) - x i * x j / (1 + ‖x‖ ^ 2))) ∧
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
          (∀ y : Vec4, ∀ μ ν : Fin 4,
            cMetricInChart4 g_ext (OpenPartialHomeomorph.refl Vec4) y μ ν =
              if μ = 0 ∧ ν = 0 then (-1 : ℝ) else if μ = ν then 1 else 0) ∧
          IsProperC0W1pLocExtension4 (⊤ : ℝ≥0∞) g g_ext ι ∧
          (0 : Vec4) ∈ futureBoundary4 g T g_ext ι))

end TruthMines.Results.MultiSectorBlackHoleInextendibility
