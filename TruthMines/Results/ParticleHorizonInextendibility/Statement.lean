module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import TruthMines.Results.AsymptoticallyKasnerInextendibility.Statement
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.Statement

/-!
# Symmetry-Free `C⁰ ∩ W^{1,1}_loc` Inextendibility of 4D Particle-Horizon / Sub-Ballistic Contracting Singularities

This module specifies `Claim.particle_horizon_w1s_inextendibility`, lowering symmetry-free,
causality-assumption-free inextendibility for four-dimensional particle-horizon / sub-ballistic
contracting singularities from locally Lipschitz regularity `C^{0,1}_loc = W^{1,∞}_loc` down to
`C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`, without monotonicity of `a_min`), paired with power-law spatially
flat FLRW witnesses for all `p ∈ (0, 1)` and a critical `p = 1` four-dimensional pure Einstein
vacuum (`Ric(g) = 0`, hyperbolic `K = -1`) Milne-cone `C^∞`-extendibility witness showing that the
combined reciprocal-scale `L¹` integrability assumptions (`a_min⁻¹ ∈ L¹` and
`(1 + M_sp) / a_min ∈ L¹`) cannot be dropped across the general contracting-collar class.

## Mathematical Contribution and Prior-Art Comparison

1. **Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`) Obstruction for Sub-Ballistic Contracting /
   Particle-Horizon Singularities:**
   Consider four-dimensional contracting collars `g = -N(τ, x)² dτ² + h_{ij}(τ, x) dx^i dx^j` on
   `(0, T₀)_τ × U_sp` (`U_sp ⊆ ℝ³` open) with a finite-time Big Crunch or Big Bang, a particle
   horizon (`∫_0^{T₀} a_min(τ)⁻¹ dτ < ∞`), vanishing transverse two-area factor
   (`ω_area(τ) → 0` as `τ ↓ 0⁺`, `det h(τ, x) ≤ C_h² a_min(τ)² ω_area(τ)²`), and locally integrable
   spatial-derivative envelopes `(1 + M_sp(τ)) / a_min(τ) ∈ L¹(0, T_loc)` (covering both spatially
   flat `K = 0` and hyperbolic `K = -1` power-law FLRW models `a(τ) = τ^p` for every `0 < p < 1`—such
   as stiff scalar field `p = 1/3`, radiation `p = 1/2`, and Oppenheimer–Snyder dust `p = 2/3`—as
   well as inhomogeneous anisotropic non-monotone contracting collars):
   - **Sbierski** (*Duke Math. J.* **171** (2022), Theorem 3.7, p. 13 / `arXiv:2007.12049`; see also
     `arXiv:2312.07443`, §1.2) proved symmetry-free, causality-assumption-free inextendibility only
     at locally Lipschitz regularity `C^{0,1}_loc = W^{1,∞}_loc`.
   - **Graf & van den Beld-Serrano** (`arXiv:2409.13799`, Table 1, p. 8; Corollary 20, p. 11, after
     **Galloway & Ling**, `arXiv:1610.03008`, Corollary 4.2; Corollary 27, p. 18; and p. 19)
     established for future-inextendible four-dimensional spatially flat FLRW models with a
     finite-time Big Bang `a(t) → 0` and `a'(0) ∈ (0, ∞]` the absence of **natural strongly
     spherically symmetric `C⁰`-extensions** and of **natural strongly axisymmetric `C⁰`-extensions
     compatible with the unique natural strongly spherical coordinate transformation `ψ_s`**, while
     noting (p. 19) that general symmetry-free `C⁰`-inextendibility for four-dimensional flat FLRW
     with a finite-time Big Bang remains open (continuous extendibility holds generally only in
     `1 + 1` dimensions; in `1 + 3` dimensions conformal time rescaling causes the conformal factor
     to vanish at the boundary and does not yield a nondegenerate `C⁰` Lorentzian metric).
   - **Pengyu Le** (`arXiv:2508.03263`, Theorems 1.8, 1.10, and 1.14, pp. 5–7, and Remark 1.9, p. 5)
     analyzed volume-distance-ratio asymptotes for power-law FLRW models `a(t) ~ t^α`: for
     `α ∈ (0, 1)` away from critical VDR exponents, Theorems 1.8, 1.10, and 1.14 exclude only
     **strongly causal `C^{0,1}` (locally Lipschitz) extensions** (noting in Remark 1.9 that
     unrestricted `C^{0,1}` inextendibility for `α ∈ (0, 1)` already follows from Sbierski
     `arXiv:2007.12049`), while the `C⁰` locally null-non-accumulating strongly-causal conclusions
     there concern non-particle-horizon regimes (`α > 1`, or hyperbolic `α = 1` with `a₀ ≠ 1` in
     Theorem 1.12). Prior to the present theorem, no `C⁰ ∩ W^{1,s}_loc` (`1 ≤ s < ∞`)
     inextendibility theorem was established for four-dimensional `0 < p < 1` particle-horizon FLRW
     models even under causality assumptions on the extension, and general `C⁰`-inextendibility
     remains open.
   - Combining a universal coordinate Euler–Lagrange / Koszul Grönwall bound on the spatial covariant
     observer momenta `J_i = g(∂_{x^i}, ∂_t)` along vertical boundary-chart rays with four-dimensional
     terminal-band volume collapse (`A(τ) = ∫_0^τ a_min(ξ) dξ ≤ K_vel δ` forcing
     `O(sup_{(0, τ_*]} ω_area(τ) · δ) = o(δ)` intrinsic metric four-volume against `Ω(δ)` boundary-chart
     four-volume in `1 + 3` dimensions, without assuming monotonicity of `a_min`), we prove that for
     **every** `1 ≤ s ≤ ∞` (already at `s = 1`, hence including Christodoulou's `C⁰ ∩ W^{1,2}_loc`)
     and **every** proper `C⁰ ∩ W^{1,s}_loc` extension (imposing no symmetry, strong causality, local
     null-non-accumulation, time-orientability, or field equation on `(M_ext, g_ext)` and covering
     all `p ∈ (0, 1)`), `volume (subBallisticContractingExitSet4 B C) = 0`, and globally hyperbolic
     `(0, T₀) × ℝ³` spacetimes satisfying `IsGlobalSubBallisticContractingSpacetime4 C` have both
     `futureBoundary4 g T g_ext ι = ∅` (Big Crunch orientation `g(T, -∂_τ) < 0`) and
     `pastBoundary4 g T_past g_ext ι = ∅` (Big Bang orientation `g(T_past, ∂_τ) < 0`).

2. **Power-Law FLRW Satisfiability Witnesses and Critical `p = 1` Pure-Vacuum Milne-Cone Boundary
   Witness for the Coupled Reciprocal-Scale `L¹` Integrability Hypotheses:**
   - For every `p ∈ (0, 1)`, the spatially flat power-law FLRW metric
     `-dτ² + τ^{2p} (dx₁² + dx₂² + dx₃²)` on `(0, 1) × ℝ³` is globally hyperbolic and satisfies both
     `SubBallisticContractingCollar4` and `IsGlobalSubBallisticContractingSpacetime4`.
   - Note that in `SubBallisticContractingCollar4`, because `M_sp(τ) ≥ 0`, the local envelope
     integrability `(1 + M_sp(τ)) / a_min(τ) ∈ L¹(0, T_loc)` already implies local reciprocal-scale
     integrability `a_min(τ)⁻¹ ∈ L¹(0, T_loc)` near `τ = 0` (and reduces to it whenever `M_sp` is
     uniformly bounded in `τ`, as holds for every warped product `g = -dτ² + a(τ)² h̄(x)`). At the
     critical exponent `p = 1` (`a_min(τ) = τ`), `∫_0^1 τ⁻¹ dτ = ∞`, so both `ha_particle_horizon`
     and `(1 + M_sp) / a_min ∈ L¹(0, T_loc)` fail simultaneously.
   - At `p = 1`, spatially flat `K = 0` FLRW with linear scale factor `a(t) ~ |t|` admits no
     **`C⁰` locally null-non-accumulating strongly-causal extension** (**Le**, `arXiv:2507.23097`,
     Theorem 1.10, p. 5; whereas **Ling**, `arXiv:2404.08257`, Theorem 1.1, p. 2 addresses
     past-eternal `t → -∞` models, and unrestricted symmetry-free `C⁰`-inextendibility for
     finite-time flat `p = 1` remains open). However, our sufficient collar class also encompasses
     negatively curved (`K = -1`) and inhomogeneous metrics satisfying quadratic-radial coercivity
     `c_glob a_min(τ)² / (1 + ‖x‖²) ‖ξ‖² ≤ h(τ, x)(ξ, ξ)`. Changing spatial curvature to hyperbolic
     `K = -1` yields the closed-form four-dimensional pure Einstein vacuum (`g.IsVacuum`,
     `Ric(g) = 0`) Milne cone `g = -dτ² + τ² (δ_{ij} - x_i x_j / (1 + ‖x‖²)) dx^i dx^j` on
     `(0, 1) × ℝ³` (**Galloway & Ling**, `arXiv:1610.03008`; **Sbierski**, `arXiv:2312.07443`, §1.2),
     for which we formally verify `¬ IntegrableOn (fun τ => τ⁻¹) (Ioo 0 1)` alongside `N_lapse = 1`,
     `det h(τ, x) ≤ τ⁶` (`ω_area(τ) = τ² → 0`), `τ`-uniformly bounded local spatial-derivative ratios
     `M₀`, and global quadratic-radial coercivity, together with a proper smooth (`s = ⊤`) isometric
     embedding into 4D Minkowski space `(Vec4, η)` with `(0 : Vec4) ∈ futureBoundary4 g T η_ext ι`.
     This demonstrates that the combined reciprocal-scale / `(1 + M_sp) / a_min` `L¹` integrability
     hypotheses cannot be dropped across the general contracting-collar class (without asserting
     necessity of the particle-horizon condition for every fixed spatial geometry such as flat
     `K = 0`, `p = 1`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology BigOperators NNReal ENNReal

namespace TruthMines.Results.ParticleHorizonInextendibility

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

/-! ### 2. Main Theorem Specification -/

/-- **Main Claim — Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`) Inextendibility of 4D
Particle-Horizon / Sub-Ballistic Contracting Singularities, Power-Law FLRW Witnesses, and Critical
`p = 1` Pure-Vacuum Milne-Cone Boundary Witness**:
1. (*Symmetry-Free `C⁰ ∩ W^{1,1}_loc` (`1 ≤ s ≤ ∞`) Particle-Horizon Contracting Obstruction, Both
   Future Big Crunch and Time-Dual Past Big Bang*):
   For every `s ≥ 1`, every 4D smooth time-oriented Lorentzian spacetime `(M, g, T)`, every
   sub-ballistic contracting collar `C : SubBallisticContractingCollar4 g T`, and every proper
   `C⁰ ∩ W^{1,s}_loc` extension `(M_ext, g_ext, ι)` (imposing no symmetry, strong causality, local
   null-non-accumulation, time-orientability, or field equation on `(M_ext, g_ext)`),
   `volume (subBallisticContractingExitSet4 B C) = 0` on every adapted Lipschitz under-graph future
   boundary chart `B`; and when `(M, g, T)` is globally hyperbolic and
   `IsGlobalSubBallisticContractingSpacetime4 C` holds on `(0, T₀) × ℝ³`, both
   `futureBoundary4 g T g_ext ι = ∅` (Big Crunch orientation `g(T, -∂_τ) < 0`) and
   `pastBoundary4 g T_past g_ext ι = ∅` for every Big Bang orientation `T_past`
   (`g(T_past, ∂_τ) < 0`).
2. (*Power-Law Spatially Flat FLRW Witnesses for Every `p ∈ (0, 1)`*):
   Explicit globally hyperbolic 4D spacetime on `(0, 1) × ℝ³` with `C.T₀ = 1`,
   `C.N_lapse τ x = 1`, `C.h_sp τ x = Matrix.diagonal (fun _ => (Real.rpow τ p) ^ 2)`,
   `C.a_min τ = Real.rpow τ p`, `C.ω_area τ = (Real.rpow τ p) ^ 2`, and
   `IsGlobalSubBallisticContractingSpacetime4 C`.
3. (*Critical `p = 1` Closed-Form 4D Pure Einstein Vacuum `Ric(g) = 0` Milne-Cone Boundary Witness
   Outside the Coupled Reciprocal-Scale `L¹` Integrability Assumptions*):
   Globally hyperbolic 4D pure-vacuum (`g.IsVacuum`, hyperbolic `K = -1`, `a_min(τ) = τ` with
   `¬ IntegrableOn (fun τ => τ⁻¹) (Set.Ioo 0 1) volume`) spacetime on `(0, 1) × ℝ³` with exact
   spatial metric
   `h_sp τ x i j = τ ^ 2 * ((if i = j then (1 : ℝ) else 0) - x i * x j / (1 + ‖x‖ ^ 2))`
   satisfying `N_lapse = 1`, `det h_sp(τ, x) ≤ τ ^ 6`, `τ`-uniformly bounded local spatial-derivative
   ratios `M₀`, and global quadratic-radial coercivity
   `τ ^ 2 / (1 + ‖x‖ ^ 2) * ‖ξ‖ ^ 2 ≤ h_sp(τ, x)(ξ, ξ) ≤ τ ^ 2 * ‖ξ‖ ^ 2`, yet admitting a proper
   smooth (`s = ⊤`) isometric embedding into 4D Minkowski space `(Vec4, η)` with
   `(0 : Vec4) ∈ futureBoundary4 g T η_ext ι`. -/
def Claim.particle_horizon_w1s_inextendibility : Prop :=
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
  (∀ p ∈ Set.Ioo (0 : ℝ) 1,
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
        ¬ IntegrableOn (fun τ : ℝ => τ⁻¹) (Set.Ioo (0 : ℝ) 1) volume ∧
        c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M ∧
        c.source = Set.univ ∧
        c.target = {y : Vec4 | y 0 ∈ Set.Ioo (0 : ℝ) 1} ∧
        (∀ τ : ℝ, ∀ x : Vec3, ∀ i j : Fin 3,
          h_sp τ x i j =
            τ ^ 2 * ((if i = j then (1 : ℝ) else 0) - x i * x j / (1 + ‖x‖ ^ 2))) ∧
        (∀ x_star : Vec3,
          ∃ (c_h C_h M₀ : ℝ),
            0 < c_h ∧ c_h ≤ C_h ∧ 0 ≤ M₀ ∧
            ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Metric.ball x_star 1,
              (∀ ξ : Vec3,
                c_h * τ ^ 2 * ‖ξ‖ ^ 2 ≤
                  ∑ i : Fin 3, ∑ j : Fin 3, h_sp τ x i j * ξ i * ξ j) ∧
              (∀ i : Fin 3, h_sp τ x i i ≤ C_h) ∧
              (∀ k : Fin 3, ∀ ξ : Vec3,
                |∑ i : Fin 3, ∑ j : Fin 3,
                  fderiv ℝ (fun y => h_sp τ y i j) x (EuclideanSpace.single k (1 : ℝ)) *
                    ξ i * ξ j| ≤
                  M₀ * (∑ i : Fin 3, ∑ j : Fin 3, h_sp τ x i j * ξ i * ξ j))) ∧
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
        (0 : Vec4) ∈ futureBoundary4 g T g_ext ι)

end TruthMines.Results.ParticleHorizonInextendibility
