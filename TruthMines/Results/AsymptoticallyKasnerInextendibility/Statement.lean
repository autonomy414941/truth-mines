module

public import TruthMines.Core.Geometry.Lorentzian.CauchySurface
public import TruthMines.Core.Geometry.Lorentzian.ChartFrame
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Local and Global Future `C⁰`-Inextendibility of Inhomogeneous Asymptotically Kasner-Like and Fournodavlos–Luk Spacetimes

Formal specification for `TruthMines.Results.AsymptoticallyKasnerInextendibility`, establishing
local and global future (and big-bang past) `C⁰`-inextendibility across inhomogeneous, non-compact,
sub-ballistic asymptotically Kasner-like expanding singularities without assuming spatial
isometries, spatial compactness, global hyperbolicity or future-one-connectedness of the interior
spacetime, or any causality/horismos hypothesis on the putative `C⁰` extension.

## Mathematical Context and Closest Prior Art

* **Chruściel & Klinger** (*The Annoying Null Boundaries*, `arXiv:1801.06037v1`, Definitions 1.1 &
  2.3, equation `(2.1)`, Theorems 1.2, 3.3 & 3.5, Proposition 1.4, p. 2 & §6.1) studied globally
  hyperbolic spacetimes `M = (0, ∞) × S` with Cauchy time function `t ∈ (0, ∞)` and *globally
  expanding singularities towards the past* (`t → 0`, Definition 1.1 & `(2.1)`: for every open set
  `A ⊂ S` there exists a sequence `t_i ↓ 0` such that the Riemannian diameter
  `diam({t_i} × A, {t_i} × S)` of `{t_i} × A` measured within the ambient slice `{t_i} × S` tends
  to infinity as `t_i ↓ 0`, without any curvature or Kretschmann hypothesis). Theorem 1.2 applies
  only to continuous **past** extensions (defined in Definition 2.3 as continuous extensions with
  **empty future boundary** `∂⁺ι(M) = ∅`), proving that `∂ι(M)` is null at all its differentiability
  points; Theorems 3.3 and 3.5 treat general extensions (allowing `∂⁺ι(M) ≠ ∅`) under additional
  global hypotheses (a compact Cauchy surface `S` in Theorem 3.3, or bounded-diameter / precompact
  future-past sets `W ⊂ S` in Theorem 3.5, where nullness is obtained on the futuremost part of
  `∂⁻ι(M)` in local neighborhoods); and Proposition 1.4 excludes continuous extensions with
  *compact* boundary (applied in §6.1 to symmetry-free inhomogeneous AVTD vacuum metrics on compact
  spatial manifolds), while p. 2 leaves open excluding non-compact null boundaries in general
  (*"We suspect that null extensions cannot occur either ... but we have not been able to
  establish this in general"*). In our future-crushing orientation (`τ ↓ 0` along future-directed
  causal curves), Part 1 (`kasnerCrushingFutureBoundary4_eq_empty`) applies to **every** proper `C⁰`
  extension of a local collar `(0, T₀) × U_sp` (without assuming empty past boundary `∂⁻ι(M) = ∅`,
  global hyperbolicity, Cauchy-surface compactness, or boundary compactness) and excludes all
  **crushing future boundary points** (future-timelike endpoints approaching `{0} × U_sp`,
  including null and non-smooth Lipschitz crushing boundaries, as opposed to non-crushing boundary
  points away from `{0} × U_sp`), while Part 2 (`not_isFutureC0Extendible4_of_globalAsymptoticallyKasner`)
  excludes **all** future boundary points (`futureBoundary4 g T g_ext ι = ∅`) globally on
  `(0, T₀) × ℝ³` under integrable coordinate speed envelopes.
* **Miethke** (`arXiv:2408.05257v1`, Theorems 4.2 & 4.3) established **past** `C⁰`-inextendibility
  across `{t = 0}` (Theorem 4.2) and two-sided `C⁰`-inextendibility on `(0, ∞) × ℝ^d` (Theorem 4.3,
  combining Theorem 4.2 with future timelike completeness at `t → ∞`) for spatially homogeneous
  Kasner spacetimes **with a negative exponent** (the flat Kasner case `(1, 0, …, 0)` is smoothly
  extendible), using spatial homogeneity and global future-one-connectedness; **Mosani**
  (*`C⁰`-inextendibility of a class of warped-product black hole spacetimes*, `arXiv:2606.25755v1`,
  Theorems 2 & 4) treated warped-product black holes with static exteriors, closed connected
  homogeneous orientable fiber, and an interior Killing field; **Gunara** (*Warped Spacelike
  Singularities and the `C⁰`-Inextendibility of Birmingham-Kottler Spacetimes*,
  `arXiv:2607.14741v1`, Theorems A & B) proved a local future `C⁰` boundary obstruction at `r ↓ 0`
  for warped products `-a(r)² dr² + b(r)² dt² + c(r)² γ_Σ` with closed connected fiber `Σ` (without
  fiber symmetry, using `t`-translation invariance and `r`-only warp factors) and global
  `C⁰`-inextendibility of one-horizon Birmingham–Kottler spacetimes, in `arXiv:2609.11979`
  (Definition 3.1 & Lemma 3.2, Proposition 4.7) treated homogeneous and quotient Einstein
  cosmologies via spatial Lie-group symmetries and a weaker tail-filling property on quotients, and
  in `arXiv:2610.35012v1` and `arXiv:2612.08523v1` treated ring singularities of full Kerr and
  charged Kerr–Newman deformations; **Mosani, Sämann & Solanki** (*`C⁰`-inextendibility of a
  class of Vaidya spacetimes*, `arXiv:2611.02133v1`, Definition 1.1, Theorem 1.2 & Proposition 2.9)
  proved **future** `C⁰`-inextendibility for spherically symmetric (`SO(3)`-invariant) **ingoing
  Vaidya** spacetimes `I × (0, ∞) × S²` (`m > 0`) under the weak energy condition `m'(v) ≥ 0` and
  mass-integral divergence `∫_a^{sup I} m(v) dv = ∞` (non-vacuum null dust wherever `m'(v) > 0`,
  while also allowing constant positive mass `m(v) ≡ m₀ > 0` on an unbounded interval where the
  stress tensor vanishes and the metric reduces to spherically symmetric Schwarzschild, and allowing
  smooth past extensions, e.g. `m(v) = 1 + v` on `(0, ∞)` extending to `v > -1/2`), via diverging
  intrinsic Cauchy-slice distances; and **Li** (*Prescribed BKL oscillations in vacuum spacetimes
  without local symmetries*, `hexagon:2612.05769v1`, Dec 22, 2026, Theorem 10.3, pp. 38–40; see
  also `hexagon:2612.02729v1` on `C⁰ ∩ W^{1,4}_loc` for twisted `T²`-symmetric vacuum and
  `hexagon:2612.02703v1` on `C²`-inextendibility) excluded accumulation points of past-inextendible
  causal curves under `C⁰` extensions for that preprint's constructed oscillatory vacuum solutions
  via normal-neighborhood Jacobi-field second-variation comparison, requiring smooth `C^∞`
  convergence of rescaled metrics along a sequence of centers to a **vacuum** Kasner metric with
  **strictly distinct nonzero exponents** (`p_i ≠ p_j`, all `p_k ≠ 0`) together with an integrable
  causal speed majorant around the limiting spatial label (whereas Part 1 here requires **no**
  Einstein vacuum equation, **no** `C²` curvature or rescaled-metric convergence, **no** distinct
  positive exponents—explicitly covering degenerate `p₁ < 0 < p₂ = p₃ < 1`—and **no** global
  integrable speed majorant outside the local collar).
* **Fournodavlos & Luk** (*Amer. J. Math.* **145** (2023), 1183–1272, `arXiv:2003.13591v2`,
  Theorems 1.1, 1.7 & 1.10, Remark 1.5, and Lemma 6.1 eq. `(6.9)` on p. 54) proved `C²` existence
  (Theorem 1.1), uniqueness (Theorem 1.7), and `C^∞` smoothness (Theorem 1.10, p. 5) of
  symmetry-free 4D vacuum solutions with synchronous collars `(1.4)`–`(1.5)` on `(0, T₀] × 𝕋³`
  satisfying the spatial derivative decay `∑_{|α| ≤ 2} |∂_x^α(a_{ij} - c_{ij})| ≤ C t^ε` in Lemma
  6.1 `(6.9)` (motivating our collar hypothesis `ha_locLogLip`), while noting in the abstract and
  Remark 1.5 (p. 3) that this monotone sub-ballistic class has three functional degrees of freedom
  (hence is non-generic), discussing Kretschmann blow-up on p. 2 only for exact homogeneous Kasner
  solutions with all `p_i ≠ 0`, and proving no `C⁰`-inextendibility theorem; **Athanasiou &
  Fournodavlos** (`arXiv:2412.16630`) gave a localized spatial construction of vacuum Kasner-like
  singularities without spatial periodicity.
  *(Informal motivating remark, not formalized in Lean: passing to the `ℤ³`-periodic universal
  cover lifts a smooth `(0, T₀] × 𝕋³` Fournodavlos–Luk solution to `(0, T₀') × ℝ³` satisfying
  `IsGlobalFournodavlosLukSpacetime4` after shrinking `0 < T₀' ≤ T₀` by `𝕋³`-compactness and strict
  exponent ordering.)*
* **Search scope & regimes outside this collar class:** Checked arXiv, Hexagon Math, zbMATH, and
  InspireHEP literature on `C⁰` inextendibility of Kasner, AVTD, BKL, Gowdy, warped-product,
  Birmingham–Kottler, Vaidya, Kerr / Kerr–Newman, and Fournodavlos–Luk singularities through
  December 2026. Regimes outside the scope of this collar class include non-zero shift collars,
  degenerate/borderline ballistic `p₃(x) = 1` points (flat Kasner `(0, 0, 1)`), oscillatory regimes
  without fixed local collar exponents (specific vacuum BKL trajectories with rescaled
  distinct-exponent Kasner limits are addressed separately in `hexagon:2612.05769v1`), and PDE
  construction of global asymptotically flat initial data developing such collars alongside Cauchy
  horizons.

This module specifies the five conjuncts of `Claim.asymptotically_kasner_c0_inextendibility`:
1. Local `C⁰` crushing-boundary emptiness (`kasnerCrushingFutureBoundary4 g T C g_ext ι = ∅`)
   for any four-dimensional inhomogeneous anisotropic-lapse collar `AsymptoticallyKasnerCollar4`.
2. Global future `C⁰`-inextendibility (`¬ IsFutureC0Extendible4 g T`) on `(0, T₀) × ℝ³` under
   integrable spatial speed envelopes (`IsGlobalAsymptoticallyKasnerSpacetime4`).
3. Direct specialization to local and global synchronous non-diagonal `FournodavlosLukCollar4`
   spacetimes in both future-crushing and big-bang time orientations.
4. An inhomogeneous-exponent polarized Gowdy four-dimensional pure Einstein vacuum
   (`g.IsVacuum`, `Ric(g) = 0`) witness on connected non-compact `(0, T₀) × ℝ³` whose normalized
   Kasner exponents vary across space (crossing from `(-2/7, 3/7, 6/7)` at `θ = 0` to
   `(-6/19, 15/19, 10/19)` at `θ = 2`) with non-special Lorentz holonomy (`HasNonspecialHolonomyAt4`).
5. An explicit four-dimensional pure-vacuum (`g_FL.IsVacuum`) inhabitedness witness for
   `IsGlobalFournodavlosLukSpacetime4` given by exact spatially homogeneous Kasner `(-2/7, 3/7, 6/7)`
   written in sheared non-diagonal coordinates (realizing the residual gauge freedom `(1.9)` of
   Fournodavlos–Luk Remark 1.5 with nonzero off-diagonal limits `c₀(x)_{0,2}, c₀(x)_{1,2}`).
-/

@[expose] public section
set_option autoImplicit false

open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal BigOperators

namespace TruthMines.Results.AsymptoticallyKasnerInextendibility

open TruthMines.Core.Geometry.Lorentzian

/-- Four-dimensional Euclidean model space `ℝ⁴`. -/
abbrev Vec4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Three-dimensional Euclidean spatial model space `ℝ³`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Standard unit basis vector `e_μ ∈ ℝ⁴`. -/
noncomputable def basisVec4 (μ : Fin 4) : Vec4 :=
  EuclideanSpace.single μ (1 : ℝ)

/-- Spatial projection `(y₀, y₁, y₂, y₃) ↦ (y₁, y₂, y₃)` from `Vec4` to `Vec3`. -/
noncomputable def spatialProj4 (y : Vec4) : Vec3 :=
  WithLp.toLp 2 (fun i : Fin 3 => y i.succ)

/-- Insertion `(t, x) ↦ (t, x₀, x₁, x₂) ∈ Vec4` of a time coordinate and spatial vector. -/
noncomputable def joinTimeSpatial4 (t : ℝ) (x : Vec3) : Vec4 :=
  WithLp.toLp 2 (Fin.cases t (fun i : Fin 3 => x i))

/-- Matrix-valued `(0, 2)` tensor components on `Vec4`. -/
abbrev Sym2Field4 : Type := Vec4 → Matrix (Fin 4) (Fin 4) ℝ

/-- Continuous symmetric nondegenerate covariant `(0, 2)` metric of Lorentzian index one
`(-, +, +, +)` on a smooth four-manifold `M_ext` (the `C⁰` counterpart of
`TruthMines.Core.Geometry.Lorentzian.LorentzianMetric 𝓘(ℝ, Vec4) M_ext`). -/
structure ContinuousLorentzianMetric4 (M_ext : Type*) [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext] where
  form : (x : M_ext) → TangentSpace 𝓘(ℝ, Vec4) x →L[ℝ] TangentSpace 𝓘(ℝ, Vec4) x →L[ℝ] ℝ
  continuous_form :
    Continuous (fun x => TotalSpace.mk' (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) x (form x))
  symmetric : ∀ (x : M_ext) (u v : TangentSpace 𝓘(ℝ, Vec4) x), form x u v = form x v u
  nondegenerate : ∀ x : M_ext, Function.Injective (form x)
  index_one : ∀ x : M_ext, ∃ t : TangentSpace 𝓘(ℝ, Vec4) x, form x t t = -1 ∧
    ∀ u : TangentSpace 𝓘(ℝ, Vec4) x, form x t u = 0 → u ≠ 0 → 0 < form x u u

/-- Coordinate matrix components `g̃_{μν}(y)` of a continuous Lorentzian metric in a chart `c`. -/
noncomputable def cMetricInChart4 {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext)
    (c : OpenPartialHomeomorph M_ext Vec4) : Sym2Field4 := fun y μ ν =>
  let x := c.symm y
  g_ext.form x (AtlasChart.field c (basisVec4 μ) x) (AtlasChart.field c (basisVec4 ν) x)

/-- Proper `C⁰` Lorentzian extension `ι : (M, g) ↪ (M_ext, g_ext)` into a connected Hausdorff
smooth four-manifold `M_ext`, imposing no symmetry, field equation, or causality condition on
`(M_ext, g_ext)`. -/
structure IsProperC0Extension4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext] [ConnectedSpace M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Prop where
  smooth_emb : ContMDiff 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ∞ ι
  injective : Function.Injective ι
  isOpenMap : IsOpenMap ι
  proper_range : Set.range ι ≠ Set.univ
  isometry : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, Vec4) x),
    g_ext.form (ι x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ι x u)
      (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ι x v) = g.form x u v

/-- Sbierski's future timelike boundary `∂⁺ ι(M) ⊆ M_ext` of a `C⁰` extension: points
`p_ext ∉ range ι` reached at `s = 1` by a smooth `g_ext`-timelike curve `γ : ℝ → M_ext` whose
interior `γ([0, 1))` lies in `range ι` and is future-directed with respect to `T`. -/
def futureBoundary4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Set M_ext :=
  {p_ext : M_ext | p_ext ∉ Set.range ι ∧
    ∃ γ : ℝ → M_ext,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ ∧
      γ 1 = p_ext ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        g_ext.form (γ s) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s)
          (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s) < 0) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1,
        ∃ x : M, ι x = γ s ∧
          g_ext.form (ι x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ι x (T.field x))
            (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s) < 0)}

/-- Sbierski's past timelike boundary `∂⁻ ι(M) ⊆ M_ext` of a `C⁰` extension: points
`p_ext ∉ range ι` reached at `s = 1` by a smooth `g_ext`-timelike curve `γ : ℝ → M_ext` whose
interior `γ([0, 1))` lies in `range ι` and is past-directed with respect to `T`
(`0 < g(T, γ')`). -/
def pastBoundary4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Set M_ext :=
  {p_ext : M_ext | p_ext ∉ Set.range ι ∧
    ∃ γ : ℝ → M_ext,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ ∧
      γ 1 = p_ext ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        g_ext.form (γ s) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s)
          (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s) < 0) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1,
        ∃ x : M, ι x = γ s ∧
          0 < g_ext.form (ι x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ι x (T.field x))
            (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s))}

/-- Future `C⁰` extendibility of `(M, g, T)`: existence of a proper `C⁰` Lorentzian extension
into a connected Hausdorff smooth four-manifold with nonempty future timelike boundary `∂⁺ ι(M)`. -/
def IsFutureC0Extendible4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g) : Prop :=
  ∃ (M_ext : Type) (ts : TopologicalSpace M_ext),
    letI : TopologicalSpace M_ext := ts
    ∃ (_ : T2Space M_ext) (cs : ChartedSpace Vec4 M_ext),
      letI : ChartedSpace Vec4 M_ext := cs
      ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_ext) (_ : ConnectedSpace M_ext)
        (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
        IsProperC0Extension4 g g_ext ι ∧
          (futureBoundary4 g T g_ext ι).Nonempty

/-- Past `C⁰` extendibility of `(M, g, T)`: existence of a proper `C⁰` Lorentzian extension
into a connected Hausdorff smooth four-manifold with nonempty past timelike boundary `∂⁻ ι(M)`. -/
def IsPastC0Extendible4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g) : Prop :=
  ∃ (M_ext : Type) (ts : TopologicalSpace M_ext),
    letI : TopologicalSpace M_ext := ts
    ∃ (_ : T2Space M_ext) (cs : ChartedSpace Vec4 M_ext),
      letI : ChartedSpace Vec4 M_ext := cs
      ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_ext) (_ : ConnectedSpace M_ext)
        (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
        IsProperC0Extension4 g g_ext ι ∧
          (pastBoundary4 g T g_ext ι).Nonempty

/-- Local inhomogeneous non-diagonal zero-shift asymptotically Kasner-like crushing collar
`(0, T₀)_τ × U_sp` in a four-dimensional time-oriented Lorentzian manifold `(M, g, T)`:
`g = -τ^{2 q(x)} N(τ, x)² dτ² + ∑_{i,j=1}^3 A_{ij}(τ, x) τ^{α_i(x) + α_j(x)} dx^i dx^j`,
with future time orientation pointing toward `τ ↓ 0`, locally Lipschitz exponents `(q, α_i)` on
`U_sp` satisfying `α₁(x) < 0` (expanding `x¹`-direction) and `α_i(x) - q(x) < 1` (sub-ballistic
causal drift), local spatial log-Lipschitz regularity `|N(τ, x) - N(τ, y)|, |A_{ij}(τ, x) - A_{ij}(τ, y)|
≤ L (1 + |log τ|) ‖x - y‖` as `τ ↓ 0`, continuous boundary limits `N(τ, y) → N₀(x_*) > 0` and
`A_{ij}(τ, y) → A₀(x_*)_{ij}` as `(τ, y) → (0⁺, x_*)` where `A₀(x_*)` is symmetric
positive-definite, and `hboundary_collar` expressing that no point of `M` already lies on the
singular coordinate face `{0} × U_sp` (automatic when `chart.source = univ`). -/
structure AsymptoticallyKasnerCollar4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g) where
  chart : OpenPartialHomeomorph M Vec4
  chart_mem : chart ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M
  T₀ : ℝ
  hT₀_pos : 0 < T₀
  U_sp : Set Vec3
  hU_open : IsOpen U_sp
  htarget : chart.target = {y : Vec4 | y 0 ∈ Set.Ioo 0 T₀ ∧ spatialProj4 y ∈ U_sp}
  q_exp : Vec3 → ℝ
  α_exp : Fin 3 → Vec3 → ℝ
  N_lapse : ℝ → Vec3 → ℝ
  A_sp : ℝ → Vec3 → Matrix (Fin 3) (Fin 3) ℝ
  N₀ : Vec3 → ℝ
  A₀ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ
  hN_pos : ∀ τ ∈ Set.Ioo 0 T₀, ∀ x ∈ U_sp, 0 < N_lapse τ x
  hmetric : ∀ y ∈ chart.target,
    let τ := y 0
    let x := spatialProj4 y
    let p := chart.symm y
    let e := fun μ : Fin 4 => AtlasChart.field chart (basisVec4 μ) p
    g.form p (e 0) (e 0) = -(Real.rpow τ (2 * q_exp x) * (N_lapse τ x) ^ 2) ∧
    (∀ i : Fin 3, g.form p (e 0) (e i.succ) = 0) ∧
    (∀ i j : Fin 3,
      g.form p (e i.succ) (e j.succ) =
        Real.rpow τ (α_exp i x + α_exp j x) * A_sp τ x i j)
  htime_orient : ∀ y ∈ chart.target,
    let p := chart.symm y
    g.form p (T.field p) (-AtlasChart.field chart (basisVec4 0) p) < 0
  hexp_locLip : ∀ x_star ∈ U_sp, ∃ r > 0, ∃ K : NNReal,
    Metric.ball x_star r ⊆ U_sp ∧
    LipschitzOnWith K q_exp (Metric.ball x_star r) ∧
    ∀ i : Fin 3, LipschitzOnWith K (α_exp i) (Metric.ball x_star r)
  hcoeff_locLogLip : ∀ x_star ∈ U_sp, ∃ r > 0, ∃ T_loc ∈ Set.Ioc (0 : ℝ) T₀, ∃ L ≥ (0 : ℝ),
    Metric.ball x_star r ⊆ U_sp ∧
    ∀ τ ∈ Set.Ioo (0 : ℝ) T_loc, ∀ x ∈ Metric.ball x_star r, ∀ y ∈ Metric.ball x_star r,
      |N_lapse τ x - N_lapse τ y| ≤ L * (1 + |Real.log τ|) * ‖x - y‖ ∧
      ∀ i j : Fin 3, |A_sp τ x i j - A_sp τ y i j| ≤ L * (1 + |Real.log τ|) * ‖x - y‖
  hexpanding_first : ∀ x ∈ U_sp, α_exp 0 x < 0
  hsubballistic : ∀ x ∈ U_sp, ∀ i : Fin 3, α_exp i x - q_exp x < 1
  hN₀_pos : ∀ x_star ∈ U_sp, 0 < N₀ x_star
  hN_lim : ∀ x_star ∈ U_sp,
    Tendsto (fun p : ℝ × Vec3 => N_lapse p.1 p.2)
      (nhdsWithin (0, x_star) (Set.Ioo 0 T₀ ×ˢ U_sp)) (nhds (N₀ x_star))
  hA_lim : ∀ x_star ∈ U_sp, ∀ i j : Fin 3,
    Tendsto (fun p : ℝ × Vec3 => A_sp p.1 p.2 i j)
      (nhdsWithin (0, x_star) (Set.Ioo 0 T₀ ×ˢ U_sp)) (nhds (A₀ x_star i j))
  hA₀_symm : ∀ x_star ∈ U_sp, ∀ i j : Fin 3, A₀ x_star i j = A₀ x_star j i
  hA₀_posDef : ∀ x_star ∈ U_sp, ∃ c_pos > 0, ∀ ξ : Vec3,
    c_pos * ‖ξ‖ ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, A₀ x_star i j * ξ i * ξ j
  hboundary_collar :
    ∀ (seq : ℕ → Vec4) (x_lim : Vec3) (p : M),
      (∀ k : ℕ, seq k ∈ chart.target) →
      Tendsto (fun k : ℕ => seq k 0) atTop (nhds 0) →
      Tendsto (fun k : ℕ => spatialProj4 (seq k)) atTop (nhds x_lim) →
      x_lim ∈ U_sp →
      ¬ Tendsto (fun k : ℕ => chart.symm (seq k)) atTop (nhds p)

/-- Future timelike boundary points `p_ext ∈ futureBoundary4 g T g_ext ι` reached by at least one
future-timelike curve `γ` whose terminal tail enters `C.chart.source` and converges in collar
coordinates to `(0, x_star)` with `x_star ∈ C.U_sp` (imposing no ambient neighborhood confinement
around `p_ext`). -/
def kasnerCrushingFutureBoundary4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Set M_ext :=
  {p_ext : M_ext | p_ext ∉ Set.range ι ∧
    ∃ (γ : ℝ → M_ext) (x_star : Vec3) (s₀ : ℝ),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ ∧
      γ 1 = p_ext ∧
      x_star ∈ C.U_sp ∧
      s₀ ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        g_ext.form (γ s) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s)
          (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s) < 0) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1,
        ∃ x : M, ι x = γ s ∧
          g_ext.form (ι x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ι x (T.field x))
            (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s) < 0) ∧
      ∃ q : ℝ → M,
        (∀ s ∈ Set.Ico s₀ 1, q s ∈ C.chart.source ∧ ι (q s) = γ s) ∧
        Tendsto (fun s : ℝ => C.chart (q s))
          (nhdsWithin 1 (Set.Iio 1)) (nhds (joinTimeSpatial4 0 x_star))}

/-- Global non-compact asymptotically Kasner-like spacetime structure on `(0, T₀) × ℝ³` with
explicit integrable coordinate speed envelopes (`M_speed ∈ L¹(0, T₀)` controlling drift in some
coordinate `j_lead : Fin 3` globally, and `M_R ∈ L¹(0, T₀)` controlling full `ℝ³`-drift on each
slab `|x_{j_lead}| ≤ R`). -/
structure IsGlobalAsymptoticallyKasnerSpacetime4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T) : Prop where
  hsource_univ : C.chart.source = Set.univ
  hU_univ : C.U_sp = Set.univ
  hexists_speed_env :
    ∃ (j_lead : Fin 3) (M_speed : ℝ → ℝ),
      ContinuousOn M_speed (Set.Ioo 0 C.T₀) ∧
      IntegrableOn M_speed (Set.Ioo 0 C.T₀) volume ∧
      (∀ τ ∈ Set.Ioo 0 C.T₀, 0 ≤ M_speed τ) ∧
      (∀ τ ∈ Set.Ioo 0 C.T₀, ∀ x ξ : Vec3,
        (ξ j_lead * (Real.rpow τ (C.q_exp x) * C.N_lapse τ x)) ^ 2 ≤
          (M_speed τ) ^ 2 *
            (∑ i : Fin 3, ∑ j : Fin 3,
              Real.rpow τ (C.α_exp i x + C.α_exp j x) * C.A_sp τ x i j * ξ i * ξ j)) ∧
      (∀ R : ℝ, 0 < R →
        ∃ M_R : ℝ → ℝ,
          ContinuousOn M_R (Set.Ioo 0 C.T₀) ∧
          IntegrableOn M_R (Set.Ioo 0 C.T₀) volume ∧
          (∀ τ ∈ Set.Ioo 0 C.T₀, 0 ≤ M_R τ) ∧
          (∀ τ ∈ Set.Ioo 0 C.T₀, ∀ x ξ : Vec3, |x j_lead| ≤ R →
            (‖ξ‖ * (Real.rpow τ (C.q_exp x) * C.N_lapse τ x)) ^ 2 ≤
              (M_R τ) ^ 2 *
                (∑ i : Fin 3, ∑ j : Fin 3,
                  Real.rpow τ (C.α_exp i x + C.α_exp j x) * C.A_sp τ x i j * ξ i * ξ j)))

/-- Synchronous non-diagonal metric collar `(1.4)`–`(1.5)` modeled on Fournodavlos & Luk
(*Amer. J. Math.* **145** (2023), 1183–1272, Theorems 1.1 & 1.10 on `𝕋³`, lifted locally or to the
universal cover `ℝ³`) and Athanasiou & Fournodavlos (`arXiv:2412.16630`, local spatial collars):
`g = -dt² + ∑_{i,j=1}^3 a_{ij}(t, x) t^{2 p_{max(i,j)}(x)} dx^i dx^j`
on `(0, T₀)_t × U_sp`, where `p₁, p₂, p₃ : U_sp → ℝ` are locally Lipschitz functions satisfying
the vacuum Kasner relations `∑_{i=1}^3 p_i(x) = 1`, `∑_{i=1}^3 p_i(x)² = 1`, and
`p₁(x) < p₂(x) < p₃(x) < 1`, `a_{ij}(t, x) = a_{ji}(t, x)` are locally spatially log-Lipschitz as
`t ↓ 0` and converge continuously as `(t, y) → (0⁺, x)` to `c₀(x)_{ij}` with `c₀(x)_{ii} > 0`, and
`{0} × U_sp` lies outside `M` (`hboundary_collar`). -/
structure FournodavlosLukCollar4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) where
  chart : OpenPartialHomeomorph M Vec4
  chart_mem : chart ∈ IsManifold.maximalAtlas 𝓘(ℝ, Vec4) ∞ M
  T₀ : ℝ
  hT₀_pos : 0 < T₀
  U_sp : Set Vec3
  hU_open : IsOpen U_sp
  htarget : chart.target = {y : Vec4 | y 0 ∈ Set.Ioo 0 T₀ ∧ spatialProj4 y ∈ U_sp}
  p_kasner : Fin 3 → Vec3 → ℝ
  a_coeff : ℝ → Vec3 → Matrix (Fin 3) (Fin 3) ℝ
  c₀ : Vec3 → Matrix (Fin 3) (Fin 3) ℝ
  hmetric : ∀ y ∈ chart.target,
    let t := y 0
    let x := spatialProj4 y
    let q := chart.symm y
    let e := fun μ : Fin 4 => AtlasChart.field chart (basisVec4 μ) q
    g.form q (e 0) (e 0) = -1 ∧
    (∀ i : Fin 3, g.form q (e 0) (e i.succ) = 0) ∧
    (∀ i j : Fin 3,
      g.form q (e i.succ) (e j.succ) =
        a_coeff t x i j * Real.rpow t (2 * p_kasner (max i j) x))
  ha_symm : ∀ t ∈ Set.Ioo 0 T₀, ∀ x ∈ U_sp, ∀ i j : Fin 3,
    a_coeff t x i j = a_coeff t x j i
  hp_locLip : ∀ x_star ∈ U_sp, ∃ r > 0, ∃ K : NNReal,
    Metric.ball x_star r ⊆ U_sp ∧
    ∀ i : Fin 3, LipschitzOnWith K (p_kasner i) (Metric.ball x_star r)
  ha_locLogLip : ∀ x_star ∈ U_sp, ∃ r > 0, ∃ T_loc ∈ Set.Ioc (0 : ℝ) T₀, ∃ L ≥ (0 : ℝ),
    Metric.ball x_star r ⊆ U_sp ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) T_loc, ∀ x ∈ Metric.ball x_star r, ∀ y ∈ Metric.ball x_star r,
      ∀ i j : Fin 3, |a_coeff t x i j - a_coeff t y i j| ≤ L * (1 + |Real.log t|) * ‖x - y‖
  hkasner_sum : ∀ x ∈ U_sp, ∑ i : Fin 3, p_kasner i x = 1
  hkasner_sq : ∀ x ∈ U_sp, ∑ i : Fin 3, (p_kasner i x) ^ 2 = 1
  hp_ordered : ∀ x ∈ U_sp,
    p_kasner 0 x < p_kasner 1 x ∧ p_kasner 1 x < p_kasner 2 x ∧ p_kasner 2 x < 1
  ha_lim : ∀ x_star ∈ U_sp, ∀ i j : Fin 3,
    Tendsto (fun p : ℝ × Vec3 => a_coeff p.1 p.2 i j)
      (nhdsWithin (0, x_star) (Set.Ioo 0 T₀ ×ˢ U_sp)) (nhds (c₀ x_star i j))
  hc₀_diag_pos : ∀ x_star ∈ U_sp, ∀ i : Fin 3, 0 < c₀ x_star i i
  hboundary_collar :
    ∀ (seq : ℕ → Vec4) (x_lim : Vec3) (q : M),
      (∀ k : ℕ, seq k ∈ chart.target) →
      Tendsto (fun k : ℕ => seq k 0) atTop (nhds 0) →
      Tendsto (fun k : ℕ => spatialProj4 (seq k)) atTop (nhds x_lim) →
      x_lim ∈ U_sp →
      ¬ Tendsto (fun k : ℕ => chart.symm (seq k)) atTop (nhds q)

/-- Future timelike boundary points approaching `{0} × U_sp` in a Fournodavlos–Luk collar under
future-crushing orientation `g(T, -∂_t) < 0`. -/
def fournodavlosLukFutureBoundary4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
    (F : FournodavlosLukCollar4 g)
    {M_ext : Type*} [TopologicalSpace M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext]
    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext) : Set M_ext :=
  {p_ext : M_ext | p_ext ∉ Set.range ι ∧
    ∃ (γ : ℝ → M_ext) (x_star : Vec3) (s₀ : ℝ),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ∞ γ ∧
      γ 1 = p_ext ∧
      x_star ∈ F.U_sp ∧
      s₀ ∈ Set.Ico (0 : ℝ) 1 ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        g_ext.form (γ s) (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s)
          (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s) < 0) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) 1,
        ∃ x : M, ι x = γ s ∧
          g_ext.form (ι x) (mfderiv 𝓘(ℝ, Vec4) 𝓘(ℝ, Vec4) ι x (T.field x))
            (curveVelocity (I := 𝓘(ℝ, Vec4)) γ s) < 0) ∧
      ∃ q : ℝ → M,
        (∀ s ∈ Set.Ico s₀ 1, q s ∈ F.chart.source ∧ ι (q s) = γ s) ∧
        Tendsto (fun s : ℝ => F.chart (q s))
          (nhdsWithin 1 (Set.Iio 1)) (nhds (joinTimeSpatial4 0 x_star))}

/-- Global Fournodavlos–Luk spacetime structure on `(0, T₀) × ℝ³` (informally motivated by the
`ℤ³`-periodic universal-cover lift to `(0, T₀') × ℝ³` of a smooth `𝕋³` solution of
Fournodavlos–Luk Theorems 1.1 & 1.10 after shrinking `T₀'`, though that PDE lift is not formalized
here): uniform sub-ballistic exponent gap `p₃(x) ≤ 1 - δ_gap < 1` and uniform anisotropic spatial
coercivity. -/
structure IsGlobalFournodavlosLukSpacetime4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M}
    (F : FournodavlosLukCollar4 g) : Prop where
  hsource_univ : F.chart.source = Set.univ
  hU_univ : F.U_sp = Set.univ
  huniform_coercive :
    ∃ δ_gap > 0, ∃ c_coerc > 0,
      (∀ x : Vec3, F.p_kasner 2 x ≤ 1 - δ_gap) ∧
      (∀ t ∈ Set.Ioo 0 F.T₀, ∀ x ξ : Vec3,
        c_coerc * (∑ i : Fin 3, Real.rpow t (2 * F.p_kasner i x) * (ξ i) ^ 2) ≤
          ∑ i : Fin 3, ∑ j : Fin 3,
            F.a_coeff t x i j * Real.rpow t (2 * F.p_kasner (max i j) x) * ξ i * ξ j)

/-- Intrinsic non-special Lorentz holonomy condition at `p₀ : M`: for the Levi-Civita connection
of `g`, the `6 × 6` lowered Riemann curvature bivector operator on `Λ² T_{p₀} M` is injective in
every tangent basis at `p₀` (hence `im R_{p₀} = Λ² T_{p₀}^* M ≅ 𝔰𝔬(1, 3)` has full dimension 6). -/
def HasNonspecialHolonomyAt4 {M : Type*} [TopologicalSpace M]
    [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (p₀ : M) : Prop :=
  ∃ (D : CovariantDerivative 𝓘(ℝ, Vec4) Vec4 (TangentSpace 𝓘(ℝ, Vec4) : M → Type _)),
    g.toPseudoRiemannianMetric.Compatible D ∧
    ∃ (ht : D.torsion = 0)
      (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U),
      ∀ (e : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Vec4) p₀))
        (B : Matrix (Fin 4) (Fin 4) ℝ),
        (∀ c d : Fin 4, B d c = -B c d) →
        (∀ a b : Fin 4,
          ∑ c : Fin 4, ∑ d : Fin 4,
            (CurvatureOperator.loweredRiemann g.toPseudoRiemannianMetric D hs ht p₀).eval
              (e a) (e b) (e c) (e d) * B c d = 0) →
        B = 0

/-- **Headline Claim — Local and Global `C⁰`-Inextendibility of Inhomogeneous Asymptotically
Kasner-Like and Fournodavlos–Luk Spacetimes with Four-Dimensional Einstein Vacuum Witnesses:**
1. **Local inhomogeneous collar `C⁰` obstruction:** Every smooth 4D time-oriented Lorentzian
   manifold `(M, g, T)` carrying a local inhomogeneous `C : AsymptoticallyKasnerCollar4 g T`
   (without assuming spatial isometries, spatial compactness, global hyperbolicity of `M`, ambient
   neighborhood confinement, or any field equation) has `kasnerCrushingFutureBoundary4 g T C g_ext ι = ∅`
   in every proper `C⁰` Lorentzian extension.
2. **Global non-compact `(0, T₀) × ℝ³` `C⁰`-inextendibility:** Whenever
   `IsGlobalAsymptoticallyKasnerSpacetime4 C` holds, `(M, g, T)` is globally future
   `C⁰`-inextendible (`¬ IsFutureC0Extendible4 g T`).
3. **Direct specialization to Fournodavlos–Luk `(1.4)`–`(1.5)` collars:** Every local
   `F : FournodavlosLukCollar4 g` has empty future-crushing `C⁰` boundary under `g(T, -∂_t) < 0`,
   and every global `(0, T₀) × ℝ³` collar (`IsGlobalFournodavlosLukSpacetime4 F`) is globally future
   `C⁰`-inextendible under `g(T, -∂_t) < 0` and globally past `C⁰`-inextendible under big-bang
   orientation `g(T_past, ∂_t) < 0`.
4. **Inhomogeneous-exponent 4D pure Einstein vacuum (`Ric(g) = 0`) witness:**
   There exists a connected, non-compact smooth 4D pure Einstein vacuum spacetime `(M, g, T)`
   (`g.IsVacuum`) carrying a global `C : AsymptoticallyKasnerCollar4 g T`
   (`IsGlobalAsymptoticallyKasnerSpacetime4 C`) with `1 + q(x) > 0`, spatially varying normalized
   vacuum Kasner exponents `p_i(x) = α_i(x) / (1 + q(x))` (`∑ p_i(x) = 1`, `∑ p_i(x)² = 1`,
   `p₁(x) < 0`, `0 < p₂(x) < 1`, `0 < p₃(x) < 1`, `∃ x y, p₁(x) ≠ p₁(y)`), non-special Lorentz
   holonomy (`HasNonspecialHolonomyAt4 g p₀`), and `¬ IsFutureC0Extendible4 g T`.
5. **Non-diagonal Fournodavlos–Luk 4D pure Einstein vacuum (`Ric(g) = 0`) witness:**
   `IsGlobalFournodavlosLukSpacetime4` is inhabited by a connected, non-compact smooth 4D pure
   Einstein vacuum spacetime `(M_FL, g_FL, T_FL)` (`g_FL.IsVacuum`) with nonzero off-diagonal
   limiting coefficients `c₀(x)_{0,2}, c₀(x)_{1,2}`, realized by exact spatially homogeneous Kasner
   `(-2/7, 3/7, 6/7)` in sheared non-diagonal coordinates (exhibiting the residual gauge freedom
   `(1.9)` of Fournodavlos–Luk Remark 1.5). -/
def Claim.asymptotically_kasner_c0_inextendibility : Prop :=
  (∀ (M : Type) [TopologicalSpace M] [T2Space M]
     [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
     (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
     (C : AsymptoticallyKasnerCollar4 g T)
     (M_ext : Type) [TopologicalSpace M_ext] [T2Space M_ext]
     [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext] [ConnectedSpace M_ext]
     (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
     IsProperC0Extension4 g g_ext ι →
     kasnerCrushingFutureBoundary4 g T C g_ext ι = ∅) ∧
  (∀ (M : Type) [TopologicalSpace M] [T2Space M]
     [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
     (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
     (C : AsymptoticallyKasnerCollar4 g T),
     IsGlobalAsymptoticallyKasnerSpacetime4 C →
     ¬ IsFutureC0Extendible4 g T) ∧
  (∀ (M : Type) [TopologicalSpace M] [T2Space M]
     [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
     (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (F : FournodavlosLukCollar4 g),
     (∀ (T : TimeOrientation g),
       (∀ y ∈ F.chart.target,
         let q := F.chart.symm y
         g.form q (T.field q) (-AtlasChart.field F.chart (basisVec4 0) q) < 0) →
       (∀ (M_ext : Type) [TopologicalSpace M_ext] [T2Space M_ext]
          [ChartedSpace Vec4 M_ext] [IsManifold 𝓘(ℝ, Vec4) ∞ M_ext] [ConnectedSpace M_ext]
          (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext),
          IsProperC0Extension4 g g_ext ι →
          fournodavlosLukFutureBoundary4 g T F g_ext ι = ∅) ∧
       (IsGlobalFournodavlosLukSpacetime4 F →
         ¬ IsFutureC0Extendible4 g T)) ∧
     (∀ (T_past : TimeOrientation g),
       (∀ y ∈ F.chart.target,
         let q := F.chart.symm y
         g.form q (T_past.field q) (AtlasChart.field F.chart (basisVec4 0) q) < 0) →
       IsGlobalFournodavlosLukSpacetime4 F →
       ¬ IsPastC0Extendible4 g T_past)) ∧
  (∃ (M : Type) (ts : TopologicalSpace M),
    letI : TopologicalSpace M := ts
    ∃ (_ : T2Space M) (_ : ConnectedSpace M) (_ : NoncompactSpace M)
      (cs : ChartedSpace Vec4 M),
      letI : ChartedSpace Vec4 M := cs
      ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
        (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
        (C : AsymptoticallyKasnerCollar4 g T) (p₀ : M),
        g.IsVacuum ∧
        IsGlobalAsymptoticallyKasnerSpacetime4 C ∧
        HasNonspecialHolonomyAt4 g p₀ ∧
        (∀ x : Vec3, 0 < 1 + C.q_exp x) ∧
        (let p_norm : Fin 3 → Vec3 → ℝ := fun i x => C.α_exp i x / (1 + C.q_exp x)
         (∀ x : Vec3,
           ∑ i : Fin 3, p_norm i x = 1 ∧
           ∑ i : Fin 3, (p_norm i x) ^ 2 = 1 ∧
           p_norm 0 x < 0 ∧ 0 < p_norm 1 x ∧ p_norm 1 x < 1 ∧
           0 < p_norm 2 x ∧ p_norm 2 x < 1) ∧
         (∃ x y : Vec3, p_norm 0 x ≠ p_norm 0 y)) ∧
        ¬ IsFutureC0Extendible4 g T) ∧
  (∃ (M_FL : Type) (ts : TopologicalSpace M_FL),
    letI : TopologicalSpace M_FL := ts
    ∃ (_ : T2Space M_FL) (_ : ConnectedSpace M_FL) (_ : NoncompactSpace M_FL)
      (cs : ChartedSpace Vec4 M_FL),
      letI : ChartedSpace Vec4 M_FL := cs
      ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_FL)
        (g_FL : LorentzianMetric 𝓘(ℝ, Vec4) M_FL) (T_FL : TimeOrientation g_FL)
        (F : FournodavlosLukCollar4 g_FL),
        g_FL.IsVacuum ∧
        IsGlobalFournodavlosLukSpacetime4 F ∧
        (∀ y ∈ F.chart.target,
          let q := F.chart.symm y
          g_FL.form q (T_FL.field q) (-AtlasChart.field F.chart (basisVec4 0) q) < 0) ∧
        (∃ x : Vec3, F.c₀ x 0 2 ≠ 0 ∧ F.c₀ x 1 2 ≠ 0) ∧
        ¬ IsFutureC0Extendible4 g_FL T_FL)

end TruthMines.Results.AsymptoticallyKasnerInextendibility
