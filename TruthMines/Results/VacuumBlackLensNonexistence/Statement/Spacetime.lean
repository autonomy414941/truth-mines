module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TruthMines.Core.Geometry.Lorentzian.Basic
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.Basic
public import TruthMines.Core.Geometry.Lorentzian.KillingEquation
public import TruthMines.Core.Geometry.Lorentzian.Vacuum
public import TruthMines.Results.VacuumBlackLensNonexistence.Statement.Lens

/-!
# Smooth 5D asymptotically flat stationary bi-axisymmetric pure-vacuum black hole exteriors

Formulates the non-vacuous smooth (`C^∞`) five-dimensional spacetime hypotheses following
Hollands–Yazadjiev (arXiv:0707.2775), Chruściel (arXiv:0812.3424, Def. 4.1), and
Lucietti–Tomlinson (arXiv:2012.00381):

* **No `ℝ_t`-invariant acausal hypersurface:** where the stationary field `T` is timelike
  (including the entire asymptotic region), every `ℝ_t`-invariant set contains timelike orbits
  and fails acausality. Instead, `slice` is a `U(1)²`-invariant acausal partial Cauchy
  hypersurface with compact core and interior boundary on the future horizon.
* **Future horizon branch:** the domain of outer communications is
  `ℰ = I⁻(ℳ_ext) ∩ I⁺(ℳ_ext)` and the future event horizon is
  `ℋ⁺ = ∂ℰ ∩ I⁺(ℳ_ext)` (never `∂ℰ ∩ J⁻(ℐ⁺)`, which selects the past horizon).
* **Differentiated asymptotic flatness:** in the stationary asymptotically Cartesian end chart,
  the metric difference `g_end - η` obeys `O_∞(r^{-α})` (`α > 0`) at all derivative orders.
* **Regular-orbit Gram signature:** positivity of the `2 × 2` axial Gram matrix and strict
  negativity of the `3 × 3` Killing Gram determinant hold on regular interior orbits away
  from the rotation axes where `Φ₁, Φ₂` become linearly dependent.
* **No smuggled Weyl or spectral hypotheses:** rod-diagram classification, spectral balance,
  constant near-horizon shift, and `PolarBounds` are excluded from this specification.
-/

@[expose] public section

set_option autoImplicit false

open scoped ContDiff Manifold

namespace TruthMines.Results.VacuumBlackLensNonexistence

open TruthMines.Core.Geometry.Lorentzian

noncomputable section

/-- Five-dimensional coordinate model `ℝ⁵ = ℝ_t × ℝ⁴`. -/
abbrev Coord5 : Type := Fin 5 → ℝ

/-- Euclidean radius in the four spatial coordinates `(x₁, x₂, x₃, x₄)`. -/
def spatialRadius (x : Coord5) : ℝ :=
  Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)

/-- Stationary time translation `x ↦ x + s e₀` in `ℝ⁵`. -/
def timeShift5 (s : ℝ) (x : Coord5) : Coord5 :=
  x + s • Pi.single 0 1

/-- Standard `U(1)²` rotation in the `(1, 2)` and `(3, 4)` spatial planes of `ℝ⁵`. -/
def axialRot5 (θ₁ θ₂ : ℝ) (x : Coord5) : Coord5 :=
  ![x 0,
    Real.cos θ₁ * x 1 - Real.sin θ₁ * x 2,
    Real.sin θ₁ * x 1 + Real.cos θ₁ * x 2,
    Real.cos θ₂ * x 3 - Real.sin θ₂ * x 4,
    Real.sin θ₂ * x 3 + Real.cos θ₂ * x 4]

/-- Flat five-dimensional Minkowski metric `η = diag(-1, 1, 1, 1, 1)`. -/
def minkowski5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![-1, 1, 1, 1, 1]

/-- Outer asymptotically Cartesian coordinate domain `{x ∈ ℝ⁵ | R < r(x)}`. -/
def endDomain (R : ℝ) : Set Coord5 :=
  {x | R < spatialRadius x}

/-- Differentiated `O_∞(r^{-α})` decay on `{x ∈ ℝ⁵ | R < r(x)}`: every `k`-th Fréchet
derivative decays as `O(r^{-α - k})`. -/
def SmoothAsymptoticDecay (α R : ℝ) (f : Coord5 → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ x : Coord5, R < spatialRadius x →
    ‖iteratedFDeriv ℝ k f x‖ ≤ C * (spatialRadius x) ^ (-α - (k : ℝ))

/-- Smooth (`C^∞`) five-dimensional asymptotically flat stationary bi-axisymmetric
pure-vacuum (`Ric(g) = 0`) black hole exterior with a single connected compact
cohomogeneity-one `T²` future Killing horizon cross-section `H` of surface gravity `κ ≥ 0`. -/
structure SmoothVacuumBlackHoleExterior where
  /-- Underlying smooth 5D Hausdorff spacetime manifold. -/
  M : Type
  [topM : TopologicalSpace M]
  [t2M : T2Space M]
  [chartM : ChartedSpace Coord5 M]
  [manM : IsManifold 𝓘(ℝ, Coord5) ∞ M]
  /-- Smooth Lorentzian metric on `M`. -/
  g : LorentzianMetric 𝓘(ℝ, Coord5) M
  /-- Pure vacuum Einstein equation `Ric(g) = 0` for the intrinsic Levi-Civita connection. -/
  vacuum : g.IsVacuum
  /-- Global continuous time orientation. -/
  timeOrient : TimeOrientation g
  /-- Smooth stationary `ℝ_t` isometry flow. -/
  stationFlow : ℝ → M → M
  /-- Smooth `2π`-periodic bi-axial `U(1)²` isometry flow. -/
  axialFlow : ℝ → ℝ → M → M
  station_smooth : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
    (fun p : ℝ × M => stationFlow p.1 p.2)
  axial_smooth : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Coord5)) 𝓘(ℝ, Coord5) ∞
    (fun p : (ℝ × ℝ) × M => axialFlow p.1.1 p.1.2 p.2)
  station_zero : ∀ p, stationFlow 0 p = p
  station_add : ∀ s t p, stationFlow (s + t) p = stationFlow s (stationFlow t p)
  axial_zero : ∀ p, axialFlow 0 0 p = p
  axial_add : ∀ a₁ a₂ b₁ b₂ p,
    axialFlow (a₁ + b₁) (a₂ + b₂) p = axialFlow a₁ a₂ (axialFlow b₁ b₂ p)
  axial_period₁ : ∀ θ₁ θ₂ p, axialFlow (θ₁ + 2 * Real.pi) θ₂ p = axialFlow θ₁ θ₂ p
  axial_period₂ : ∀ θ₁ θ₂ p, axialFlow θ₁ (θ₂ + 2 * Real.pi) p = axialFlow θ₁ θ₂ p
  flow_comm : ∀ s θ₁ θ₂ p,
    stationFlow s (axialFlow θ₁ θ₂ p) = axialFlow θ₁ θ₂ (stationFlow s p)
  station_isom : ∀ s p u v,
    g.form (stationFlow s p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (stationFlow s) p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (stationFlow s) p v) = g.form p u v
  axial_isom : ∀ θ₁ θ₂ p u v,
    g.form (axialFlow θ₁ θ₂ p)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axialFlow θ₁ θ₂) p u)
      (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (axialFlow θ₁ θ₂) p v) = g.form p u v
  /-- Infinitesimal stationary Killing vector field `T`. -/
  T : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) M
  /-- First axial Killing vector field `Φ₁`. -/
  Φ₁ : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) M
  /-- Second axial Killing vector field `Φ₂`. -/
  Φ₂ : PseudoRiemannianMetric.TangentField 𝓘(ℝ, Coord5) M
  T_gen : ∀ p, T p = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun s => stationFlow s p) 0 (1 : ℝ)
  Φ₁_gen : ∀ p, Φ₁ p = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => axialFlow θ 0 p) 0 (1 : ℝ)
  Φ₂_gen : ∀ p, Φ₂ p = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (fun θ => axialFlow 0 θ p) 0 (1 : ℝ)
  T_killing : g.toPseudoRiemannianMetric.IsIntrinsicKillingOn T Set.univ
  Φ₁_killing : g.toPseudoRiemannianMetric.IsIntrinsicKillingOn Φ₁ Set.univ
  Φ₂_killing : g.toPseudoRiemannianMetric.IsIntrinsicKillingOn Φ₂ Set.univ
  /-- Inner radius of the stationary asymptotically flat end chart. -/
  R_end : ℝ
  R_end_pos : 0 < R_end
  /-- Positive differentiated falloff exponent `α > 0`. -/
  α_decay : ℝ
  α_decay_pos : 0 < α_decay
  /-- Smooth asymptotically Cartesian end chart `ℝ × {r > R_end} → M`. -/
  endChart : Coord5 → M
  endChart_smooth : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ endChart (endDomain R_end)
  endChart_inj : Set.InjOn endChart (endDomain R_end)
  endChart_open : IsOpen (endChart '' endDomain R_end)
  endChart_station : ∀ s x, R_end < spatialRadius x →
    endChart (timeShift5 s x) = stationFlow s (endChart x)
  endChart_axial : ∀ θ₁ θ₂ x, R_end < spatialRadius x →
    endChart (axialRot5 θ₁ θ₂ x) = axialFlow θ₁ θ₂ (endChart x)
  endChart_decay : ∀ i j : Fin 5,
    SmoothAsymptoticDecay α_decay R_end fun x =>
      g.form (endChart x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endChart x (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endChart x (Pi.single j 1))
      - minkowski5 i j
  end_T_futureTimelike : ∀ p ∈ endChart '' endDomain R_end,
    g.form p (T p) (T p) < 0 ∧ g.form p (timeOrient.field p) (T p) < 0
  /-- `U(1)²`-invariant (not `ℝ_t`-invariant) acausal partial Cauchy hypersurface `Σ`
  with compact core and interior boundary on `ℋ⁺`. -/
  slice : Set M
  slice_axial : ∀ θ₁ θ₂, ∀ p ∈ slice, axialFlow θ₁ θ₂ p ∈ slice
  slice_acausal : ∀ p ∈ slice, ∀ q ∈ slice, timeOrient.Causal p q → p = q
  slice_compact_core : IsCompact (closure (slice \ (endChart '' endDomain R_end)))
  slice_meets_orbits : ∀ p ∈ timeOrient.chronologicalPast (endChart '' endDomain R_end) ∩
      timeOrient.chronologicalFuture (endChart '' endDomain R_end),
    ∃! s : ℝ, stationFlow s p ∈ slice
  /-- Compact connected 3D cross-section `H = Σ ∩ ℋ⁺` of the future Killing horizon. -/
  H : Type
  [topH : TopologicalSpace H]
  [compactH : CompactSpace H]
  [connH : ConnectedSpace H]
  [t2H : T2Space H]
  horizonEmb : H → M
  horizonEmb_inducing : Topology.IsInducing horizonEmb
  horizonEmb_inj : Function.Injective horizonEmb
  horizonEmb_range : Set.range horizonEmb =
    slice ∩ (frontier (timeOrient.chronologicalPast (endChart '' endDomain R_end) ∩
      timeOrient.chronologicalFuture (endChart '' endDomain R_end)) ∩
      timeOrient.chronologicalFuture (endChart '' endDomain R_end))
  /-- Horizon angular velocities `(Ω₁, Ω₂)` in `K_H = T + Ω₁ Φ₁ + Ω₂ Φ₂`. -/
  Ω₁ : ℝ
  Ω₂ : ℝ
  /-- Constant nonnegative surface gravity `κ ≥ 0` (`κ > 0` nondegenerate, `κ = 0` degenerate). -/
  κ : ℝ
  κ_nonneg : 0 ≤ κ
  horizon_null : ∀ q : H,
    let p := horizonEmb q
    let K := T p + Ω₁ • Φ₁ p + Ω₂ • Φ₂ p
    K ≠ 0 ∧ g.form p K K = 0
  horizon_surfaceGravity : ∀ q : H,
    let p := horizonEmb q
    let K_norm : M → ℝ := fun x =>
      let Kx := T x + Ω₁ • Φ₁ x + Ω₂ • Φ₂ x
      g.form x Kx Kx
    ∀ v : TangentSpace 𝓘(ℝ, Coord5) p,
      mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, ℝ) K_norm p v =
        -2 * κ * g.form p (T p + Ω₁ • Φ₁ p + Ω₂ • Φ₂ p) v
  /-- Primitive stabilizer lattice vectors `(v_L, v_R)` at the two endpoints of the
  cohomogeneity-one `T²` orbit interval of `H`. -/
  v_L : ℤ × ℤ
  v_R : ℤ × ℤ
  horizon_torus : CohomogeneityOneTorusHorizon H v_L v_R
  /-- On regular interior orbits away from the rotation axes (`Φ₁, Φ₂` linearly independent),
  the `2 × 2` axial Gram block is positive definite and the `3 × 3` Killing Gram matrix has
  strictly negative determinant. -/
  regular_orbit_gram : ∀ p ∈ timeOrient.chronologicalPast (endChart '' endDomain R_end) ∩
      timeOrient.chronologicalFuture (endChart '' endDomain R_end),
    (∀ c : Fin 2 → ℝ, c 0 • Φ₁ p + c 1 • Φ₂ p = 0 → c = 0) →
    (∀ c : Fin 2 → ℝ, c ≠ 0 →
      0 < g.form p (c 0 • Φ₁ p + c 1 • Φ₂ p) (c 0 • Φ₁ p + c 1 • Φ₂ p)) ∧
    (Matrix.of fun i j : Fin 3 =>
      let K : Fin 3 → TangentSpace 𝓘(ℝ, Coord5) p := ![T p, Φ₁ p, Φ₂ p]
      g.form p (K i) (K j)).det < 0

attribute [instance]
  SmoothVacuumBlackHoleExterior.topM
  SmoothVacuumBlackHoleExterior.t2M
  SmoothVacuumBlackHoleExterior.chartM
  SmoothVacuumBlackHoleExterior.manM
  SmoothVacuumBlackHoleExterior.topH
  SmoothVacuumBlackHoleExterior.compactH
  SmoothVacuumBlackHoleExterior.connH
  SmoothVacuumBlackHoleExterior.t2H

namespace SmoothVacuumBlackHoleExterior

/-- The stationary asymptotically flat end `ℳ_ext`. -/
def endRegion (S : SmoothVacuumBlackHoleExterior) : Set S.M :=
  S.endChart '' endDomain S.R_end

/-- Domain of outer communications `ℰ = I⁻(ℳ_ext) ∩ I⁺(ℳ_ext)`. -/
def exterior (S : SmoothVacuumBlackHoleExterior) : Set S.M :=
  S.timeOrient.chronologicalPast S.endRegion ∩ S.timeOrient.chronologicalFuture S.endRegion

/-- Future event horizon `ℋ⁺ = ∂ℰ ∩ I⁺(ℳ_ext)`. -/
def futureHorizon (S : SmoothVacuumBlackHoleExterior) : Set S.M :=
  frontier S.exterior ∩ S.timeOrient.chronologicalFuture S.endRegion

end SmoothVacuumBlackHoleExterior

end

end TruthMines.Results.VacuumBlackLensNonexistence
