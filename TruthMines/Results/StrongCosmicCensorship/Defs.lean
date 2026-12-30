module

public import TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4

public import TruthMines.Results.StrongCosmicCensorship.Statement.Defs

public import TruthMines.Results.BlackHoleUniqueness.IntrinsicVacuumRealization
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Low-Regularity `C⁰ ∩ W^{1,p}_{loc}` Lorentzian Extensions and Non-PP-Wave Curvature Obstructions

Core geometric definitions for four-dimensional low-regularity Sobolev inextendibility (`2 < p < ∞`)
and non-special-holonomy expanding polarized `G₂`-symmetric pure-vacuum Sobolev extension spectra:

* Intrinsic continuous index-one Lorentzian metrics (`ContinuousLorentzianMetric4`) on arbitrary
  smooth four-manifolds `M_ext`, chart component matrices (`cMetricInChart4`), and distributional
  `W^{1,p}_{loc}` weak partial derivatives (`HasWeakChartDerivativesInLpLoc4`).
* Proper `C⁰` and `C⁰ ∩ W^{1,p}_{loc}` Lorentzian extensions (`IsProperC0Extension4`,
  `IsProperC0W1pLocExtension4`) into arbitrary connected Hausdorff smooth four-manifolds with no
  symmetry and no field equation assumed on the extension, future timelike boundaries
  (`futureBoundary4`), future Sobolev extendibility (`IsFutureC0W1pLocExtendible4`), and the future
  Sobolev extension spectrum (`futureSobolevSpectrum4`).
* Lowered coordinate Riemann curvature (`loweredRiemann4`, matching the exact slot order
  `g(R(∂_a, ∂_b) ∂_c, ∂_d)` of `CurvatureOperator.loweredRiemann`), the Euclidean Frobenius norm on
  `4 × 4` bivectors (`bivectorFrobSq4`), and
  shifted Lipschitz-graph curvature integrals (`shiftedCurvatureIntegral4`, explicitly defined as a
  chart-coordinate Euclidean component sum).
* Four-dimensional expanding polarized `G₂`-symmetric coordinate metrics in local Szekeres
  double-null form (`polarizedSzekeresMetric4`, with transverse area `3 + u + v` increasing
  strictly to the future in both null directions rather than focusing to zero as in a plane-wave
  collision interaction region), instantiated in `PolarizedSzekeresVacuum.lean` for
  Euler–Poisson–Darboux kernel superpositions with trivial lowered Riemann bivector kernel
  (`polarizedSzekeresVacuum_riemannBivector_ker_trivial`).
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Bundle MeasureTheory
open scoped Manifold ContDiff Topology

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldVacuum

local notation "I₄" => 𝓘(ℝ, Vec4)











/-- Spatial three-space `ℝ³` and insertion `(y₀, y') ↦ (y₀, y'₀, y'₁, y'₂) ∈ ℝ⁴`. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

export TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4 (joinTimeSpatial4)

/-- Squared Euclidean Frobenius norm `∑_{μ,ν} (W_{μν})²` of a `4 × 4` matrix / bivector `W`. -/
def bivectorFrobSq4 (W : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, (W μ ν) ^ 2

/-- Shifted-graph Riemann curvature integral below a Lipschitz boundary graph `y₀ = f(y')`:
`ℐ_{T,χ}(τ) = ∫_{y' ∈ ℝ³} χ(y') (∫_{s ∈ (τ, τ₀)} ∑_{a,b,c,d} T(f(y')-s, y')_{abcd} R̃_{abcd}(f(y')-s, y') ds) dy'`.
Note that the inner sum over `a, b, c, d : Fin 4` is an explicit chart-coordinate Euclidean
component sum against an arbitrary `4`-index test array `T_test`, not a `g_chart`-raised metric
contraction. -/
def shiftedCurvatureIntegral4
    (g_chart : Sym2Field4)
    (T_test : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (f : Vec3 → ℝ) (χ : Vec3 → ℝ) (τ₀ τ : ℝ) : ℝ :=
  ∫ y' : Vec3, χ y' *
    (∫ s in Set.Ioo τ τ₀,
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        T_test (joinTimeSpatial4 (f y' - s) y') a b c d *
          loweredRiemann4 g_chart (joinTimeSpatial4 (f y' - s) y') a b c d)


end TruthMines.StrongCosmicCensorship
