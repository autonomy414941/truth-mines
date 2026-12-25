module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.LocalExtr

/-!
# Statements for the ESAG Modes and Extrema Classification

Core definitions of the exact Elliptically Symmetric Angular Gaussian (ESAG) surface density on
`S^{d-1}`, radial Gaussian moments, critical thresholds, transverse eigenspaces, latitude spheres,
and the bundled extrema classification and supercritical saddle refutation claim.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set

namespace TruthMines.Results.AngularGaussianModes

/-- The unit sphere `S^{d-1}` in `EuclideanSpace ℝ (Fin d)`. -/
def unitSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ‖y‖ = 1}

/-- Two-parameter tilted radial Gaussian integral
`∫_{r > 0} r^j exp(-D r^2 / 2 + b r) dr`. -/
noncomputable def radialIntegral (j : ℕ) (D b : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), r ^ j * Real.exp (-D * r ^ 2 / 2 + b * r)

/-- Radial Gaussian moment `M_j(b) = ∫_{r > 0} r^j exp(-r^2 / 2 + b r) dr`. -/
noncomputable def radialMoment (j : ℕ) (b : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), r ^ j * Real.exp (-(r ^ 2) / 2 + b * r)

/-- Critical threshold `H_d(b) = M_{d+1}(b) / (d * M_{d-1}(b))`. -/
noncomputable def criticalThreshold (d : ℕ) (b : ℝ) : ℝ :=
  radialMoment (d + 1) b / ((d : ℝ) * radialMoment (d - 1) b)

/-- Meridian radial integral `J_j(t, a) = ∫_{r > 0} r^j exp(-(a + (1 - a) t^2) r^2 / 2 + α t r) dr`. -/
noncomputable def meridianIntegral (j : ℕ) (α a t : ℝ) : ℝ :=
  radialIntegral j (a + (1 - a) * t ^ 2) (α * t)

/-- Unnormalized meridian density `F_a(t) = J_{d-1}(t, a)`. -/
noncomputable def meridianProfile (d : ℕ) (α a t : ℝ) : ℝ :=
  meridianIntegral (d - 1) α a t

/-- Exact ESAG normalizing constant `C = (2π)^(-d/2) (det V)^(-1/2) exp(-α^2 / 2)`. -/
noncomputable def esagNormConst (d : ℕ) (α : ℝ) (V : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * (V.det) ^ (-(1 : ℝ) / 2) * Real.exp (-(α ^ 2) / 2)

/-- Exact ESAG surface density (valid as the angular density on `unitSphere d` under
`IsESAGParams α e V`), defined directly by the radial Gaussian integral
`C ∫_{r > 0} r^(d-1) exp(-(y^T V⁻¹ y) r^2 / 2 + α ⟨e, y⟩ r) dr`. -/
noncomputable def esagDensity {d : ℕ} (α : ℝ) (e : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  esagNormConst d α V *
    ∫ r in Set.Ioi (0 : ℝ),
      r ^ (d - 1) * Real.exp (-(dotProduct y.ofLp (V⁻¹.mulVec y.ofLp)) * r ^ 2 / 2 + α * inner ℝ e y * r)

/-- Transverse orthogonal complement `e⊥ ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def transverseSubspace {d : ℕ} (e : EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin d))))ᗮ

/-- Transverse eigenspace `E_ρ = {u ∈ e⊥ : V u = ρ u}`. -/
def transverseEigenspace {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | inner ℝ e u = 0 ∧ V.mulVec u.ofLp = ρ • u.ofLp}

/-- Predicate that `ρ` is an eigenvalue of `V` restricted to `e⊥`. -/
def IsTransverseEigenvalue {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (e : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ u ∈ transverseEigenspace V e ρ

/-- Largest transverse eigenvalue `ρ_max` of `V` restricted to `e⊥`. -/
noncomputable def maxTransverseEigval {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (e : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {ρ : ℝ | IsTransverseEigenvalue V e ρ}

/-- Smallest transverse eigenvalue `ρ_min` of `V` restricted to `e⊥`. -/
noncomputable def minTransverseEigval {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (e : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {ρ : ℝ | IsTransverseEigenvalue V e ρ}

/-- Latitude sphere `{t e + √(1 - t^2) u : u ∈ E_ρ, ‖u‖ = 1}` over the transverse eigenspace
`E_ρ`. -/
def latitudeSphere {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (e : EuclideanSpace ℝ (Fin d)) (ρ t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∃ u : EuclideanSpace ℝ (Fin d),
    u ∈ transverseEigenspace V e ρ ∧ ‖u‖ = 1 ∧ y = t • e + Real.sqrt (1 - t ^ 2) • u}

/-- Bundled ESAG model assumptions: dimension `d ≥ 2`, positive mean norm `α > 0`, unit mean axis
`‖e‖ = 1`, symmetric positive definite covariance matrix `V` satisfying `V e = e` and `det V = 1`. -/
structure IsESAGParams {d : ℕ} (α : ℝ) (e : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) : Prop where
  dim_ge_two : 2 ≤ d
  alpha_pos : 0 < α
  axis_unit : ‖e‖ = 1
  cov_posDef : V.PosDef
  cov_axis : V.mulVec e.ofLp = e.ofLp
  cov_det : V.det = 1

/-- Complete bundled statement of the ESAG threshold ordering, global unimodality, complete
classification of all local and global extrema on `S^{d-1}`, full supercritical saddle refutation
of Paine–Preston–Tsagris–Wood (2018) Proposition 1(ii), and non-vacuity witnesses for `d ≥ 2` and
the supercritical regime `d ≥ 3`. -/
def AngularGaussianModesClassificationStatement : Prop :=
  (∀ (d : ℕ) (α : ℝ) (e : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ),
    IsESAGParams α e V →
      -- (a) Critical threshold ordering: 0 < H_d(-α) < 1 < H_d(α)
      (0 < criticalThreshold d (-α) ∧
        criticalThreshold d (-α) < 1 ∧
        1 < criticalThreshold d α) ∧
      -- (b) Every local maximum is global, and every local minimum is global
      ((∀ y ∈ unitSphere d,
          IsLocalMaxOn (esagDensity α e V) (unitSphere d) y →
            IsMaxOn (esagDensity α e V) (unitSphere d) y) ∧
        (∀ y ∈ unitSphere d,
          IsLocalMinOn (esagDensity α e V) (unitSphere d) y →
            IsMinOn (esagDensity α e V) (unitSphere d) y)) ∧
      -- (c) Complete classification of maximizer and minimizer sets
      (({y ∈ unitSphere d | IsMaxOn (esagDensity α e V) (unitSphere d) y} = {e} ↔
          maxTransverseEigval V e ≤ criticalThreshold d α) ∧
        (criticalThreshold d α < maxTransverseEigval V e →
          ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧
            {y ∈ unitSphere d | IsMaxOn (esagDensity α e V) (unitSphere d) y} =
              latitudeSphere V e (maxTransverseEigval V e) t) ∧
        ({y ∈ unitSphere d | IsMinOn (esagDensity α e V) (unitSphere d) y} = {-e} ↔
          criticalThreshold d (-α) ≤ minTransverseEigval V e) ∧
        (minTransverseEigval V e < criticalThreshold d (-α) →
          ∃! t : ℝ, t ∈ Set.Ioo (-1 : ℝ) 0 ∧
            {y ∈ unitSphere d | IsMinOn (esagDensity α e V) (unitSphere d) y} =
              latitudeSphere V e (minTransverseEigval V e) t)) ∧
      -- (d) Unconditional non-minimality at e and full supercritical saddle refutation
      (¬ IsLocalMinOn (esagDensity α e V) (unitSphere d) e ∧
        (criticalThreshold d α < maxTransverseEigval V e →
          ¬ IsLocalMinOn (esagDensity α e V) (unitSphere d) e ∧
          ¬ IsLocalMaxOn (esagDensity α e V) (unitSphere d) e ∧
          ∀ ε > 0,
            (∃ y₁ ∈ unitSphere d, dist y₁ e < ε ∧ esagDensity α e V e < esagDensity α e V y₁) ∧
            (∃ y₂ ∈ unitSphere d, dist y₂ e < ε ∧ esagDensity α e V y₂ < esagDensity α e V e)))) ∧
  -- Explicit non-vacuity of ESAG parameters (d ≥ 2) and supercritical counterexamples (d ≥ 3)
  (∀ (d : ℕ) (α : ℝ), 2 ≤ d → 0 < α →
    ∃ (e : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ), IsESAGParams α e V) ∧
  (∀ (d : ℕ) (α : ℝ), 3 ≤ d → 0 < α →
    ∃ (e : EuclideanSpace ℝ (Fin d)) (V : Matrix (Fin d) (Fin d) ℝ),
      IsESAGParams α e V ∧ criticalThreshold d α < maxTransverseEigval V e)

/-- Claim alias for the complete ESAG modes and extrema classification theorem. -/
def Claim.angularGaussianModesClassification_proved : Prop :=
  AngularGaussianModesClassificationStatement

end TruthMines.Results.AngularGaussianModes

end
