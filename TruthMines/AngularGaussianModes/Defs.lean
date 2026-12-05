import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Core Definitions for the Elliptically Symmetric Angular Gaussian (ESAG) Distribution

This module defines the exact ESAG density on the unit sphere `S^{d-1}` in
`EuclideanSpace ℝ (Fin d)` with zero proxies, directly from the radial Gaussian integral over
`Set.Ioi (0 : ℝ)`:

* `unitSphere d`: the unit sphere `{y : EuclideanSpace ℝ (Fin d) | ‖y‖ = 1}`;
* `radialIntegral j D b`: `∫ r in Set.Ioi 0, r ^ j * Real.exp (-D * r ^ 2 / 2 + b * r)`;
* `radialMoment j b`: `M_j(b) = ∫ r in Set.Ioi 0, r ^ j * Real.exp (-(r ^ 2) / 2 + b * r)`;
* `criticalThreshold d b`: `H_d(b) = M_{d+1}(b) / (d * M_{d-1}(b))`;
* `esagNormConst d α V`: `(2 * π) ^ (-d / 2) * (det V) ^ (-1 / 2) * exp (-α ^ 2 / 2)`;
* `esagDensity α e V y`: the exact surface density
  `C * ∫ r in Set.Ioi 0, r ^ (d - 1) * exp (-(y^T V⁻¹ y) r^2 / 2 + α ⟨e, y⟩ r)`;
* `transverseSubspace e`, `transverseEigenspace V e ρ`, `IsTransverseEigenvalue V e ρ`,
  `maxTransverseEigval V e`, `minTransverseEigval V e`, `latitudeSphere V e ρ t`;
* `IsESAGParams α e V`: the ESAG parameter assumptions `2 ≤ d`, `0 < α`, `‖e‖ = 1`, `V.PosDef`,
  `V *ᵥ e = e`, and `V.det = 1`.
-/

open MeasureTheory Set

namespace TruthMines.AngularGaussianModes

/-- The unit sphere `S^{d-1}` in `EuclideanSpace ℝ (Fin d)`. -/
def unitSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ‖y‖ = 1}

lemma unitSphere_eq_metric_sphere (d : ℕ) :
    unitSphere d = Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  ext y
  simp [unitSphere]

/-- Two-parameter tilted radial Gaussian integral
`∫_{r > 0} r^j exp(-D r^2 / 2 + b r) dr`. -/
noncomputable def radialIntegral (j : ℕ) (D b : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), r ^ j * Real.exp (-D * r ^ 2 / 2 + b * r)

/-- Radial Gaussian moment `M_j(b) = ∫_{r > 0} r^j exp(-r^2 / 2 + b r) dr`. -/
noncomputable def radialMoment (j : ℕ) (b : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), r ^ j * Real.exp (-(r ^ 2) / 2 + b * r)

lemma radialMoment_eq_radialIntegral (j : ℕ) (b : ℝ) :
    radialMoment j b = radialIntegral j 1 b := by
  unfold radialMoment radialIntegral
  congr 1
  funext r
  ring_nf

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

lemma esagNormConst_pos {d : ℕ} (α : ℝ) {V : Matrix (Fin d) (Fin d) ℝ} (hdet : 0 < V.det) :
    0 < esagNormConst d α V := by
  unfold esagNormConst
  have h2pi : 0 < 2 * Real.pi := by positivity
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hdet _))
    (Real.exp_pos _)

/-- Exact ESAG surface density (valid as the angular density on `unitSphere d` under
`IsESAGParams α e V`), defined directly by the radial Gaussian integral
`C ∫_{r > 0} r^(d-1) exp(-(y^T V⁻¹ y) r^2 / 2 + α ⟨e, y⟩ r) dr`. -/
noncomputable def esagDensity {d : ℕ} (α : ℝ) (e : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  esagNormConst d α V *
    ∫ r in Set.Ioi (0 : ℝ),
      r ^ (d - 1) * Real.exp (-(dotProduct y.ofLp (V⁻¹.mulVec y.ofLp)) * r ^ 2 / 2 + α * inner ℝ e y * r)

lemma esagDensity_eq_const_mul_radialIntegral {d : ℕ} (α : ℝ) (e : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    esagDensity α e V y =
      esagNormConst d α V *
        radialIntegral (d - 1) (dotProduct y.ofLp (V⁻¹.mulVec y.ofLp)) (α * inner ℝ e y) :=
  rfl

/-- Transverse orthogonal complement `e⊥ ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def transverseSubspace {d : ℕ} (e : EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Submodule.span ℝ ({e} : Set (EuclideanSpace ℝ (Fin d))))ᗮ

lemma mem_transverseSubspace_iff {d : ℕ} (e u : EuclideanSpace ℝ (Fin d)) :
    u ∈ transverseSubspace e ↔ inner ℝ e u = 0 := by
  unfold transverseSubspace
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]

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

end TruthMines.AngularGaussianModes
