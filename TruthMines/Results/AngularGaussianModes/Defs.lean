module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TruthMines.Results.AngularGaussianModes.Statement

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

@[expose] public section

open MeasureTheory Set

namespace TruthMines.Results.AngularGaussianModes

lemma unitSphere_eq_metric_sphere (d : ℕ) :
    unitSphere d = Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  ext y
  simp [unitSphere]

lemma radialMoment_eq_radialIntegral (j : ℕ) (b : ℝ) :
    radialMoment j b = radialIntegral j 1 b := by
  unfold radialMoment radialIntegral
  congr 1
  funext r
  ring_nf

lemma esagNormConst_pos {d : ℕ} (α : ℝ) {V : Matrix (Fin d) (Fin d) ℝ} (hdet : 0 < V.det) :
    0 < esagNormConst d α V := by
  unfold esagNormConst
  have h2pi : 0 < 2 * Real.pi := by positivity
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos h2pi _) (Real.rpow_pos_of_pos hdet _))
    (Real.exp_pos _)

lemma esagDensity_eq_const_mul_radialIntegral {d : ℕ} (α : ℝ) (e : EuclideanSpace ℝ (Fin d))
    (V : Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    esagDensity α e V y =
      esagNormConst d α V *
        radialIntegral (d - 1) (dotProduct y.ofLp (V⁻¹.mulVec y.ofLp)) (α * inner ℝ e y) :=
  rfl

lemma mem_transverseSubspace_iff {d : ℕ} (e u : EuclideanSpace ℝ (Fin d)) :
    u ∈ transverseSubspace e ↔ inner ℝ e u = 0 := by
  unfold transverseSubspace
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]

end TruthMines.Results.AngularGaussianModes

end
