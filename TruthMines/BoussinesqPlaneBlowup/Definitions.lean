import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The 2D inviscid Boussinesq equations on the plane

`u_t + u·∇u + ∇p = θ e₂`, `θ_t + u·∇θ = 0`, `div u = 0` on `ℝ²`.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace TruthMines.BoussinesqPlaneBlowup

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The upward unit vector. -/
noncomputable def e₂ : Plane := EuclideanSpace.single 1 1

/-- The divergence of a planar vector field. -/
noncomputable def divergence (w : Plane → Plane) (x : Plane) : ℝ :=
  ∑ i : Fin 2, (fderiv ℝ w x (EuclideanSpace.single i 1)) i

/-- Finite-energy classical solutions of the inviscid Boussinesq system on `[0, T] × ℝ²`.

The fields are continuous on `[0, T] × ℝ²` and `C¹` on `(0, T) × ℝ²`. The velocity and the first
spatial derivatives of `u` and `θ` are bounded, `∇θ` is Lipschitz in space uniformly in time, and
`u`, `θ`, `∇p` are square integrable uniformly in time. Every solution that is smooth with values
in `H^s` for all `s` belongs to this class. -/
structure IsRegularSolution (T : ℝ) (u : ℝ → Plane → Plane) (θ p : ℝ → Plane → ℝ) : Prop where
  continuousOn_u : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ)
  continuousOn_θ : ContinuousOn (Function.uncurry θ) (Icc 0 T ×ˢ univ)
  contDiffOn_u : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo 0 T ×ˢ univ)
  contDiffOn_θ : ContDiffOn ℝ 1 (Function.uncurry θ) (Ioo 0 T ×ˢ univ)
  contDiff_p : ∀ t ∈ Ioo 0 T, ContDiff ℝ 1 (p t)
  bound_u : ∃ C, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ C
  bound_fderiv_u : ∃ C, ∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ C
  bound_fderiv_θ : ∃ C, ∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (θ t) x‖ ≤ C
  lipschitz_fderiv_θ : ∃ K : NNReal, ∀ t ∈ Ioo 0 T, LipschitzWith K (fderiv ℝ (θ t))
  energy : ∃ C, ∀ t ∈ Icc 0 T, Integrable (fun x => ‖u t x‖ ^ 2) ∧
    Integrable (fun x => θ t x ^ 2) ∧ (∫ x, ‖u t x‖ ^ 2) ≤ C ∧ (∫ x, θ t x ^ 2) ≤ C
  pressure : ∃ C, ∀ t ∈ Ioo 0 T, Integrable (fun x => ‖fderiv ℝ (p t) x‖ ^ 2) ∧
    (∫ x, ‖fderiv ℝ (p t) x‖ ^ 2) ≤ C
  div_free : ∀ t ∈ Ioo 0 T, ∀ x, divergence (u t) x = 0
  momentum : ∀ t ∈ Ioo 0 T, ∀ x,
    deriv (fun s => u s x) t + fderiv ℝ (u t) x (u t x) + gradient (p t) x = θ t x • e₂
  transport : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s => θ s x) t + fderiv ℝ (θ t) x (u t x) = 0

end TruthMines.BoussinesqPlaneBlowup
