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

/-- Finite-energy fields that solve the Boussinesq system up to a residual `f` in the momentum
equation and a residual `g` in the transport equation. No bound on spatial derivatives is
required. -/
structure IsApproximateSolution (T : ℝ) (u : ℝ → Plane → Plane) (θ p : ℝ → Plane → ℝ)
    (f : ℝ → Plane → Plane) (g : ℝ → Plane → ℝ) : Prop where
  continuousOn_u : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ)
  continuousOn_θ : ContinuousOn (Function.uncurry θ) (Icc 0 T ×ˢ univ)
  contDiffOn_u : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo 0 T ×ˢ univ)
  contDiffOn_θ : ContDiffOn ℝ 1 (Function.uncurry θ) (Ioo 0 T ×ˢ univ)
  contDiff_p : ∀ t ∈ Ioo 0 T, ContDiff ℝ 1 (p t)
  bound_u : ∃ C, ∀ t ∈ Icc 0 T, ∀ x, ‖u t x‖ ≤ C
  energy : ∃ C, ∀ t ∈ Icc 0 T, Integrable (fun x => ‖u t x‖ ^ 2) ∧
    Integrable (fun x => θ t x ^ 2) ∧ (∫ x, ‖u t x‖ ^ 2) ≤ C ∧ (∫ x, θ t x ^ 2) ≤ C
  pressure : ∃ C, ∀ t ∈ Ioo 0 T, Integrable (fun x => ‖fderiv ℝ (p t) x‖ ^ 2) ∧
    (∫ x, ‖fderiv ℝ (p t) x‖ ^ 2) ≤ C
  div_free : ∀ t ∈ Ioo 0 T, ∀ x, divergence (u t) x = 0
  momentum : ∀ t ∈ Ioo 0 T, ∀ x,
    deriv (fun s => u s x) t + fderiv ℝ (u t) x (u t x) + gradient (p t) x = θ t x • e₂ + f t x
  transport : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s => θ s x) t + fderiv ℝ (θ t) x (u t x) = g t x

/-- A regular solution has zero residual. -/
theorem IsRegularSolution.isApproximateSolution {T : ℝ} {u : ℝ → Plane → Plane}
    {θ p : ℝ → Plane → ℝ} (h : IsRegularSolution T u θ p) :
    IsApproximateSolution T u θ p 0 0 where
  continuousOn_u := h.continuousOn_u
  continuousOn_θ := h.continuousOn_θ
  contDiffOn_u := h.contDiffOn_u
  contDiffOn_θ := h.contDiffOn_θ
  contDiff_p := h.contDiff_p
  bound_u := h.bound_u
  energy := h.energy
  pressure := h.pressure
  div_free := h.div_free
  momentum := fun t ht x => by simpa using h.momentum t ht x
  transport := fun t ht x => by simpa using h.transport t ht x

/-- The squared size of the residuals. -/
noncomputable def residualDensity (f : ℝ → Plane → Plane) (g : ℝ → Plane → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  ‖f t x‖ ^ 2 + g t x ^ 2

end TruthMines.BoussinesqPlaneBlowup
