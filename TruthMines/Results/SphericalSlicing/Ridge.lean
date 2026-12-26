module

public import TruthMines.Results.SphericalSlicing.Sign

/-!
# An exact hemisphere transform

A damped linear ridge in the Gaussian normal transforms to an inverse
square root kernel in the distance from the axis.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ridge (r : ℝ) (h y : E) :=
  ((r ^ 2 + ‖y‖ ^ 2) / r ^ 3) * damp (r^2) ⟪y,h⟫ * ⟪y,h⟫

private lemma compressed_axis {v : E} (hv : ‖v‖ = 1) (ρ b : ℝ) (h : E) :
    ⟪ρ • v, compress v b h⟫ = b * ⟪ρ • v,h⟫ := by
  rw [compress, real_inner_smul_left, real_inner_smul_left, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hv]
  ring

private lemma norm_formula {x v y : E} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1)
    (hy : ‖y‖ • v = y) {r : ℝ} (hr : 0 < r) :
    ‖compress v (r / √(r^2 + ‖y‖^2)) x‖ =
      √(r^2 + ‖y - ⟪x,y⟫ • x‖^2) / √(r^2 + ‖y‖^2) := by
  have hc : ⟪x,y⟫ = ‖y‖ * ⟪v,x⟫ := by
    rw [← real_inner_smul_left, hy, real_inner_comm]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [compress_norm hv, div_pow, div_pow, sq_sqrt (by positivity),
    sq_sqrt (by positivity), hx, residual_sq hx, hc]
  field_simp
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

@[fun_prop] lemma measurable_ridge (r : ℝ) : Measurable (Function.uncurry (ridge (E := E) r)) := by
  unfold Function.uncurry ridge
  fun_prop

theorem ridge_identity {x : E} (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r) (y : E) :
    (∫ h, ridge r h y * Real.sign ⟪x,h⟫ ∂γ) =
      moment * ⟪x,y⟫ / √(r^2 + ‖y - ⟪x,y⟫ • x‖^2) := by
  by_cases hy : y = 0
  · simp [hy, ridge]
  let v := NormedSpace.normalize y
  let b := r / √(r^2 + ‖y‖^2)
  have hv : ‖v‖ = 1 := NormedSpace.norm_normalize hy
  have he : ‖y‖ • v = y := NormedSpace.norm_smul_normalize y
  have hb : 0 < b := by unfold b; positivity
  have hb' : b ^ 2 * (r^2 + ‖y‖^2) = r^2 := by
    rw [show b = _ from rfl, div_pow, sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hn := norm_formula hx hv he hr
  have hn' : compress v b x ≠ 0 := norm_pos_iff.mp (by dsimp only [b]; rw [hn]; positivity)
  have ha (t : E) : ⟪y,compress v b t⟫ = b * ⟪y,t⟫ := by
    simpa only [he] using compressed_axis hv ‖y‖ b t
  have H := integral_compress hv (sq_pos_of_pos hr) hb hb'
    (f := fun t => ⟪y,t⟫ * Real.sign ⟪x,t⟫) (by fun_prop)
  have h₁ (t : E) : ‖y‖ * ⟪v,t⟫ = ⟪y,t⟫ := by rw [← real_inner_smul_left, he]
  have h₂ (t : E) : ⟪x, compress v b t⟫ = ⟪compress v b x, t⟫ := compress_symm ..
  simp_rw [h₁, ha, h₂, mul_assoc b] at H
  rw [integral_const_mul, signed_inner y hn', ha, real_inner_comm x y] at H
  simp only [ridge, mul_assoc]
  rw [integral_const_mul, H]
  dsimp only [b]
  rw [hn]
  have hs : √(r^2 + ‖y‖^2) ^ 2 = r^2 + ‖y‖^2 := sq_sqrt (by positivity)
  field_simp
  rw [hs]

end TruthMines.SphericalSlicing
