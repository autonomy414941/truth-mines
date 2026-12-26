module

public import TruthMines.Results.PhaseOverlap.Gram

/-!
# Splitting a Gaussian along an axis

We use the same coordinates for the transform of a hemisphere and for
the resulting approximate identity on odd functions.
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma residual_sq {x : E} (hx : ‖x‖ = 1) (y : E) :
    ‖y - ⟪x,y⟫ • x‖ ^ 2 = ‖y‖ ^ 2 - ⟪x,y⟫ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hx, mul_one, sq_abs,
    real_inner_smul_right, real_inner_comm x y]
  ring

lemma axis_inner {x : E} (hx : ‖x‖ = 1) (c : ℝ) (w : (ℝ ∙ x)ᗮ) :
    ⟪x, c • x + (w : E)⟫ = c := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hx, one_pow, mul_one, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property, add_zero]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

theorem split_gaussian {x : E} (hx : ‖x‖ = 1) :
    (Measure.prod N (stdGaussian (ℝ ∙ x)ᗮ)).map
        (fun p : ℝ × (ℝ ∙ x)ᗮ => p.1 • x + (p.2 : E)) = γ := by
  let V := (ℝ ∙ x)ᗮ
  apply Measure.ext_of_charFun
  ext1 t
  let u := V.orthogonalProjectionOnto t
  have h (c : ℝ) (w : V) :
      ⟪c • x + (w : E), t⟫ = ⟪x,t⟫ * c + ⟪w,u⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_comm u w,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      real_inner_comm t (w : E), mul_comm c]
  have hu : ‖u‖ ^ 2 = ‖t‖ ^ 2 - ⟪x,t⟫ ^ 2 := by
    change ‖(u : E)‖ ^ 2 = _
    rw [show (u : E) = V.starProjection t by rfl, Submodule.starProjection_orthogonal_val,
      Submodule.starProjection_unit_singleton ℝ hx, residual_sq hx]
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [h, Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun c : ℝ => Complex.exp (⟪x,t⟫ * c * Complex.I))
      (fun w : V => Complex.exp (⟪w,u⟫ * Complex.I)),
    ← charFun_apply_real, ← charFun_apply, charFun_gaussianReal, charFun_stdGaussian,
    charFun_stdGaussian, ← Complex.exp_add]
  rw [← Complex.ofReal_pow ‖u‖, hu]
  congr 1
  push_cast
  ring

end TruthMines.SphericalSlicing
