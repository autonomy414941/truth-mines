module

public import TruthMines.Results.SphericalSlicing.Mass

/-!
# A signed averaging operator along a line
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def integrand (f : E → ℝ) (ε : ℝ) (k j : ℕ) (x y : E) :=
  ⟪x,y⟫ * coat f y * profile k j (‖y - ⟪x,y⟫ • x‖ / ε)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

def smooth (f : E → ℝ) (ε : ℝ) (k j : ℕ) (x : E) :=
  ∫ y, integrand f ε k j x y ∂γ

namespace OddTest

variable {f : E → ℝ} (hf : OddTest f) {x : E} (ε : ℝ) (k j : ℕ)
include hf

lemma measurable_smooth : Measurable (smooth f ε k j) := by
  have := hf.continuous.measurable
  apply measurable_integral
  unfold Function.uncurry integrand coat
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma integrand_bound (x y : E) : ‖integrand f ε k j x y‖ ≤ |⟪x,y⟫| := by
  rw [integrand, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (profile_pos ..)]
  exact (mul_le_of_le_one_right (by positivity) (profile_le_one ..)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (hf.coat_bound y))

lemma integrable_integrand (x : E) : Integrable (integrand f ε k j x) γ := by
  have := hf.continuous.measurable
  refine (ReciprocalIsotropy.inner_gaussian x).integrable.abs.mono'
    (by apply Measurable.aestronglyMeasurable; unfold integrand coat; fun_prop)
    (ae_of_all _ fun y => ?_)
  exact hf.integrand_bound ε k j x y

lemma smooth_bound (hx : ‖x‖ = 1) : |smooth f ε k j x| ≤ moment := by
  rw [← Real.norm_eq_abs, ← one_mul moment, ← hx, ← abs_inner]
  refine norm_integral_le_of_norm_le (ReciprocalIsotropy.inner_gaussian x).integrable.abs
    (ae_of_all _ fun y => ?_)
  exact hf.integrand_bound ε k j x y

lemma smooth_succ (x : E) :
    smooth f ε (k+1) j x = smooth f ε k j x - smooth f ε k (j+1) x := by
  unfold smooth
  rw [← integral_sub (hf.integrable_integrand ..) (hf.integrable_integrand ..)]
  exact integral_congr_ae (ae_of_all _ fun y => by simp only [integrand, profile_succ, mul_sub])

end OddTest

variable {n : ℕ}

omit [MeasurableSpace E] [BorelSpace E] in
lemma model_isometry (hd : Module.finrank ℝ E = n) : Nonempty (Model n ≃ₗᵢ[ℝ] E) := by
  subst n
  exact ⟨(stdOrthonormalBasis ℝ E).repr.symm⟩

lemma model_split (hd : Module.finrank ℝ E = n+1) {x : E} (hx : ‖x‖ = 1) :
    ∃ J : Model n ≃ₗᵢ[ℝ] (ℝ ∙ x)ᗮ,
      (Measure.prod N (stdGaussian (Model n))).map
        (fun p : ℝ × Model n => p.1 • x + (↑(J p.2) : E)) = γ := by
  have : Fact (Module.finrank ℝ E = n+1) := ⟨hd⟩
  have hx' := norm_ne_zero_iff.mp (by rw [hx]; norm_num : ‖x‖ ≠ 0)
  obtain ⟨J⟩ := model_isometry (Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := n) hx')
  refine ⟨J, ?_⟩
  have H := Measure.map_prod_map N (stdGaussian (Model n)) measurable_id J.continuous.measurable
  rw [Measure.map_id, stdGaussian_map] at H
  have h := split_gaussian hx
  rw [H, Measure.map_map (by fun_prop) (by fun_prop)] at h
  exact h

end TruthMines.SphericalSlicing
