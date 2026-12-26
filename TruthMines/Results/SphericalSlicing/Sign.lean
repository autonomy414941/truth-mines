module

public import TruthMines.Results.SphericalSlicing.Statement
public import TruthMines.Results.SphericalSlicing.Compression
public import TruthMines.Results.ReciprocalIsotropy.Gaussian
public import Mathlib.Basic.Real.Sign

/-!
# Hemisphere tests and the Gaussian first absolute moment
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[fun_prop] lemma measurable_sign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)

lemma sign_bound (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h|h|h <;> simp [h]

lemma sign_mul_eq_abs (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h|rfl|h
  · rw [Real.sign_of_neg h, neg_one_mul, abs_of_neg h]
  · simp
  · rw [Real.sign_of_pos h, one_mul, abs_of_pos h]

lemma sign_scale {r : ℝ} (hr : 0 < r) (s : ℝ) : Real.sign (r*s) = Real.sign s := by
  rcases lt_trichotomy s 0 with h|rfl|h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hr h)]
  · simp
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hr h)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

open ReciprocalIsotropy

lemma gauss_pos {f : ℝ → ℝ} (hi : Integrable f N) (hp : ∀ t, t ≠ 0 → 0 < f t) :
    0 < ∫ t, f t ∂N := by
  have hn : ∀ᵐ t ∂N, t ≠ 0 :=
    ae_iff.mpr (gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp))
  rw [integral_pos_iff_support_of_nonneg_ae (hn.mono fun t ht => (hp t ht).le) hi]
  have he := (ae_iff_prob_eq_one (by measurability : Measurable fun t : ℝ => t ≠ 0)).mp hn
  exact lt_of_lt_of_le (by rw [he]; exact zero_lt_one)
    (measure_mono (show {t : ℝ | t ≠ 0} ⊆ Function.support f from fun t ht => (hp t ht).ne'))

lemma moment_pos : 0 < moment :=
  gauss_pos IsGaussian.integrable_id.abs fun _ ht => abs_pos.mpr ht

lemma inner_unit {x : E} (hx : ‖x‖ = 1) : (γ).map (fun h => ⟪x,h⟫) = N := by
  simp [map_inner, hx]

lemma abs_inner (x : E) : (∫ h, |⟪x,h⟫| ∂γ) = ‖x‖ * moment := by
  by_cases hx : x = 0
  · simp [hx]
  have H := integral_map (μ := γ) (φ := fun h => ⟪NormedSpace.normalize x,h⟫)
    (f := fun t : ℝ => |t|) (by fun_prop) (by fun_prop)
  rw [inner_unit (NormedSpace.norm_normalize hx)] at H
  rw [moment, H, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  dsimp only
  rw [← abs_of_nonneg (norm_nonneg x), ← abs_mul, ← real_inner_smul_left,
    NormedSpace.norm_smul_normalize]

lemma signed_inner (y : E) {x : E} (hx : x ≠ 0) :
    (∫ h, ⟪y,h⟫ * Real.sign ⟪x,h⟫ ∂γ) = moment * ⟪y,x⟫ / ‖x‖ := by
  rw [gaussian_regression y hx measurable_sign (K := 1) (fun t => by simpa using sign_bound t)]
  simp_rw [mul_comm _ (Real.sign _), sign_mul_eq_abs, abs_inner]
  have := norm_pos_iff.mpr hx
  field_simp

end TruthMines.SphericalSlicing
