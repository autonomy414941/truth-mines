module

public import TruthMines.Results.ReciprocalIsotropy.Arrangement
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Independence.Integration

/-!
# Gaussian estimates and linear regression

One-dimensional integration gives an absolute half-moment of the reciprocal.
For two nonparallel normals a Gram–Schmidt step then controls the smaller
reciprocal by a product of two independent half-powers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Finset
open scoped RealInnerProductSpace

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

lemma inner_gaussian (u : E) : HasGaussianLaw (fun x => ⟪u, x⟫) γ :=
  IsGaussian.hasGaussianLaw_id.map_fun (innerSL ℝ u)

lemma inner_indep {u v : E} (h : ⟪u, v⟫ = 0) :
    IndepFun (fun x => ⟪u, x⟫) (fun x => ⟪v, x⟫) γ := by
  refine HasGaussianLaw.indepFun_of_covariance_eq_zero
    (IsGaussian.hasGaussianLaw_id.map_fun ((innerSL ℝ u).prod (innerSL ℝ v))) ?_
  rw [← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian]
  exact h

lemma inner_mean (u : E) : (∫ x, ⟪u, x⟫ ∂γ) = 0 :=
  integral_strongDual_stdGaussian (innerSL ℝ u)

/-- Regression against a single linear observation. -/
lemma gaussian_regression (u : E) {v : E} (hv : v ≠ 0) {g : ℝ → ℝ}
    (hg : Measurable g) {K : ℝ} (hb : ∀ t, ‖g t‖ ≤ K) :
    (∫ y, ⟪u, y⟫ * g ⟪v, y⟫ ∂γ) =
      (⟪u, v⟫ / ‖v‖ ^ 2) * ∫ y, ⟪v, y⟫ * g ⟪v, y⟫ ∂γ := by
  let c := ⟪u, v⟫ / ‖v‖ ^ 2
  have hn := (sq_pos_of_pos (norm_pos_iff.mpr hv)).ne'
  have ho : ⟪u - c • v, v⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      show c = _ from rfl, div_mul_cancel₀ _ hn, sub_self]
  have hi := (inner_indep ho).comp measurable_id hg
  have H := hi.integral_fun_mul_eq_mul_integral (by fun_prop) (by apply Measurable.aestronglyMeasurable; fun_prop)
  change (∫ y, ⟪u - c • v, y⟫ * g ⟪v, y⟫ ∂γ) =
    (∫ y, ⟪u - c • v, y⟫ ∂γ) * (∫ y, g ⟪v, y⟫ ∂γ) at H
  have hI (a : E) : Integrable (fun y => ⟪a, y⟫ * g ⟪v, y⟫) γ :=
    (inner_gaussian a).integrable.mul_bdd (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun _ => hb _)
  rw [inner_mean, zero_mul] at H
  simp only [inner_sub_left, real_inner_smul_left, sub_mul, mul_assoc] at H
  rw [integral_sub (hI u) ((hI v).const_mul c), integral_const_mul] at H
  exact sub_eq_zero.mp H

/-- The locally integrable singularity used in both Fubini arguments. -/
def halfInv (x : ℝ) : ℝ := (√|x|)⁻¹

@[fun_prop] lemma measurable_halfInv : Measurable halfInv := by unfold halfInv; fun_prop

lemma sq_halfInv (x : ℝ) : halfInv x ^ 2 = |x⁻¹| := by
  rw [halfInv, inv_pow, sq_sqrt (abs_nonneg x), abs_inv]

lemma integrable_abs_rpow_bell {s b : ℝ} (hb : 0 < b) (hs : -1 < s) :
    Integrable (fun t : ℝ => |t| ^ s * exp (-b * |t| ^ 2)) := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq hb hs
  let f := fun t : ℝ => t ^ s * exp (-b * t ^ 2)
  have hi' : Integrable (fun t => f |t|) := by
    refine (hi.abs.add hi.comp_neg.abs).mono' (by
      apply Measurable.aestronglyMeasurable
      exact ((show Measurable (fun t : ℝ => |t|) by fun_prop).pow measurable_const).mul (by fun_prop)) (ae_of_all _ fun t => ?_)
    change ‖f |t|‖ ≤ |f t| + |f (-t)|
    rw [Real.norm_eq_abs]
    rcases le_total 0 t with hp|hn
    · rw [abs_of_nonneg hp]; exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [abs_of_nonpos hn]; exact le_add_of_nonneg_left (abs_nonneg _)
  exact hi'

private lemma integrable_halfInv_real {v : NNReal} (hv : v ≠ 0) :
    Integrable halfInv (gaussianReal 0 v) := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  let b := 1 / (2 * (v : ℝ))
  have hb : 0 < b := by unfold b; positivity
  have hi' := integrable_abs_rpow_bell hb (s := -(1/2)) (by norm_num)
  rw [gaussianReal_of_var_ne_zero _ hv,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  refine (hi'.const_mul (√(2 * π * v))⁻¹).congr (ae_of_all _ fun t => ?_)
  dsimp only
  rw [toReal_gaussianPDF, smul_eq_mul]
  simp only [gaussianPDFReal, sub_zero, sq_abs, halfInv, sqrt_eq_rpow,
    Real.rpow_neg (abs_nonneg _), b]
  rw [show -(1 / (2 * (v : ℝ))) * t ^ 2 = -t ^ 2 / (2 * v) by ring]
  ring

lemma integrable_halfInv {u : E} (hu : u ≠ 0) :
    Integrable (fun x => halfInv ⟪u, x⟫) γ := by
  have h : (‖u‖ ^ 2).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hu))).ne'
  have H := integrable_halfInv_real h
  rw [← map_inner u] at H
  exact (integrable_map_measure measurable_halfInv.aestronglyMeasurable (by fun_prop)).mp H

private lemma min_bound {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : b - c * a ≠ 0) :
    min |a⁻¹| |b⁻¹| ≤ √(1 + |c|) * (halfInv a * halfInv (b - c * a)) := by
  let m := min |a⁻¹| |b⁻¹|
  have hm : 0 ≤ m := le_min (abs_nonneg _) (abs_nonneg _)
  have ma : m * |a| ≤ 1 := by
    simpa [m, abs_inv, inv_mul_cancel₀ (abs_ne_zero.mpr ha)] using
      mul_le_mul_of_nonneg_right (min_le_left |a⁻¹| |b⁻¹|) (abs_nonneg a)
  have mb : m * |b| ≤ 1 := by
    simpa [m, abs_inv, inv_mul_cancel₀ (abs_ne_zero.mpr hb)] using
      mul_le_mul_of_nonneg_right (min_le_right |a⁻¹| |b⁻¹|) (abs_nonneg b)
  have md : m * |b - c * a| ≤ 1 + |c| := by
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) hm).trans ?_
    rw [abs_mul, mul_add, mul_left_comm m]
    exact add_le_add mb (mul_le_of_le_one_right (abs_nonneg c) ma)
  apply le_of_sq_le_sq _ (by unfold halfInv; positivity)
  rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_halfInv, sq_halfInv, abs_inv (b - c * a),
    abs_inv a, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (mul_pos (abs_pos.mpr ha) (abs_pos.mpr hd))]
  rw [← abs_inv a]
  change m ^ 2 * _ ≤ _
  rw [sq, mul_mul_mul_comm]
  exact (mul_le_mul ma md (mul_nonneg hm (abs_nonneg _)) zero_le_one).trans (by simp)

theorem Arrangement.integrable_min (A : Arrangement ι E) {i j : ι} (hij : i ≠ j) :
    Integrable (fun x => min |⟪A.v i, x⟫⁻¹| |⟪A.v j, x⟫⁻¹|) γ := by
  let u := A.v i
  let c := ⟪u, A.v j⟫
  let v := A.v j - c • u
  have hv : v ≠ 0 := sub_ne_zero.mpr (A.distinct j i hij.symm c)
  have ho : ⟪u, v⟫ = 0 := by
    rw [show v = A.v j - c • u from rfl, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, show ‖u‖ = 1 from A.unit _, one_pow, mul_one]
    exact sub_self _
  have hi := ((inner_indep ho).comp measurable_halfInv measurable_halfInv).integrable_mul
    (integrable_halfInv (A.ne_zero i)) (integrable_halfInv hv)
  refine (hi.const_mul (√(1 + |c|))).mono' (by fun_prop) ?_
  filter_upwards [A.ae_regular, ae_inner_ne hv] with x hx hd
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _))]
  simp only [v, inner_sub_left, real_inner_smul_left, Pi.mul_apply, Function.comp_apply] at hd ⊢
  exact min_bound (hx i) (hx j) hd

end TruthMines.ReciprocalIsotropy
