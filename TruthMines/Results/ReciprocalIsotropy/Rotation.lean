module

public import TruthMines.Results.ReciprocalIsotropy.Arrangement
public import TruthMines.Results.ReciprocalIsotropy.Phase
public import Mathlib.Probability.Distributions.Gaussian.Fernique
import TruthMines.Core.Probability.GaussianProjection

/-!
# Rotating two Gaussian samples

The determinant of any two columns is unchanged under a common rotation.
Thus the zero-mean difference of two ratios can also be divided by this
determinant, giving a cross product of reciprocal projections.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real Finset
open scoped RealInnerProductSpace
open TruthMines.Core.Probability.GaussianProjection
open ContinuousLinearMap (rotation)

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "ν" => Measure.prod (stdGaussian E) (stdGaussian E)

lemma rotation_average {f : E × E → ℝ} (hf : Measurable f) (hi : Integrable f ν) :
    π * (∫ z, f z ∂ν) = ∫ z, (∫ θ in 0..π, f (rotation θ z)) ∂ν := by
  let G := fun (θ : ℝ) (z : E × E) => f (rotation θ z)
  have pres (θ : ℝ) : MeasurePreserving (rotation θ) ν ν :=
    ⟨by fun_prop, IsGaussian.map_rotation_eq_self (integral_id_stdGaussian (E := E)) θ⟩
  have int_eq (θ : ℝ) {k : E × E → ℝ} (hk : Measurable k) :
      (∫ z, k (rotation θ z) ∂ν) = ∫ z, k z ∂ν := by
    rw [← integral_map (pres θ).measurable.aemeasurable hk.aestronglyMeasurable,
      (pres θ).map_eq]
  have hG : Measurable (Function.uncurry G) := by
    simp only [G, ContinuousLinearMap.rotation_apply]
    fun_prop
  have hI : Integrable (Function.uncurry G) ((volume.restrict (Set.Ioc 0 π)).prod ν) := by
    refine (integrable_prod_iff hG.aestronglyMeasurable).mpr ⟨ae_of_all _ fun θ =>
      ((pres θ).integrable_comp hf.aestronglyMeasurable).mpr hi, ?_⟩
    have H (θ : ℝ) : (∫ z, ‖Function.uncurry G (θ, z)‖ ∂ν) = ∫ z, ‖f z‖ ∂ν :=
      int_eq θ hf.norm
    simp_rw [H]
    exact integrable_const _
  simp_rw [intervalIntegral.integral_of_le pi_pos.le]
  rw [← integral_integral_swap hI]
  have H (θ : ℝ) : (∫ z, G θ z ∂ν) = ∫ z, f z ∂ν := int_eq θ hf
  simp_rw [H, setIntegral_const, volume_real_Ioc_of_le pi_pos.le, sub_zero, smul_eq_mul]

namespace Arrangement

variable (A : Arrangement ι E)

def ratio (z : E × E) (i : ι) := ⟪A.v i, z.2⟫ / ⟪A.v i, z.1⟫

def score (z : E × E) := ⟪A.field z.1, z.2⟫

def area (i j : ι) (z : E × E) :=
  ⟪A.v i, z.2⟫ * ⟪A.v j, z.1⟫ - ⟪A.v j, z.2⟫ * ⟪A.v i, z.1⟫

omit [FiniteDimensional ℝ E] in
@[fun_prop] lemma measurable_ratio (i : ι) : Measurable (fun z => A.ratio z i) := by
  unfold ratio; fun_prop

@[fun_prop] lemma measurable_score : Measurable A.score := by unfold score; fun_prop

omit [FiniteDimensional ℝ E] in
@[fun_prop] lemma measurable_area (i j : ι) : Measurable (A.area i j) := by unfold area; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma score_eq (z : E × E) : A.score z = ∑ i, A.w i * A.ratio z i := by
  simp only [score, field, sum_inner, real_inner_smul_left, ratio, div_mul_eq_mul_div, mul_div_assoc]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma area_ratio {z : E × E} (hz : A.Regular z.1) (i j : ι) :
    A.ratio z i - A.ratio z j = A.area i j z / (⟪A.v i, z.1⟫ * ⟪A.v j, z.1⟫) := by
  unfold ratio area
  rw [div_sub_div _ _ (hz i) (hz j), mul_comm ⟪A.v i, z.1⟫ ⟪A.v j, z.2⟫]

lemma ae_regular_pair : ∀ᵐ z ∂ν, A.Regular z.1 ∧ Function.Injective (A.ratio z) := by
  have h (i j : ι) : ∀ᵐ z ∂ν, i ≠ j → A.ratio z i ≠ A.ratio z j := by
    by_cases hij : i = j
    · simp [hij]
    simp only [ne_eq, hij, not_false_eq_true, true_implies]
    apply (Measure.ae_prod_iff_ae_ae (by
      change MeasurableSet {z : E × E | A.ratio z i ≠ A.ratio z j}
      exact (measurableSet_eq_fun (A.measurable_ratio i) (A.measurable_ratio j)).compl)).mpr
    filter_upwards [A.ae_regular] with x hx
    have hv : ⟪A.v j, x⟫ • A.v i - ⟪A.v i, x⟫ • A.v j ≠ 0 := by
      intro he
      apply A.distinct i j hij (⟪A.v j, x⟫⁻¹ * ⟪A.v i, x⟫)
      rw [mul_smul, ← sub_eq_zero.mp he, inv_smul_smul₀ (hx j)]
    filter_upwards [ae_inner_ne hv] with y hy
    apply sub_ne_zero.mp
    rw [A.area_ratio hx]
    refine div_ne_zero ?_ (mul_ne_zero (hx i) (hx j))
    simp only [inner_sub_left, real_inner_smul_left] at hy
    simpa only [area, mul_comm] using hy
  have H : ∀ᵐ z ∂ν, ∀ i j, i ≠ j → A.ratio z i ≠ A.ratio z j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => h i j
  filter_upwards [H, (Measure.ae_prod_iff_ae_ae (p := fun z : E × E => A.Regular z.1)
    (measurable_fst A.measurableSet_regular)).mpr (A.ae_regular.mono fun _ hx =>
      ae_of_all _ fun _ => hx)] with z hz hx
  exact ⟨hx, fun i j he => by_contra fun hn => hz i j hn he⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma ratio_rot {z : E × E} (hz : A.Regular z.1) (θ : ℝ) (i : ι) :
    A.ratio (rotation θ z) i = cot (θ - pole (A.ratio z i)) := by
  simp only [ratio, ContinuousLinearMap.rotation_apply, inner_add_right, real_inner_smul_right]
  exact rotated_ratio _ _ _ (hz i)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma score_rot {z : E × E} (hz : A.Regular z.1) (θ : ℝ) :
    A.score (rotation θ z) = tilt A.w (A.ratio z) θ := by
  simp only [A.score_eq, A.ratio_rot hz, tilt]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma area_rot (i j : ι) (z : E × E) (θ : ℝ) : A.area i j (rotation θ z) = A.area i j z := by
  simp only [area, ContinuousLinearMap.rotation_apply, inner_add_right, real_inner_smul_right]
  linear_combination
    (⟪A.v i, z.2⟫ * ⟪A.v j, z.1⟫ - ⟪A.v j, z.2⟫ * ⟪A.v i, z.1⟫) *
      sin_sq_add_cos_sq θ

variable [Nonempty ι]

theorem score_law {g : ℝ → ℝ} (hg : Measurable g) {K : ℝ} (hb : ∀ t, ‖g t‖ ≤ K) :
    π * (∫ z, g (A.score z) ∂ν) = ∫ t, g (-t) / (1 + t ^ 2) := by
  have hm : Measurable (fun z => g (A.score z)) := hg.comp A.measurable_score
  have hi : Integrable (fun z => g (A.score z)) ν :=
    Integrable.of_bound hm.aestronglyMeasurable K (ae_of_all _ fun z => hb _)
  rw [rotation_average hm hi]
  refine Eq.trans (integral_congr_ae (g := fun _ => ∫ t, g (-t) / (1 + t ^ 2)) ?_) (by simp)
  filter_upwards [A.ae_regular_pair] with z hz
  simp only [A.score_rot hz.1]
  exact angle_law A.pos A.mass hz.2 hg hb

theorem regression (i j : ι) {g : ℝ → ℝ} (hg : Measurable g)
    {d : E × E → ℝ} (hd : Measurable d) (hd' : ∀ z θ, d (rotation θ z) = d z)
    (hi : Integrable (fun z => d z * ((A.ratio z i - A.ratio z j) * g (A.score z))) ν) :
    (∫ z, d z * ((A.ratio z i - A.ratio z j) * g (A.score z)) ∂ν) = 0 := by
  apply (mul_eq_zero.mp (show π * _ = 0 from ?_)).resolve_left pi_pos.ne'
  rw [rotation_average (by fun_prop) hi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [A.ae_regular_pair] with z hz
  simp only [hd', A.score_rot hz.1, A.ratio_rot hz.1, intervalIntegral.integral_const_mul,
    angle_regression A.pos hz.2, mul_zero, Pi.zero_apply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty ι] in
lemma reciprocal_area {z : E × E} (hz : A.Regular z.1 ∧ Function.Injective (A.ratio z))
    {i j : ι} (hij : i ≠ j) :
    ⟪A.v i, z.1⟫⁻¹ * ⟪A.v j, z.1⟫⁻¹ =
      (A.area i j z)⁻¹ * (A.ratio z i - A.ratio z j) := by
  have h := sub_ne_zero.mpr (hz.2.ne hij)
  rw [A.area_ratio hz.1] at h ⊢
  have h₀ : A.area i j z ≠ 0 := left_ne_zero_of_mul (by rwa [← div_eq_mul_inv])
  rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ h₀, one_mul, mul_inv]

theorem cross_average {i j : ι} (hij : i ≠ j) {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable (fun z : E × E =>
      ⟪A.v i, z.1⟫⁻¹ * ⟪A.v j, z.1⟫⁻¹ * g (A.score z)) ν) :
    (∫ z : E × E, ⟪A.v i, z.1⟫⁻¹ * ⟪A.v j, z.1⟫⁻¹ * g (A.score z) ∂ν) = 0 := by
  have he : (fun z : E × E => ⟪A.v i, z.1⟫⁻¹ * ⟪A.v j, z.1⟫⁻¹ * g (A.score z))
      =ᵐ[ν] fun z => (A.area i j z)⁻¹ * ((A.ratio z i - A.ratio z j) * g (A.score z)) := by
    filter_upwards [A.ae_regular_pair] with z hz
    rw [A.reciprocal_area hz hij, mul_assoc]
  rw [integral_congr_ae he]
  exact A.regression i j hg (A.measurable_area i j).inv
    (fun z θ => congrArg Inv.inv (A.area_rot i j z θ)) (hi.congr he)

end Arrangement
end TruthMines.ReciprocalIsotropy
