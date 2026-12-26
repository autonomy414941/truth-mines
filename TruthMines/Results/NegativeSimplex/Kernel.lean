module

public import TruthMines.Results.NegativeSimplex.Pair

/-!
# The Gaussian transition density with respect to the stationary measure
-/

@[expose] public section

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace TruthMines.Results.NegativeSimplex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

def radial (t : ℝ) (x : E) := exp (-(t^2 * ‖x‖^2) / (2*(1-t^2)))

def normalizer (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (t : ℝ) := ∫ x, radial t x ∂stdGaussian E

variable {t : ℝ}

theorem radial_int (ht : t^2 < 1) : Integrable (radial (E := E) t) γ := by
  refine Integrable.mono' (integrable_const 1) (by unfold radial; fun_prop)
    (ae_of_all _ fun x => ?_)
  rw [radial, norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (by apply neg_nonpos.mpr; positivity)
    (by have := sub_pos.mpr ht; positivity)

theorem normalizer_pos (ht : t^2 < 1) : 0 < normalizer E t := by
  rw [normalizer, integral_pos_iff_support_of_nonneg (f := radial (E := E) t) (fun _ => (exp_pos _).le) (radial_int ht)]
  simp [Function.support, radial, exp_ne_zero]

/-- Log-density up to an additive constant. The correlation is −t. -/
def energy (t : ℝ) (x y : E) :=
  -(2*t*⟪x,y⟫ + t^2*(‖x‖^2 + ‖y‖^2)) / (2*(1-t^2))

def kernel (t : ℝ) (x y : E) := (normalizer E t)⁻¹ * exp (energy t x y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem energy_symm (t : ℝ) (x y : E) : energy t x y = energy t y x := by
  rw [energy, energy, real_inner_comm x y, add_comm (‖x‖^2)]

omit [BorelSpace E] in
theorem kernel_symm (t : ℝ) (x y : E) : kernel t x y = kernel t y x := by
  rw [kernel, kernel, energy_symm]

theorem kernel_pos (ht : t^2 < 1) (x y : E) : 0 < kernel t x y :=
  mul_pos (inv_pos.mpr (normalizer_pos ht)) (exp_pos _)

theorem kernel_measurable (t : ℝ) (x : E) : Measurable (kernel t x) := by
  unfold kernel energy
  fun_prop

theorem kernel_lp (ht : t^2 < 1) (x : E) : MemLp (kernel t x) 2 γ := by
  refine MemLp.of_bound (kernel_measurable t x).aestronglyMeasurable
    ((normalizer E t)⁻¹ * exp (‖x‖^2 / 2)) (ae_of_all _ fun y => ?_)
  rw [norm_eq_abs, abs_of_pos (kernel_pos ht x y), kernel]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (normalizer_pos ht)).le
  rw [exp_le_exp, energy, div_le_iff₀ (by have := sub_pos.mpr ht; positivity)]
  have he := sq_nonneg ‖x + t • y‖
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, norm_eq_abs, mul_pow, sq_abs] at he
  linarith

private theorem transition_laplace (ht : t^2 < 1) (x v : E) :
    (∫ y, kernel t x y * exp ⟪y,v⟫ ∂γ) =
      exp (⟪-t • x,v⟫ + (1-t^2) * ‖v‖^2 / 2) := by
  let u := -t • x + (1-t^2) • v
  let a := ⟪-t • x,v⟫ + (1-t^2) * ‖v‖^2 / 2
  have he (y : E) : kernel t x y * exp ⟪y,v⟫ =
      (exp a / normalizer E t) * (wick u y * radial t (y-u)) := by
    unfold kernel wick radial
    rw [div_eq_mul_inv, mul_comm (exp a), mul_assoc, mul_assoc,
      ← exp_add, ← exp_add, ← exp_add, ← exp_add]
    congr 2
    rw [energy, norm_sub_sq_real]
    unfold a u
    simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left,
      norm_add_sq_real, norm_smul, norm_eq_abs, mul_pow, sq_abs, real_inner_comm y x]
    have hn := (sub_pos.mpr ht).ne'
    field_simp
    ring
  simp_rw [he]
  rw [integral_const_mul, wick_translate u (fun y => radial t (y - u))
    (by unfold radial; fun_prop)]
  simp only [add_sub_cancel_right]
  exact div_mul_cancel₀ _ (normalizer_pos (E := E) ht).ne'

theorem transition (ht : t^2 < 1) (x : E) :
    weight (kernel t x) = (γ).map (fun z => second (-t) (x,z)) := by
  have hp := fun y => (kernel_pos ht x y).le
  have := weight_finite ((kernel_lp ht x).integrable (by norm_num))
  apply laplace_ext (weight_laplace (kernel_measurable _ _) hp (kernel_lp ht x))
  intro v
  rw [weight_integral (kernel_measurable _ _) hp, transition_laplace ht,
    integral_map (by unfold second; fun_prop) (by fun_prop)]
  simp only [second, inner_add_left, neg_sq, real_inner_smul_left, exp_add]
  rw [integral_const_mul]
  have h := std_laplace (√(1-t^2) • v)
  simp only [real_inner_smul_right, norm_smul, norm_eq_abs, mul_pow, sq_abs,
    sq_sqrt (sub_nonneg.mpr ht.le)] at h
  rw [h]

theorem kernel_integral (ht : t^2 < 1) (x : E) {f : E → ℝ} (hf : Measurable f) :
    (∫ y, kernel t x y * f y ∂γ) = ∫ z, f (second (-t) (x,z)) ∂γ := by
  rw [← weight_integral (kernel_measurable _ _) (fun y => (kernel_pos ht x y).le),
    transition ht, integral_map (by unfold second; fun_prop) hf.aestronglyMeasurable]

theorem kernel_mean (ht : t^2 < 1) (x : E) : (∫ y, kernel t x y ∂γ) = 1 := by
  simpa using transition_laplace ht x 0
