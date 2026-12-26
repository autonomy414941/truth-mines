module

public import TruthMines.Results.ReciprocalIsotropy.Radial
public import TruthMines.Results.ReciprocalIsotropy.Gaussian

/-!
# Products of negative Gaussian moments

Translate along a vector dual to the last projection. Almost every translate
gives integrability by Fubini, and two opposite translates dominate the
original Gaussian. This works even for highly correlated projections.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real

noncomputable section

namespace TruthMines.ReciprocalIsotropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open scoped RealInnerProductSpace
local notation "γ" => stdGaussian E

private lemma shift_ae (v : E) {f : E → ℝ} (hf : Measurable f) (hi : Integrable f)
    {g : ℝ → ℝ} (hg : Measurable g) (hj : Integrable g) :
    ∀ᵐ t : ℝ, Integrable (fun x => f x * g (⟪v, x⟫ + t)) := by
  let G := fun z : E × ℝ => f z.1 * g (⟪v, z.1⟫ + z.2)
  have h : Integrable G ((volume : Measure E).prod volume) := by
    refine (integrable_prod_iff (show Measurable G by unfold G; fun_prop).aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (hj.comp_add_left ⟪v, x⟫).const_mul (f x), ?_⟩
    simp only [G, norm_mul, integral_const_mul, integral_add_left_eq_self (fun x => ‖g x‖)]
    exact hi.norm.mul_const _
  exact h.prod_left_ae

private def density (x : E) := exp (-(1/2) * ‖x‖ ^ 2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma shift_bound (x y : E) :
    density x ≤ exp (1/2 * ‖y‖ ^ 2) * (density (x - y) + density (x + y)) := by
  have hp (z : E) : 0 < density z := exp_pos _
  rcases le_total 0 ⟪x, y⟫ with h | h
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hp (x + y)).le)
      (exp_pos _).le)
    rw [density, density, ← exp_add, exp_le_exp, norm_sub_sq_real]
    linarith
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hp (x - y)).le)
      (exp_pos _).le)
    rw [density, density, ← exp_add, exp_le_exp, norm_add_sq_real]
    linarith

private lemma shift_integrable {v u : E} (hu : ⟪v, u⟫ = 1)
    {f : E → ℝ} (hf : Measurable f) (hi : Integrable f γ)
    (hinv : ∀ x (t : ℝ), f (x + t • u) = f x)
    {g : ℝ → ℝ} (hg : Measurable g) (hj : Integrable g) :
    Integrable (fun x => f x * g ⟪v, x⟫) γ := by
  rw [integrable_gaussian_iff] at hi ⊢
  let F := fun x => density x * f x
  have hF : Measurable F := by unfold F density; fun_prop
  obtain ⟨t, h₁, h₂⟩ := ((shift_ae v hF hi hg hj).and
    (shift_ae (-v) hF hi (g := fun a => g (-a)) (by fun_prop) hj.comp_neg)).exists
  have hm : Integrable (fun x => density (x - t • u) * (f x * g ⟪v, x⟫)) := by
    apply (h₁.comp_sub_right (t • u)).congr
    refine ae_of_all _ fun x => ?_
    have he : f (x - t • u) = f x := by rw [sub_eq_add_neg, ← neg_smul, hinv]
    simp [F, inner_sub_right, he, hu, real_inner_smul_right, mul_assoc]
  have hp : Integrable (fun x => density (x + t • u) * (f x * g ⟪v, x⟫)) := by
    apply (h₂.comp_add_right (t • u)).congr
    refine ae_of_all _ fun x => ?_
    simp [F, inner_add_right, inner_neg_left, hinv, hu, real_inner_smul_right, mul_assoc]
  refine ((hm.add hp).norm.const_mul (exp (1/2 * ‖t • u‖ ^ 2))).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, ← add_mul, norm_mul, Real.norm_eq_abs]
  unfold density
  rw [abs_of_pos (exp_pos _), abs_of_pos (add_pos (exp_pos _) (exp_pos _)), ← mul_assoc _ (_ + _) _]
  exact mul_le_mul_of_nonneg_right (shift_bound _ _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- The subcritical singularity needed for a product of four reciprocals. -/
def quarterPower (t : ℝ) : ℝ := |t| ^ (-(3/4) : ℝ)

@[fun_prop] lemma measurable_quarterPower : Measurable quarterPower := by
  unfold quarterPower
  fun_prop

lemma quarterPower_nonneg (t : ℝ) : 0 ≤ quarterPower t := rpow_nonneg (abs_nonneg _) _

lemma quarterPower_four (t : ℝ) : quarterPower t ^ 4 = |t⁻¹| ^ 3 := by
  rw [quarterPower, ← Real.rpow_mul_natCast (abs_nonneg _),
    show (-(3/4) : ℝ) * (4 : ℕ) = -(↑(3 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (abs_nonneg _), Real.rpow_natCast, abs_inv, inv_pow]

lemma add_projection {v u : E} (hu : ⟪v, u⟫ = 1)
    {f : E → ℝ} (hf : Measurable f) (hi : Integrable f γ)
    (hinv : ∀ x (t : ℝ), f (x + t • u) = f x) :
    Integrable (fun x => f x * quarterPower ⟪v, x⟫) γ := by
  let g := fun t => quarterPower t * exp (-1 * |t| ^ 2)
  have hg : Measurable g := by unfold g; fun_prop
  have hj : Integrable g := integrable_abs_rpow_bell (by norm_num) (by norm_num)
  have hh := shift_integrable hu hf hi hinv hg hj
  refine (hi.norm.add (hh.norm.const_mul (exp 1))).mono'
    (by apply Measurable.aestronglyMeasurable; fun_prop) (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg (quarterPower_nonneg _)]
  rcases le_total 1 |⟪v, x⟫| with h | h
  · refine (mul_le_of_le_one_right (abs_nonneg _)
      (rpow_le_one_of_one_le_of_nonpos h (by norm_num : (-(3/4) : ℝ) ≤ 0))).trans ?_
    exact le_add_of_nonneg_right (by positivity)
  · apply le_add_of_nonneg_of_le (abs_nonneg _)
    have he := quarterPower_nonneg ⟪v, x⟫
    rw [show g ⟪v, x⟫ = quarterPower ⟪v, x⟫ * exp (-1 * |⟪v, x⟫| ^ 2) from rfl, abs_mul, abs_of_nonneg he, abs_of_pos (exp_pos _)]
    have hb : 1 ≤ exp 1 * exp (-1 * |⟪v, x⟫| ^ 2) := by
      rw [← exp_add, Real.one_le_exp_iff]
      nlinarith [abs_nonneg ⟪v, x⟫]
    calc
      _ ≤ |f x| * quarterPower ⟪v, x⟫ * (exp 1 * exp (-1 * |⟪v, x⟫| ^ 2)) :=
        le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) he) hb
      _ = _ := by ring

end TruthMines.ReciprocalIsotropy
