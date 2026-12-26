module

public import TruthMines.Results.NeumannSlicing.Trial

/-!
# Energy of a trial function on one cell

On one cell the kinetic part is bounded by enlarging the domain to a box, where the
exponentials are orthogonal. The remaining part is kept on the domain, up to an error of
second order in the mesh.
-/

open MeasureTheory Finset
open scoped Real

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannSlicing

open NeumannCount

variable {n : ℕ} {ι : Type*} [Fintype ι] {Ω : Set (Space (n+1))}

/-- Two scalar inequalities for a perturbed square. -/
theorem perturb_upper {h r : ℝ} (hh : 0 < h) (h0 : 0 ≤ r) (h1 : r ≤ 1) (u v : ℂ) :
    ‖u + r * v‖^2 ≤ (1 + h) * ‖u‖^2 + (1 + h⁻¹) * ‖v‖^2 := by
  have h2 : ‖u + r * v‖ ≤ ‖u‖ + ‖v‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    have := mul_le_of_le_one_left (norm_nonneg v) h1
    linarith
  have h3 : ‖u + r * v‖^2 ≤ (‖u‖ + ‖v‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : 2 * ‖u‖ * ‖v‖ ≤ h * ‖u‖^2 + h⁻¹ * ‖v‖^2 := by
    have h5 : 0 ≤ h⁻¹ * (h * ‖u‖ - ‖v‖)^2 := by positivity
    have h6 : h⁻¹ * (h * ‖u‖ - ‖v‖)^2 = h * ‖u‖^2 + h⁻¹ * ‖v‖^2 - 2 * ‖u‖ * ‖v‖ := by
      field_simp
      ring
    linarith
  nlinarith

theorem perturb_lower {h r : ℝ} (hh : 0 < h) (h0 : 0 ≤ r) (h1 : r ≤ 1) (u v : ℂ) :
    (1 - h) * ‖u‖^2 - h⁻¹ * ‖v‖^2 ≤ ‖u + r * v‖^2 := by
  have h2 : ‖u‖ - ‖v‖ ≤ ‖u + r * v‖ := by
    have h3 := norm_sub_norm_le u (-(r * v))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0] at h3
    have := mul_le_of_le_one_left (norm_nonneg v) h1
    linarith
  have h4 : 2 * ‖u‖ * ‖v‖ ≤ h * ‖u‖^2 + h⁻¹ * ‖v‖^2 := by
    have h5 : 0 ≤ h⁻¹ * (h * ‖u‖ - ‖v‖)^2 := by positivity
    have h6 : h⁻¹ * (h * ‖u‖ - ‖v‖)^2 = h * ‖u‖^2 + h⁻¹ * ‖v‖^2 - 2 * ‖u‖ * ‖v‖ := by
      field_simp
      ring
    linarith
  have h7 := norm_nonneg u
  have h8 := norm_nonneg v
  have h9 := norm_nonneg (u + r * v)
  by_cases hc : ‖v‖ ≤ ‖u‖
  · have : (‖u‖ - ‖v‖)^2 ≤ ‖u + r * v‖^2 := pow_le_pow_left₀ (by linarith) h2 2
    nlinarith
  · push Not at hc
    have : ‖u‖^2 ≤ 2 * ‖u‖ * ‖v‖ := by nlinarith
    nlinarith [sq_nonneg ‖u + r * v‖]

namespace Mesh

variable (M : Mesh)

/-- The domain lies in the box spanned by the first `m` cells. -/
def Covers (N : ℝ) (m : ℕ) (Ω : Set (Space (n+1))) : Prop :=
  ∀ x ∈ Ω, (M.origin < x 0 ∧ x 0 ≤ M.origin + m * M.step) ∧
    ∀ i : Fin n, -(π * N) < x i.succ ∧ x i.succ ≤ π * N

variable {M} {N : ℝ} {m : ℕ}

theorem piece_sub (hΩ : M.Covers N m Ω) (j : ℕ) :
    Ω ∩ M.cell n j ⊆ box n N (M.origin + j * M.step) (M.origin + (j+1) * M.step) :=
  fun x hx => ⟨hx.2, (hΩ x hx.1).2⟩

variable {q : ι → Fin n → ℝ}

theorem piece_integrable (hΩ : M.Covers N m Ω) (j : ℕ) {f : Space (n+1) → ℝ}
    (hf : Continuous f) : IntegrableOn f (Ω ∩ M.cell n j) := by
  have h := (box_integrable N (M.origin + j * M.step) (M.origin + (j+1) * M.step)
    (Complex.continuous_ofReal.comp hf)).mono_set (piece_sub hΩ j)
  simpa using h.re

/-- Enlarging to the box: a weighted square integral over a piece of the domain. -/
theorem piece_le (hN : 0 < N) (hq : OnLattice N q) (hΩ : M.Covers N m Ω) (j : ℕ)
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ y, 0 ≤ g y) (z : EuclideanSpace ℂ ι) :
    ∫ x in Ω ∩ M.cell n j, g (x 0) * ‖field q z x‖^2 ≤
      (∫ y in Set.Ioc (M.origin + j * M.step) (M.origin + (j+1) * M.step), g y) *
        (2 * π * N)^n * ‖z‖^2 := by
  rw [← box_parseval hN hq _ _ hg]
  refine setIntegral_mono_set ?_ ?_ (Filter.Eventually.of_forall (piece_sub hΩ j))
  · have hc := field_cont q z
    have h := box_integrable N (M.origin + j * M.step) (M.origin + (j+1) * M.step)
      (f := fun x => ((g (x 0) * ‖field q z x‖^2 : ℝ) : ℂ)) (by fun_prop)
    exact h.re
  · exact Filter.Eventually.of_forall fun x => mul_nonneg (hg0 _) (sq_nonneg _)

theorem piece_mass_le (hN : 0 < N) (hq : OnLattice N q) (hΩ : M.Covers N m Ω) (j : ℕ)
    (z : EuclideanSpace ℂ ι) :
    ∫ x in Ω ∩ M.cell n j, ‖field q z x‖^2 ≤ M.step * (2 * π * N)^n * ‖z‖^2 := by
  have h := piece_le hN hq hΩ j (g := fun _ => 1) continuous_const (fun _ => zero_le_one) z
  simp only [one_mul] at h
  refine h.trans (le_of_eq ?_)
  have hl : M.origin + j * M.step ≤ M.origin + (j+1) * M.step := by
    nlinarith [M.step_pos]
  rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hl]
  ring

theorem piece_grad_le (hN : 0 < N) (hq : OnLattice N q) (hb : ∀ c, ∑ i, q c i ^ 2 ≤ 1)
    (hΩ : M.Covers N m Ω) (j : ℕ) (z : EuclideanSpace ℂ ι) :
    ∑ i, ∫ x in Ω ∩ M.cell n j, ‖field q (diffCoef q i z) x‖^2 ≤
      M.step * (2 * π * N)^n * ‖z‖^2 := by
  refine (sum_le_sum fun i _ => piece_mass_le hN hq hΩ j _).trans ?_
  rw [← mul_sum]
  have : 0 < M.step * (2 * π * N)^n := mul_pos M.step_pos (by positivity)
  exact mul_le_mul_of_nonneg_left (diffCoef_norm hb z) this.le

private lemma slope_integral (j : ℕ) :
    ∫ y in Set.Ioc (M.origin + j * M.step) (M.origin + (j+1) * M.step),
      (M.step⁻¹ * M.θ.slope (M.local_ j y))^2 = M.step⁻¹ * ∫ t in (0:ℝ)..1, M.θ.slope t ^ 2 := by
  have hs := M.step_pos
  have hl : M.origin + j * M.step ≤ M.origin + (j+1) * M.step := by nlinarith
  rw [← intervalIntegral.integral_of_le hl]
  have h := intervalIntegral.integral_comp_div_sub (a := M.origin + j * M.step)
    (b := M.origin + (j+1) * M.step) (fun t => (M.step⁻¹ * M.θ.slope t)^2) hs.ne'
    ((M.origin + j * M.step) / M.step)
  have he (y : ℝ) : M.local_ j y = y / M.step - (M.origin + j * M.step) / M.step := by
    rw [local_, sub_div]
  simp_rw [he]
  rw [h, sub_self, show (M.origin + (j+1) * M.step) / M.step - (M.origin + j * M.step) / M.step = 1 by
    field_simp; ring]
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul, smul_eq_mul]
  field_simp

theorem slope_piece (hN : 0 < N) (hq : OnLattice N q) (hΩ : M.Covers N m Ω)
    (hθ : ∫ t in (0:ℝ)..1, M.θ.slope t ^ 2 ≤ 1 + M.step) {j : ℕ} (hj : j < m)
    (hm : MeasurableSet Ω) (a : ℕ → EuclideanSpace ℂ ι) :
    ∫ x in Ω ∩ M.cell n j, ‖M.trialSlope q m a x‖^2 ≤
      (M.step⁻¹ + 1) * (2 * π * N)^n * ‖a (j+1) - a j‖^2 := by
  have hs := M.step_pos
  have he : ∫ x in Ω ∩ M.cell n j, ‖M.trialSlope q m a x‖^2 =
      ∫ x in Ω ∩ M.cell n j, (M.step⁻¹ * M.θ.slope (M.local_ j (x 0)))^2 *
        ‖field q (a (j+1) - a j) x‖^2 := by
    refine setIntegral_congr_fun (hm.inter (M.cell_measurable j)) fun x hx => ?_
    simp only
    rw [M.trialSlope_cell q hj a hx.2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
  rw [he]
  have hc : Continuous fun y => (M.step⁻¹ * M.θ.slope (M.local_ j y))^2 := by
    have h1 := M.θ.slope_cont
    unfold local_
    fun_prop
  refine (piece_le hN hq hΩ j hc (fun _ => sq_nonneg _) _).trans ?_
  rw [slope_integral]
  have h2 : M.step⁻¹ * (∫ t in (0:ℝ)..1, M.θ.slope t ^ 2) ≤ M.step⁻¹ + 1 := by
    calc _ ≤ M.step⁻¹ * (1 + M.step) := mul_le_mul_of_nonneg_left hθ (inv_pos.mpr hs).le
      _ = _ := by field_simp
  gcongr

/-- Mass of a trial function on a piece, from below. -/
theorem mass_piece (hN : 0 < N) (hq : OnLattice N q) (hΩ : M.Covers N m Ω)
    {j : ℕ} (hj : j < m) (hm : MeasurableSet Ω) (a : ℕ → EuclideanSpace ℂ ι) :
    (∫ x in Ω ∩ M.cell n j, ‖field q (a j) x‖^2) - (2 * π * N)^n *
        (M.step^2 * ‖a j‖^2 + ‖a (j+1) - a j‖^2) ≤
      ∫ x in Ω ∩ M.cell n j, ‖M.trial q m a x‖^2 := by
  have hs := M.step_pos
  have h1 : ∫ x in Ω ∩ M.cell n j, ((1 - M.step) * ‖field q (a j) x‖^2 -
      M.step⁻¹ * ‖field q (a (j+1) - a j) x‖^2) ≤
      ∫ x in Ω ∩ M.cell n j, ‖M.trial q m a x‖^2 := by
    have c1 := field_cont q (a j)
    have c2 := field_cont q (a (j+1) - a j)
    have c3 := (M.trial_smooth q m a).continuous
    refine setIntegral_mono_on (piece_integrable hΩ j (by fun_prop))
      (piece_integrable hΩ j (by fun_prop)) (hm.inter (M.cell_measurable j)) fun x hx => ?_
    rw [M.trial_cell q hj a hx.2]
    exact perturb_lower hs (M.θ.nonneg _) (M.θ.le_one _) _ _
  have c1 := field_cont q (a j)
  have c2 := field_cont q (a (j+1) - a j)
  rw [integral_sub (piece_integrable hΩ j (by fun_prop)) (piece_integrable hΩ j (by fun_prop)),
    integral_const_mul, integral_const_mul] at h1
  have h2 := piece_mass_le hN hq hΩ j (a j)
  have h3 := piece_mass_le hN hq hΩ j (a (j+1) - a j)
  have h4 := mul_le_mul_of_nonneg_left h2 hs.le
  have h5 := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hs).le
  have h6 : M.step⁻¹ * (M.step * (2 * π * N)^n * ‖a (j+1) - a j‖^2) =
      (2 * π * N)^n * ‖a (j+1) - a j‖^2 := by field_simp
  rw [h6] at h5
  linarith

/-- Transverse energy of a trial function on a piece, from above. -/
theorem grad_piece (hN : 0 < N) (hq : OnLattice N q) (hb : ∀ c, ∑ i, q c i ^ 2 ≤ 1)
    (hΩ : M.Covers N m Ω) {j : ℕ} (hj : j < m) (hm : MeasurableSet Ω)
    (a : ℕ → EuclideanSpace ℂ ι) :
    ∑ i, ∫ x in Ω ∩ M.cell n j, ‖M.trial q m (fun l => diffCoef q i (a l)) x‖^2 ≤
      (∑ i, ∫ x in Ω ∩ M.cell n j, ‖field q (diffCoef q i (a j)) x‖^2) + (2 * π * N)^n *
        (M.step^2 * ‖a j‖^2 + (M.step + 1) * ‖a (j+1) - a j‖^2) := by
  have hs := M.step_pos
  have h1 (i : Fin n) : ∫ x in Ω ∩ M.cell n j, ‖M.trial q m (fun l => diffCoef q i (a l)) x‖^2 ≤
      (1 + M.step) * (∫ x in Ω ∩ M.cell n j, ‖field q (diffCoef q i (a j)) x‖^2) +
      (1 + M.step⁻¹) * ∫ x in Ω ∩ M.cell n j, ‖field q (diffCoef q i (a (j+1) - a j)) x‖^2 := by
    have c1 := field_cont q (diffCoef q i (a j))
    have c2 := field_cont q (diffCoef q i (a (j+1) - a j))
    have c3 := (M.trial_smooth q m (fun l => diffCoef q i (a l))).continuous
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (piece_integrable hΩ j (by fun_prop)) (piece_integrable hΩ j (by fun_prop))]
    refine setIntegral_mono_on (piece_integrable hΩ j (by fun_prop))
      (piece_integrable hΩ j (by fun_prop)) (hm.inter (M.cell_measurable j)) fun x hx => ?_
    rw [M.trial_cell q hj _ hx.2, ← map_sub]
    exact perturb_upper hs (M.θ.nonneg _) (M.θ.le_one _) _ _
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h2 := mul_le_mul_of_nonneg_left (piece_grad_le hN hq hb hΩ j (a j)) hs.le
  have h3 := mul_le_mul_of_nonneg_left (piece_grad_le hN hq hb hΩ j (a (j+1) - a j))
    (show 0 ≤ 1 + M.step⁻¹ by positivity)
  have h6 : (1 + M.step⁻¹) * (M.step * (2 * π * N)^n * ‖a (j+1) - a j‖^2) =
      (2 * π * N)^n * ((M.step + 1) * ‖a (j+1) - a j‖^2) := by
    field_simp
  rw [h6] at h3
  linarith

end Mesh

end TruthMines.Results.NeumannSlicing
