module

public import TruthMines.Results.NewtonResistance.Pointwise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dilation formulas for the potential, inner credit, and boundary layer. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace TruthMines.Results.NewtonResistance

variable {M D e : ℝ} {u : ℂ → ℝ} {c : ℂ}

theorem credit_integral (D : ℝ) (hc : ‖c‖ ≤ 1 / 2) :
    (∫ x in disk, credit D c x) = π * (D / 4096) := by
  rw [credit, setIntegral_indicator measurableSet_ball, inter_eq_right.mpr (inner_subset hc),
    setIntegral_const, area_ball _ (by norm_num), smul_eq_mul]
  ring

theorem disk_dilate (f : ℂ → ℝ) (hf : ∀ x ∉ disk, f x = 0) (he : 0 ≤ e) :
    (∫ x in disk, f ((1 + e) • x)) = ((1 + e) ^ 2)⁻¹ * ∫ x in disk, f x := by
  have hn : ∀ x ∉ disk, f ((1 + e) • x) = 0 := by
    intro x hx
    apply hf
    rw [mem_disk, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact not_lt_of_ge ((le_of_not_gt (mt mem_disk.mpr hx)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (by linarith)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hn,
    setIntegral_eq_integral_of_forall_compl_eq_zero hf,
    Measure.integral_comp_smul_of_nonneg volume f (1 + e) (hR := by positivity),
    Complex.finrank_real_complex, smul_eq_mul]

theorem inside_dilate (he : 0 ≤ e) :
    (∫ x in disk, inside ((1 + e) • x)) = ((1 + e) ^ 2)⁻¹ * π := by
  rw [disk_dilate inside (fun _ hx => indicator_of_notMem hx _) he, inside,
    setIntegral_indicator disk_measurable, inter_self, setIntegral_const, area_disk]
  simp

theorem inside_integrable (e : ℝ) : IntegrableOn (fun x => inside ((1 + e) • x)) disk := by
  have hm : Measurable inside := measurable_const.indicator disk_measurable
  apply IntegrableOn.of_bound measure_ball_lt_top
    (hm.comp (continuous_const_smul (1 + e)).measurable).aestronglyMeasurable 1
  apply ae_of_all
  intro x
  simp [Function.comp_apply, inside, indicator]
  split <;> simp

theorem Admissible.potential_zero (hu : Admissible M u) (x : ℂ) (hx : x ∉ disk) :
    potential M u x = 0 := by simp [potential, hu.envelope_zero hx, g]

theorem Admissible.potential_integrable (hu : Admissible M u) (hM : M ≤ 1 / 10000)
    (f : ℂ → ℂ) (hf : Measurable f) : IntegrableOn (fun x => potential M u (f x)) disk := by
  have hm : Continuous (g M) := by unfold g; fun_prop
  apply IntegrableOn.of_bound measure_ball_lt_top
    (hm.measurable.comp (hu.envelope_measurable.comp hf)).aestronglyMeasurable (g M M)
  apply ae_of_all
  intro x
  obtain ⟨hl, hh⟩ := hu.envelope_bounds (f x)
  simp only [Function.comp_apply, Real.norm_of_nonneg (g_nonneg hM hl)]
  exact g_mono hM hl hh

theorem dilation_bound (he : 0 < e) : 1 - ((1 + e) ^ 2)⁻¹ ≤ 2 * e := by
  rw [sub_le_comm, ← one_div, le_div_iff₀ (by positivity : 0 < (1 + e) ^ 2)]
  nlinarith [show 0 ≤ e ^ 3 by positivity]

end TruthMines.Results.NewtonResistance
