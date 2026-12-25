module

public import TruthMines.Results.NewtonResistance.Dilation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The unrestricted lower bound. Integrating a finite difference of the
potential by dilation avoids any regularity hypothesis at the boundary. -/

@[expose] public noncomputable section

open scoped Classical
open scoped Real
open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace TruthMines.Results.NewtonResistance

variable {M D e : ℝ} {u : ℂ → ℝ} {c : ℂ}

private theorem integrated (hu : Admissible M u) (hM : M ≤ 1 / 10000)
    (h : Deficit M u D c) (he : 0 < e) :
    saving u + π * (D / 4096) + 2 * (∫ x in disk, potential M u x) ≤
      π * (2 * g M M + D ^ 2 + 12 * e + 1) - ((1 + e) ^ 2)⁻¹ * π +
        ((∫ x in disk, potential M u x) -
          ((1 + e) ^ 2)⁻¹ * (∫ x in disk, potential M u x)) / e := by
  have ha := gain_integrable u
  have hb : IntegrableOn (credit D c) disk := (disk_const _).indicator measurableSet_ball
  have hf : IntegrableOn (potential M u) disk := hu.potential_integrable hM id measurable_id
  have hh := hu.potential_integrable hM (fun x => (1 + e) • x)
    (continuous_const_smul (1 + e)).measurable
  have hk := disk_const (2 * g M M + D ^ 2 + 12 * e + 1)
  have hi := inside_integrable e
  have hleft := Integrable.add (Integrable.add ha hb) (Integrable.const_mul hf 2)
  have hright := Integrable.add (Integrable.sub hk hi)
    (Integrable.div_const (Integrable.sub hf hh) e)
  have hl := setIntegral_mono_on hleft hright disk_measurable
    (fun x hx => h.pointwise hu hM he hx)
  simp only [Pi.add_apply, Pi.sub_apply] at hl
  erw [integral_add (Integrable.add ha hb) (Integrable.const_mul hf 2), integral_add ha hb,
    integral_const_mul, credit_integral D h.center,
    integral_add (Integrable.sub hk hi) (Integrable.div_const (Integrable.sub hf hh) e),
    integral_sub hk hi, setIntegral_const, area_disk, smul_eq_mul, inside_dilate he.le,
    integral_div, integral_sub hf hh,
    disk_dilate (potential M u) hu.potential_zero he.le] at hl
  exact hl

private theorem saving_approx (hu : Admissible M u) (hM : M ≤ 1 / 10000)
    (he : 0 < e) : saving u ≤ π * (2 * g M M + 14 * e) := by
  obtain ⟨D, c, h⟩ := hu.deficit
  have h0 := h.lower
  have hd : D ^ 2 ≤ D / 4096 := by nlinarith [h.upper]
  let I := ∫ x in disk, potential M u x
  have hI : 0 ≤ I := integral_nonneg (fun x => g_nonneg hM (hu.envelope_bounds x).1)
  have hcap : (I - ((1 + e) ^ 2)⁻¹ * I) / e ≤ 2 * I := by
    rw [div_le_iff₀ he]
    linarith [mul_le_mul_of_nonneg_right (dilation_bound he) hI]
  have hbound := integrated hu hM h he
  unfold I at hcap
  linarith [mul_le_mul_of_nonneg_left hd Real.pi_pos.le,
    mul_le_mul_of_nonneg_right (dilation_bound he) Real.pi_pos.le]

/-- Every admissible body pays the quadratic correction, with a uniform
cubic error and no symmetry restriction. -/
theorem Admissible.lower_bound (hu : Admissible M u) (hM : M ≤ 1 / 10000) :
    π * (1 - M + M ^ 2 / 2 - 10 * M ^ 3) ≤ resistance u := by
  rw [resistance_eq]
  have hl : Tendsto (fun e : ℝ => π * (2 * g M M + 14 * e)) (𝓝[>] 0) (𝓝 (π * (2 * g M M))) := by
    have hc : Continuous (fun e : ℝ => π * (2 * g M M + 14 * e)) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have h : saving u ≤ π * (2 * g M M) :=
    ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun _ he => saving_approx hu hM he)
  unfold g at h
  linarith

end TruthMines.Results.NewtonResistance
