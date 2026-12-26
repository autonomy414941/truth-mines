module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.MeasurableSymbols
public import TruthMines.Results.WilsonThinSlope.RayEstimates
public import TruthMines.Results.WilsonThinSlope.FinitePart


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

lemma ray_member {k : X} (hk : k ∈ zone) (h0 : k ≠ 0) :
    (1, ‖k‖, direction k) ∈ rayBox := by
  exact ⟨by norm_num, ⟨norm_nonneg _, (norm_zone hk).trans (by linarith [Real.pi_pos])⟩,
    direction_unit h0, by simpa [radial_direction] using extended_zone hk⟩

lemma bulk_identity {k : X} (h0 : k ≠ 0) :
    bulk k = bulkRay ‖k‖ (direction k) / ‖k‖^4 := by
  have h₁ := lap_rescale one_ne_zero (norm_ne_zero_iff.mpr h0) (direction k)
  have h₂ := vector_rescale one_ne_zero (norm_ne_zero_iff.mpr h0) (direction k)
  simp only [Complex.ofReal_one, one_pow, one_smul, one_mul, radial_direction] at h₁ h₂
  rw [bulk, bulkRay, h₁, h₂]

lemma bulk_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ zone, k ≠ 0 →
      |‖k‖^4 * bulk k - lead (direction k)| ≤ C * ‖k‖ := by
  obtain ⟨C,hC,h⟩ := ray_estimates
  refine ⟨C,hC,fun k hk h0 => ?_⟩
  rw [bulk_identity h0, mul_div_cancel₀ _ (pow_ne_zero 4 (norm_ne_zero_iff.mpr h0))]
  exact (h _ _ _ (ray_member hk h0)).2.2.2.2.2

lemma radial_bump {k : X} (hk : k ∈ zone) : ‖k‖ ≤ (1+(2*π)^2) * bump ‖k‖ := by
  unfold bump
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm ‖k‖]
  gcongr
  exact norm_zone hk

lemma bulk_error_int : IntegrableOn bulkError zone := by
  obtain ⟨C,hC,h⟩ := bulk_uniform
  apply ((kernel_int.const_mul (C * (1+(2*π)^2))).integrableOn).mono'
    (bulk_meas.sub (hom_meas _ _)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem zone_meas, ae_restrict_of_ae ne_zero_ae] with k hk h0
  have hr := norm_pos_iff.mpr h0
  change ‖bulk k - ultraviolet k‖ ≤ C * (1+(2*π)^2) * kernel k
  rw [Real.norm_eq_abs, lead_eq, kernel, ← mul_div_assoc, le_div_iff₀ (by positivity),
    ← abs_of_pos (pow_pos hr 4), ← abs_mul, abs_of_pos (pow_pos hr 4), sub_mul,
    div_mul_cancel₀ _ (by positivity),
    mul_comm (bulk k), mul_assoc C]
  exact (h k hk h0).trans (mul_le_mul_of_nonneg_left (radial_bump hk) hC.le)

lemma bulk_int (a : ℝ) (ha : 0 < a) : IntegrableOn bulk (shell a) := by
  have he : IntegrableOn bulkError (shell a) :=
    bulk_error_int.mono_set (fun _ h => h.1)
  have hh : IntegrableOn ultraviolet (shell a) :=
    (hom_ann_int _ _ (b := 2*π) ha).mono_set fun _ h => ⟨h.2, norm_zone h.1⟩
  apply (he.add hh).congr_fun _ (shell_meas a)
  intro k _
  simp [bulkError]

lemma constraint_int {n : ℕ} (hn : 2 ≤ n) (hr : Integrable (remainder n))
    (a : ℝ) (ha : 0 < a) : IntegrableOn (constraint n) (shell a) := by
  have hm : Integrable ((middle n).indicator intermediate) :=
    (integrable_indicator_iff (ann_meas _ _)).mpr
      (hom_ann_int _ _ (inv_pos.mpr (width_pos hn)))
  refine ((hr.add hm).integrableOn.sub (bulk_int a ha)).congr_fun ?_ (shell_meas a)
  intro k hk
  simp [remainder, hk.1]

lemma slope_by_twoScales (h : TwoScales remainder) : Claim.straightSlope :=
  slope_of_estimates bulk_int
    (fun _ hn => constraint_int hn (h.integrable hn)) bulk_error_int h

end

end TruthMines.Results.WilsonThinSlope
