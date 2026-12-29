module

public import TruthMines.Results.VacuumApparentHorizonPenrose.OutermostMOTSFoliation

/-!
# Area versus mass, with the radial projection loss included

On the physical cosine interval the profile occupies a shell of width
142/100000. The projection cost is at most 284/39655 in the exponential
factor. The remaining area is more than 105 percent of 16π times the
squared ADM mass.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces


private lemma ax_projection_factor (hc : AxisymmetricCoreBounds) :
    39371 / 39655 ≤ Real.exp (-2 * ∫ s in (-40962 / 100000 : ℝ)..(-4082 / 10000), (axR s)⁻¹) := by
  have hc0 : Continuous (fun s : ℝ => (axR s)⁻¹) :=
    (contDiff_inv_radialProfile (ax_admissible hc)).continuous
  have hle : (∫ s in (-40962 / 100000 : ℝ)..(-4082 / 10000), (axR s)⁻¹) ≤
      ∫ _ in (-40962 / 100000 : ℝ)..(-4082 / 10000), (39655 / 100000 : ℝ)⁻¹ := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hc0.intervalIntegrable _ _)
      intervalIntegrable_const
    intro s hs
    exact inv_anti₀ (by norm_num) (hc.horizon_band_r s hs)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  exact le_trans (by linarith) (Real.add_one_le_exp _)

theorem SolvesAxGraph.area_lower {f : ℝ → ℝ} (hf : SolvesAxGraph f)
    (hc : AxisymmetricCoreBounds) :
    4 * Real.pi * (39655 / 100000) * (39371 / 100000) ≤
      riemannianSurfaceAreaP3 axMetric (hf.surface hc) := by
  have h := riemannianSurfaceAreaP3_axisymmetric_lower_bound axCScale_pos
    (show (0 : ℝ) < 39655 / 100000 by norm_num) (ax_admissible hc) hf.c2 hf.narrow
    (fun ρ hρ => hc.horizon_band_r ρ hρ)
  refine le_trans ?_ h
  calc
    _ = 4 * Real.pi * (39655 / 100000) ^ 2 * (39371 / 39655) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ax_projection_factor hc) (by positivity)

theorem SolvesAxGraph.area_surplus {f : ℝ → ℝ} (hf : SolvesAxGraph f)
    (hc : AxisymmetricCoreBounds) :
    21 / 20 * (16 * Real.pi * axADM ^ 2) < riemannianSurfaceAreaP3 axMetric (hf.surface hc) := by
  obtain ⟨hm,hm'⟩ := axADM_pos_and_bound hc
  have hsq : 21 / 20 * (2 * axADM) ^ 2 < (39655 / 100000) * (39371 / 100000) := by
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm'.le 2)
      (show (0 : ℝ) ≤ 21 / 20 by norm_num)).trans_lt (by norm_num)
  refine lt_of_lt_of_le ?_ (hf.area_lower hc)
  linarith only [mul_lt_mul_of_pos_left hsq Real.pi_pos]

end TruthMines.VacuumApparentHorizonPenrose
