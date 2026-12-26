module

public import TruthMines.Results.NeumannCount.Sampling

/-!
# Sampling the frequency ball

Choose the scale in the quadratic trace minorant using the volume and the mean
diagonal gap. The overlap estimate pays for half of the linear trace term.
-/

open MeasureTheory Metric Set
@[expose] public noncomputable section
namespace TruthMines.Results.NeumannCount

variable {d k : ℕ} [NeZero d] {R : ℝ} {Ω : Set (Space d)}

theorem frequency_sample (hΩ : MeasurableSet Ω) (hv : volume Ω ≠ ⊤) (hR : 0 < R)
    (hk : (k : ℝ) < volume.real Ω * ballMass d R / 4) :
    ∃ (n : ℕ) (p : Fin n → Space d) (s : ℝ), 0 < s ∧
      (k : ℝ) < 2*s*(∑ i, (energy Ω R (p i) (p i)).re) -
        s^2*(∑ i, ∑ j, ‖energy Ω R (p i) (p j)‖^2) := by
  let B := ball (0 : Space d) R
  let W := ballMass d R
  let δ := meanGap d R
  have hw : 0 < W := mass_pos d hR
  have hδ : 0 < δ := gap_pos d hR
  let μ := (volume B)⁻¹ • volume.restrict B
  have hB : volume B ≠ 0 := (measure_ball_pos _ _ hR).ne'
  have hi := ENNReal.inv_ne_top.mpr hB
  have : IsProbabilityMeasure μ := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hB measure_ball_lt_top.ne
  have hμ : μ.prod μ = (volume B)⁻¹ • (volume B)⁻¹ •
      (volume.prod volume).restrict (B ×ˢ B) := by
    unfold μ
    rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict]
  let g (p : Space d) := (energy Ω R p p).re
  let h (a : Space d × Space d) := ‖energy Ω R a.1 a.2‖^2
  have hc := (energy_cont hΩ hv R).comp
    (show Continuous (fun p : Space d => (p,p)) by fun_prop)
  have hg : Integrable g μ :=
    (ball_int (Complex.continuous_re.comp hc) R).smul_measure hi
  have hh : Integrable h (μ.prod μ) := by
    rw [hμ]
    exact ((square_int hΩ hv R).smul_measure hi).smul_measure hi
  have hd : Integrable (fun p => h (p,p)) μ :=
    (ball_int (hc.norm.pow 2) R).smul_measure hi
  have hgi : (∫ p, g p ∂μ) = δ * volume.real Ω := by
    simp only [g, diag_eq hΩ, μ, integral_smul_measure, ENNReal.toReal_inv,
      smul_eq_mul, integral_mul_const, B, first_moment d hR.le]
    change W⁻¹ * (W * δ) * _ = _
    field_simp
  have hhi : (∫ a, h a ∂μ.prod μ) ≤ W⁻¹ * (4*δ^2) * volume.real Ω := by
    rw [hμ, integral_smul_measure, integral_smul_measure, ENNReal.toReal_inv,
      smul_eq_mul, smul_eq_mul]
    change W⁻¹ * (W⁻¹ * _) ≤ _
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (square_bound hΩ hv hR) (inv_nonneg.mpr hw.le)) (inv_nonneg.mpr hw.le)) ?_
    change W⁻¹ * (W⁻¹ * (W * (4*δ^2) * _)) ≤ _
    field_simp
    exact le_rfl
  let t := W/(4*δ)
  have ht : 0 < t := by unfold t; positivity
  apply finite_sample hg hh hd (fun _ => sq_nonneg _) ht
  rw [hgi]
  refine hk.trans_le ?_
  refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left hhi (sq_nonneg t)) _)
  change volume.real Ω * W / 4 ≤ _
  unfold t
  apply le_of_eq
  field_simp
  ring

end TruthMines.Results.NeumannCount
