module

public import TruthMines.Results.CramerWold.Lines

/-!
# Comparison of spectral defects with projected Wasserstein distances
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

def wave (r : ℝ) (t : ℝ) := Complex.exp (↑(r*t) * Complex.I)

lemma wave_lip {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    ‖wave r s - wave r t‖ ≤ r * |s-t| := by
  have he : wave r s - wave r t =
      (Complex.exp (Complex.I * ↑(r*(s-t))) - 1) * wave r t := by
    unfold wave
    rw [sub_mul,one_mul,← Complex.exp_add]
    push_cast
    ring_nf
  rw [he,norm_mul,show ‖wave r t‖ = 1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
  simpa [Real.norm_eq_abs,abs_mul,abs_of_pos hr] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := r*(s-t)))

lemma norming (w : ℂ) : ∃ L : ℂ →L[ℝ] ℝ, (∀ z, |L z| ≤ ‖z‖) ∧ L w = ‖w‖ := by
  by_cases hw : w = 0
  · exact ⟨0,fun z => by simp,by simp [hw]⟩
  let v : ℂ := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖w‖⁻¹ • w from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  refine ⟨innerSL ℝ v,fun z => ?_,?_⟩
  · exact (abs_real_inner_le_norm v z).trans (by rw [hv,one_mul])
  change ⟪v,w⟫ = ‖w‖
  unfold v
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp

variable {d : ℕ} {e ξ : Space d} {r : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def oscillator {L : ℂ →L[ℝ] ℝ} (hL : ∀ z, |L z| ≤ ‖z‖) (hr : 0 < r) : Scalar where
  f t := L (wave r t - 1) / r
  zero := by simp [wave]
  lip s t := by
    rw [← sub_div,abs_div,abs_of_pos hr,← map_sub,sub_sub_sub_cancel_right,
      div_le_iff₀ hr,mul_comm]
    exact (hL _).trans (wave_lip hr s t)

lemma wave_integral (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    {L : ℂ →L[ℝ] ℝ} (hL : ∀ z, |L z| ≤ ‖z‖)
    (hr : 0 < freq ξ) (he : ‖ξ‖ • e = ξ) :
    (∫ x, (oscillator hL hr).f ⟪x,e⟫ ∂μ) = L (phase μ ξ - 1) / freq ξ := by
  have hi : Integrable (fun x : Space d => wave (freq ξ) ⟪x,e⟫) μ :=
    Integrable.of_bound (by unfold wave; fun_prop) 1
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  change (∫ x, L (wave (freq ξ) ⟪x,e⟫ - 1) / freq ξ ∂μ) = _
  rw [integral_div,L.integral_comp_comm (hi.sub' (integrable_const 1)),
    integral_sub hi (integrable_const 1),integral_const,probReal_univ,one_smul,phase,charFun_apply]
  congr 3
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [wave,freq,mul_assoc,← real_inner_smul_right,he,real_inner_smul_right]

lemma defect_le (hμ : First μ) (hν : First ν) (hu : ‖e‖ = 1) (he : ‖ξ‖ • e = ξ) :
    defect μ ν ξ ≤ line μ ν e := by
  by_cases hz : ξ = 0
  · simpa [hz,defect,freq] using line_nn hμ hν hu
  obtain ⟨L,hL,h⟩ := norming (phase μ ξ - phase ν ξ)
  have hr : 0 < freq ξ := by unfold freq; positivity
  have hb := scalar_le hμ hν hu (oscillator hL hr)
  rw [gap,wave_integral μ hL hr he,wave_integral ν hL hr he,← sub_div,← map_sub,
    sub_sub_sub_cancel_right,h,abs_of_nonneg (by positivity)] at hb
  exact hb

def unitDir (ξ : Space d) := ‖ξ‖⁻¹ • ξ

lemma unitDir_norm (h : ξ ≠ 0) : ‖unitDir ξ‖ = 1 := by
  rw [unitDir,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (by positivity)]

lemma unitDir_scale (h : ξ ≠ 0) : ‖ξ‖ • unitDir ξ = ξ := by
  rw [unitDir,smul_inv_smul₀ (by positivity)]

end TruthMines.CramerWold
