module

public import TruthMines.Results.HybridDensity.Absorption
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Closing the density estimate for arbitrary finite samples -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (smoothingConstant smoothingConstant_nonneg)

open Filter
open scoped Topology

variable {d k : ℕ} {F : Family d} {S : Finset Mark}
variable {σ₀ T ε η σ A R C : ℝ}

private theorem detector_polynomial (hp : Margins d η σ₀ ε) (h : Sample F S T σ)
    (hσ : σ₀ ≤ σ) (hJ : T ^ densityExp d σ ε ≤ (S.card : ℝ)) (hc : bandCriterion F k η C) :
    bandSum S abscissa 0 (remainderCoeff F.a F.b (T ^ (η / 16))) k (T ^ (η / 16))
      (T ^ lengthExp d η) ≤ C * S.card * T ^ (-saving η) := by
  have ht : 1 ≤ T := by linarith [h.height]
  obtain ⟨hx, hxy⟩ := hp.cutoff_lengths ht
  exact hc S T σ h (hp.gap.trans hσ) _ σ _ _ _ _ _ (hp.gap.trans hσ) h.strip
    hx hxy (by positivity) (.inr rfl) (Margins.small_band_line ht) (hp.small_band_residue ht hσ hJ)

theorem Sample.density (h : Sample F S T σ) (hf : F.Admissible) (hp : Margins d η σ₀ ε)
    (hσ : σ₀ ≤ σ) (hg : hasGrowth F A) (hA : 1 ≤ A)
    (hr : reflects F R (3 / 4)) (hR : 1 ≤ R) (hc : bandCriterion F k η C) (hC : 1 ≤ C)
    (hk : 3 * d + 5 ≤ k)
    (hy : 2 * (k : ℝ) ≤ T ^ lengthExp d η)
    (hT : smoothingConstant k (3 / 4) * R * T ^ (-saving η) ≤ 1 / 2)
    (hT' : (C + smoothingConstant k (3 / 4) * R * (2 * C) * weightTwo F.b) * T ^ (-saving η) < 1 / 2) :
    (S.card : ℝ) ≤ T ^ densityExp d σ ε := by
  by_contra! hJ
  have ht : 1 ≤ T := by linarith [h.height]
  have hj : 0 < (S.card : ℝ) := lt_trans (by positivity) hJ
  have hm := h.absorbed hf hp hσ hJ.le hg hA hr hR hc hC hk hT
  obtain ⟨hx, hxy⟩ := hp.cutoff_lengths ht
  have hu := h.detect hf hg hA hr hR hm (by norm_num) hp.alpha_lower hp.alpha_upper
    (hp.alpha_lower.trans (hp.gap.trans hσ)) hk hx hxy hy
  let D := smoothingConstant k (3 / 4) * R * (2 * C) * weightTwo F.b
  have hd : 0 ≤ D := by
    have := smoothingConstant_nonneg k (by norm_num : (1:ℝ)/2 < 3/4)
    have := weightTwo_nonneg F.b
    unfold D
    positivity
  have h1 := detector_polynomial hp h hσ hJ.le hc
  have h2 := mul_le_mul_of_nonneg_left (hp.detector_contraction ht σ)
    (show 0 ≤ D * (S.card : ℝ) by positivity)
  have h3 : (S.card : ℝ) / 2 ≤ (C + D) * T ^ (-saving η) * S.card := by
    refine (hu.trans (add_le_add h1 le_rfl)).trans ?_
    rw [add_mul, add_mul, mul_right_comm C]
    apply add_le_add le_rfl
    rw [mul_right_comm D]
    refine le_trans ?_ h2
    unfold D
    exact le_of_eq (by ring)
  have h4 := mul_lt_mul_of_pos_right hT' hj
  change (C + D) * T ^ (-saving η) * (S.card : ℝ) < 1 / 2 * S.card at h4
  linarith

/-- For every fixed margin off 3/4 and every exponent loss, a single
threshold works for the entire family and for every real part. -/
theorem eventually_density (hd : 1 ≤ d) (hf : F.Admissible) (h₀ : 3 / 4 < σ₀)
    (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, σ₀ ≤ σ → ∀ S : Finset Mark,
      Sample F S T σ → (S.card : ℝ) ≤ T ^ densityExp d σ ε := by
  obtain ⟨η, hp⟩ := choose_margins hd h₀ hε
  let k := 3 * d + 5
  obtain ⟨A, hA, hg, _⟩ := hf.strip_bound
  obtain ⟨R, hR, hr⟩ := hf.reflection_bound (by norm_num : (1:ℝ)/2 < 3/4) le_rfl
  obtain ⟨C, hC, hc⟩ := band_criterion hf hp (by unfold k; omega : 5 ≤ k)
  have hpow := tendsto_rpow_atTop (by linarith [hp.length_lower] : 0 < lengthExp d η)
  have hdec := tendsto_rpow_neg_atTop (saving_pos hp.pos)
  have hsmall (a : ℝ) : ∀ᶠ t : ℝ in atTop, a * t ^ (-saving η) < 1 / 2 := by
    have h : Tendsto (fun t : ℝ => a * t ^ (-saving η)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hdec.const_mul a
    exact h.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hpow.eventually (eventually_ge_atTop (2 * (k : ℝ))),
    hsmall (smoothingConstant k (3 / 4) * R),
    hsmall (C + smoothingConstant k (3 / 4) * R * (2 * C) * weightTwo F.b)] with T hy ht ht'
  exact fun σ hσ S h => h.density hf hp hσ hg hA hr hR hc hC le_rfl hy ht.le ht'

end TruthMines.Results.HybridDensity
