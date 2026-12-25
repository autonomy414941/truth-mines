module

public import TruthMines.Results.PowerTransitiveOperators.Statement
import TruthMines.Results.PowerTransitiveOperators.AlternatingTower
import TruthMines.Results.PowerTransitiveOperators.RankOneSpectrum

/-!
# Proofs for Halmos's All-Powers Invariant Subspace Problem and Tcaciuc's Question 1
-/

open Filter Topology
open scoped ENNReal
open TruthMines.Core.OperatorTheory.CoupledBlocks

namespace TruthMines.Results.PowerTransitiveOperators

public theorem halmos_all_powers_isp_with_arbitrary_decay_l2 :
    Claim.halmos_all_powers_isp_with_arbitrary_decay_l2 := by
  intro φ hφ
  obtain ⟨T, _, _, _, hT1, _, _, hdec, _, _, hlat⟩ := exists_all_powers_transitive_with_decay φ hφ
  exact ⟨T, hT1, hdec, hlat⟩

public theorem exists_rank_one_operator_l2 : Claim.exists_rank_one_operator_l2 := by
  let e₀ : ℓ2 := lp.single 2 0 (1 : ℂ)
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 : (e₀ : ℕ → ℂ) 0 = 0 := by rw [h]; rfl
    simp [e₀] at h0
  refine ⟨rankOneOp e₀ e₀, ?_⟩
  exact (isRankOne_iff_exists_rankOneOp (rankOneOp e₀ e₀)).mpr ⟨e₀, e₀, he₀, he₀, rfl⟩

public theorem all_powers_tcaciuc_counterexample_l2 : Claim.all_powers_tcaciuc_counterexample_l2 := by
  let φ : ℕ → ℝ := fun k => (((k : ℝ) + 1) ^ 2)⁻¹
  have hφ : ∀ k : ℕ, 0 < φ k := fun k => by dsimp only [φ]; positivity
  obtain ⟨T, hT1, hdec, hlat⟩ := halmos_all_powers_isp_with_arbitrary_decay_l2 φ hφ
  refine ⟨T, hT1, hdec, fun m hm => ?_⟩
  obtain ⟨hsq, hlim⟩ := isSuperQuasinilpotent_pow_of_inv_sq_decay T hdec hm
  obtain ⟨hspec0, hrad0⟩ :=
    spectrum_and_spectralRadius_of_superQuasinilpotent ℓ2_not_finiteDimensional hsq
  refine ⟨hlat m hm, hsq, hlim, hspec0, hrad0, fun F hF => ?_⟩
  obtain ⟨heig_inf, hrad_pos, hK⟩ :=
    infinite_nonZeroPointSpectrum_of_superQuasinilpotent_transitive
      ℓ2_not_finiteDimensional hsq (hlat m hm) hF
  refine ⟨fun α hα => ?_, hK⟩
  have heig := heig_inf α hα
  exact ⟨heig, heig.mono (nonZeroPointSpectrum_subset_spectrum_diff_zero (T ^ m + α • F)),
    hrad_pos α hα⟩

public theorem exists_separable_hilbert_all_powers_tcaciuc :
    Claim.exists_separable_hilbert_all_powers_tcaciuc := by
  obtain ⟨T, hT1, _, hmain⟩ := all_powers_tcaciuc_counterexample_l2
  refine ⟨ℓ2, inferInstance, inferInstance, inferInstance, ℓ2_separable, ℓ2_not_finiteDimensional,
    T, hT1, fun m hm => ?_⟩
  obtain ⟨hlat, _, _, hspec0, hrad0, hpert⟩ := hmain m hm
  refine ⟨hlat, hspec0, hrad0, fun F hF α hα => ?_⟩
  obtain ⟨heig, _, hrad⟩ := (hpert F hF).1 α hα
  exact ⟨heig, hrad⟩

public theorem not_tcaciuc_question_one_l2 : Claim.not_tcaciuc_question_one_l2 := by
  intro hConj
  obtain ⟨T, _, _, hmain⟩ := all_powers_tcaciuc_counterexample_l2
  obtain ⟨_, _, _, hspec0, _, hpert⟩ := hmain 1 le_rfl
  rw [pow_one] at hspec0 hpert
  obtain ⟨F, hF, hQF⟩ := hConj T hspec0
  obtain ⟨_, hspec_inf, hpos⟩ := (hpert F hF).1 1 one_ne_zero
  rw [one_smul] at hspec_inf hpos
  rcases hQF with hsp | hrad
  · rw [hsp, sdiff_self] at hspec_inf
    exact hspec_inf Set.finite_empty
  · exact hpos.ne' hrad

end TruthMines.Results.PowerTransitiveOperators
