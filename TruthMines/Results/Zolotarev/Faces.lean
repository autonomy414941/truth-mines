module

public import TruthMines.Results.Zolotarev.ScalarBands

/-!
# Mass on the first face of a stack
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Plates

open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {d : ℕ} [NeZero d] {R h : ℝ} {f : Space d → ℝ}

lemma face (hh : 0 < h) (hr : h ≤ R) (k : ℕ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hu : ∀ x, ‖x‖ ≤ extent k * R → coord x = R → 1 ≤ f x) :
    1 / (2:ℝ)^k ≤ ∫ x, f x ∂strata d R h k true := by
  have hR := hh.trans_le hr
  induction k generalizing f with
  | zero =>
    simp only [strata,start,↓reduceIte,integral_dirac,pow_zero,div_one]
    exact hu _ (by rw [norm_axis,abs_of_pos hR]; simp [extent]; linarith) (coord_axis _)
  | succ k ih =>
    have h₁ := band_inside d R h k true
    have h₂ := band_inside d R h k false
    have hi : Integrable (fun z => ∫ x, f (x + along d 0 + lateral R z)
        ∂strata d R h k true) (jitter d) :=
      (show Integrable (fun z : Space d × Space d => f (z.2 + along d 0 + lateral R z.1))
        ((jitter d).prod (strata d R h k true)) from
        ((inside_cloud h₁ R 0).int hf).comp_aemeasurable (by fun_prop)).integral_prod_left
    rw [strata,Bool.not_true,half_integral_of_integrable ((inside_cloud h₁ R 0).int hf)
      ((inside_cloud h₂ R h).int hf),cloud_integral h₁ R 0 hf,pow_succ,← div_div]
    refine div_le_div_of_nonneg_right (le_add_of_le_of_nonneg ?_
      (integral_nonneg hn)) (by norm_num)
    have he : 1 / (2:ℝ)^k = ∫ _ : Space d, 1 / (2:ℝ)^k ∂jitter d := by simp
    rw [he]
    refine integral_mono_ae (integrable_const _) hi ?_
    filter_upwards [noise_norm d] with z hz
    refine ih (by fun_prop) (fun _ => hn _) ?_
    intro x hx hc
    apply hu
    · have h₃ := norm_lateral (R := R) hz
      rw [abs_of_pos hR] at h₃
      have h₄ : along d 0 = 0 := by simp [along]
      rw [h₄,add_zero]
      refine (norm_add_le ..).trans ?_
      simp only [extent,Nat.cast_succ] at hx ⊢
      linarith
    simp [coord_add,hc]

end Plates

end TruthMines.Zolotarev
