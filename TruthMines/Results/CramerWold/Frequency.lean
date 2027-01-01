module

public import TruthMines.Results.CramerWold.Statement
public import TruthMines.Results.CramerWold.Energy
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Analysis.Fourier.Convolution

/-!
# Pairing the rotated characteristic function with a Fourier transform
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

variable {d : ℕ} (μ ν : Measure (Space d))

lemma defect_nonneg (ξ : Space d) : 0 ≤ defect μ ν ξ :=
  div_nonneg (norm_nonneg _) (freq_nonneg _)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

@[fun_prop] lemma phase_measurable : Measurable (phase μ) :=
  stronglyMeasurable_charFun.measurable.comp (by fun_prop)

@[fun_prop] lemma defect_measurable : Measurable (defect μ ν) := by
  unfold defect freq
  fun_prop

lemma defect_mul (ξ : Space d) :
    freq ξ * defect μ ν ξ = ‖phase μ ξ - phase ν ξ‖ := by
  by_cases h : ξ = 0
  · simp [h,phase,freq]
  exact mul_div_cancel₀ _ (show freq ξ ≠ 0 by unfold freq; positivity)

variable (g : Orth d) {f : Space d → ℂ}

lemma phase_int (h : Integrable f) :
    Integrable (fun ξ => phase μ (turn g ξ) * f ξ) :=
  h.bdd_mul ((phase_measurable μ).comp (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun _ => norm_charFun_le_one _)

lemma phase_pairing (hc : Continuous f) (hi : Integrable f)
    (ht : Integrable (𝓕 f)) :
    (∫ x, f (back g x) ∂μ) = ∫ ξ, phase μ (turn g ξ) * 𝓕 f ξ := by
  let F (x ξ : Space d) := Complex.exp (↑(2 * π * ⟪ξ,back g x⟫) * Complex.I) * 𝓕 f ξ
  have hh : Integrable (Function.uncurry F) (μ.prod volume) := by
    refine (ht.norm.comp_snd μ).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact ((show Continuous (fun z : Space d × Space d =>
        Complex.exp (↑(2 * π * ⟪z.2,back g z.1⟫) * Complex.I)) by fun_prop).aestronglyMeasurable).mul
          (ht.comp_snd μ).aestronglyMeasurable
    simp only [Function.uncurry,F,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,le_refl]
  calc
    _ = ∫ x, ∫ ξ, F x ξ ∂volume ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      exact (congrFun (hc.fourierInv_fourier_eq hi ht) (back g x)).symm.trans (Real.fourierInv_eq' ..)
    _ = _ := by
      rw [integral_integral_swap hh]
      refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
      dsimp only
      rw [phase,charFun_apply,← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have he := (back g).inner_map_map (turn g ξ) x
      rw [back_turn,real_inner_comm x (turn g ξ)] at he
      simp only [F,real_inner_smul_right,he]

end TruthMines.CramerWold
