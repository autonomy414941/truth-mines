-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.Statement

/-!
# Identical $m = 2$ Intermediate Zeta-Pole Cancellation Across All Three Real Cartan Signatures

Proves `combinedIntermediatePole4 f_inf p k 2 α = 0` for every prime `p`, degree `k`, balance
parameter `α ∈ (0, 1)`, and `f_inf` satisfying swallowtail discriminant-moment integrability on
`Re(w) > -3/4`. At `z₂ = -1/2` and `u₂ = +1/2`, `1 - u₂ = u₂ = 1/2` makes the archimedean Yun
Gamma ratio `Γ_{Yun, r₂}(1/2) / Γ_{Yun, r₂}(1 - 1/2) = 1` simultaneously on all three real
quartic signatures `r₂ ∈ {0, 1, 2}` (`T_{4, 0}, T_{2, 1}, T_{0, 2}`), reassembling the signature-split
moments into `archDiscMomentTotal4 f_inf (-α / 2)` and canceling against oddness
`gaussianMellinTilde (-1/2) = -gaussianMellinTilde (1/2)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.GL4BeyondEndoscopy

open MeasureTheory
open scoped BigOperators Classical

lemma quarticRealSignatureR2_mem_range3 (b : Fin 3 → ℝ) (ε : ℝ) :
    quarticRealSignatureR2 b ε ∈ Finset.range 3 := by
  unfold quarticRealSignatureR2
  split_ifs <;> decide

lemma quarticYunGamma_half_ne_zero (r₂ : ℕ) :
    quarticYunGamma r₂ ((1 : ℂ) / 2) ≠ 0 := by
  unfold quarticYunGamma
  refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)

lemma gaussianMellinTilde_neg (z : ℂ) :
    gaussianMellinTilde (-z) = -gaussianMellinTilde z := by
  unfold gaussianMellinTilde
  rw [neg_sq, div_neg]

lemma archDiscMomentBySig4_sum_eq_total (f_inf : RealGL4 → ℂ) (w : ℂ)
    (hInt : ∀ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
      ∀ r₂ ∈ Finset.range 3,
        Integrable (fun b : Fin 3 → ℝ =>
          if quarticRealSignatureR2 b ε = r₂ ∧ quarticDiscPoly b ε ≠ 0 then
            archNormalizedOrbital4 f_inf ε b * (((|quarticDiscPoly b ε| : ℝ) : ℂ) ^ w)
          else 0) volume) :
    (∑ r₂ ∈ Finset.range 3,
      ∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
        archDiscMomentBySig4 f_inf ε r₂ w) = archDiscMomentTotal4 f_inf w := by
  rw [Finset.sum_comm]
  unfold archDiscMomentTotal4 archDiscMomentBySig4
  refine Finset.sum_congr rfl fun ε hε => ?_
  rw [← integral_finsetSum (Finset.range 3) (fun r₂ hr₂ => hInt ε hε r₂ hr₂)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  dsimp only []
  by_cases hD : quarticDiscPoly b ε ≠ 0
  · rw [ite_eq_left hD, Finset.sum_eq_single (quarticRealSignatureR2 b ε)]
    · simp [hD]
    · intro r₂ _ hr₂
      exact ite_eq_right fun h => hr₂ h.1.symm
    · intro hmem
      exact absurd (quarticRealSignatureR2_mem_range3 b ε) hmem
  · rw [ite_eq_right hD]
    exact Finset.sum_eq_zero fun r₂ _ => ite_eq_right fun h => hD h.2

/-- Exact rank-4 intermediate zeta-pole cancellation `𝒞_{2, α}^{(4)}(f^{p, k}) = 0`. -/
theorem combinedIntermediatePole4_two_eq_zero
    (f_inf : RealGL4 → ℂ) (p k : ℕ) (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hInt : ∀ (w : ℂ), -(3 : ℝ) / 4 < w.re →
      ∀ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
        ∀ r₂ ∈ Finset.range 3,
          Integrable (fun b : Fin 3 → ℝ =>
            if quarticRealSignatureR2 b ε = r₂ ∧ quarticDiscPoly b ε ≠ 0 then
              archNormalizedOrbital4 f_inf ε b * (((|quarticDiscPoly b ε| : ℝ) : ℂ) ^ w)
            else 0) volume) :
    combinedIntermediatePole4 f_inf p k 2 α = 0 := by
  dsimp only [combinedIntermediatePole4, primaryPoleResidue4, dualPoleResidue4]
  have hz₂ : (-(((2 - 1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ))) = -((1 : ℂ) / 2) := by norm_num
  have hu₂ : ((1 : ℂ) / ((2 : ℕ) : ℂ)) = (1 : ℂ) / 2 := by norm_num
  rw [hz₂, hu₂]
  have h1sub : (1 : ℂ) - (1 : ℂ) / 2 = (1 : ℂ) / 2 := by norm_num
  have hGamma : ∀ r₂ ∈ Finset.range 3,
      quarticYunGamma r₂ ((1 : ℂ) / 2) / quarticYunGamma r₂ ((1 : ℂ) - (1 : ℂ) / 2) = 1 := by
    intro r₂ _
    rw [h1sub]
    exact div_self (quarticYunGamma_half_ne_zero r₂)
  have hw_eq : (-((1 : ℂ) / 2) + ((1 - α : ℝ) : ℂ) * ((1 : ℂ) / 2)) =
      (α : ℂ) * (-((1 : ℂ) / 2)) := by
    push_cast; ring
  have hw_re : -(3 : ℝ) / 4 < ((α : ℂ) * (-((1 : ℂ) / 2))).re := by
    have hre : ((α : ℂ) * (-((1 : ℂ) / 2))).re = -α / 2 := by
      simp [Complex.mul_re]
      ring
    rw [hre]
    linarith
  have hp_eq : ((((3 : ℝ) / 2 * (k : ℝ) : ℝ) : ℂ) +
      ((3 * (k : ℝ) * α : ℝ) : ℂ) * (-((1 : ℂ) / 2))) =
      (((3 * (k : ℝ) * (1 - α) : ℝ) : ℂ) * ((1 : ℂ) / 2)) := by
    push_cast; ring
  have hsum :
      (∑ r₂ ∈ Finset.range 3,
        (quarticYunGamma r₂ ((1 : ℂ) / 2) / quarticYunGamma r₂ ((1 : ℂ) - (1 : ℂ) / 2)) *
          (∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
            archDiscMomentBySig4 f_inf ε r₂
              (-((1 : ℂ) / 2) + ((1 - α : ℝ) : ℂ) * ((1 : ℂ) / 2)))) =
        archDiscMomentTotal4 f_inf ((α : ℂ) * (-((1 : ℂ) / 2))) := by
    calc
      _ = ∑ r₂ ∈ Finset.range 3,
            ∑ ε ∈ ({(1 : ℝ), (-1 : ℝ)} : Finset ℝ),
              archDiscMomentBySig4 f_inf ε r₂ ((α : ℂ) * (-((1 : ℂ) / 2))) := by
            refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
            rw [hGamma r₂ hr₂, one_mul, hw_eq]
      _ = archDiscMomentTotal4 f_inf ((α : ℂ) * (-((1 : ℂ) / 2))) :=
            archDiscMomentBySig4_sum_eq_total f_inf _ (hInt _ hw_re)
  rw [hsum, hp_eq, gaussianMellinTilde_neg ((1 : ℂ) / 2)]
  ring

end TruthMines.Results.GL4BeyondEndoscopy
