/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Same-tuple reflection Cauchy--Schwarz

The outer finite sum over neutral minor tuples is not squared and
expanded into different tuples. The positive scalar weights are
inserted into an actual Hilbert direct sum of the Fourier-side
functions. Its single inner product proves both positivity and
Cauchy--Schwarz.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω)

/-- Outer weighted sum of the half amplitudes, retaining the same
tuple in both factors of every integral. -/
def neutralWeightedPairing (w : ι → ℝ) (F G : ι → Ω → ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * ∫ k, F i k * star (G i k) ∂μ

private def weightedHalfVector (w : ι → ℝ) (F : ι → Ω → ℂ)
    (hF : ∀ i, MemLp (F i) 2 μ) : PiLp 2 (fun _ : ι ↦ Lp ℂ 2 μ) :=
  WithLp.toLp 2 fun i ↦ ((Real.sqrt (w i) : ℝ) : ℂ) • (hF i).toLp (F i)

private theorem neutralWeightedPairing_inner (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (F G : ι → Ω → ℂ) (hF : ∀ i, MemLp (F i) 2 μ) (hG : ∀ i, MemLp (G i) 2 μ) :
    ⟪weightedHalfVector μ w G hG, weightedHalfVector μ w F hF⟫_ℂ =
      neutralWeightedPairing μ w F G := by
  rw [PiLp.inner_apply]
  unfold neutralWeightedPairing
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪((Real.sqrt (w i) : ℝ) : ℂ) • (hG i).toLp (G i),
    ((Real.sqrt (w i) : ℝ) : ℂ) • (hF i).toLp (F i)⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hs : ((Real.sqrt (w i) : ℝ) : ℂ) * ((Real.sqrt (w i) : ℝ) : ℂ) =
      (w i : ℂ) := by exact_mod_cast Real.mul_self_sqrt (hw i)
  rw [← mul_assoc, hs]
  congr 1
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hF i).coeFn_toLp, (hG i).coeFn_toLp] with k hf hg
  rw [hf,hg,RCLike.inner_apply]
  rfl

/-- Genuine reflection positivity for each neutral tuple retained
separately, with its nonnegative scalar weight. -/
theorem neutralWeightedPairing_self_nonneg (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (F : ι → Ω → ℂ) (hF : ∀ i, MemLp (F i) 2 μ) :
    0 ≤ (neutralWeightedPairing μ w F F).re ∧ (neutralWeightedPairing μ w F F).im = 0 := by
  rw [← neutralWeightedPairing_inner μ w hw F F hF hF, inner_self_eq_norm_sq_to_K]
  change 0 ≤ (((‖weightedHalfVector μ w F hF‖ : ℝ) : ℂ)^2).re ∧
    (((‖weightedHalfVector μ w F hF‖ : ℝ) : ℂ)^2).im = 0
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sq_nonneg _,rfl⟩

/-- Reflection Cauchy--Schwarz for the genuine retained-tuple
Fourier-side expression. -/
theorem neutralWeightedPairing_cauchySchwarz (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (F G : ι → Ω → ℂ) (hF : ∀ i, MemLp (F i) 2 μ) (hG : ∀ i, MemLp (G i) 2 μ) :
    ‖neutralWeightedPairing μ w F G‖ ^ 2 ≤
      (neutralWeightedPairing μ w F F).re * (neutralWeightedPairing μ w G G).re := by
  rw [← neutralWeightedPairing_inner μ w hw F G hF hG,
    ← neutralWeightedPairing_inner μ w hw F F hF hF,
    ← neutralWeightedPairing_inner μ w hw G G hG hG,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  change _ ≤ (((‖weightedHalfVector μ w F hF‖ : ℝ) : ℂ)^2).re *
    (((‖weightedHalfVector μ w G hG‖ : ℝ) : ℂ)^2).re
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re]
  calc
    _ ≤ (‖weightedHalfVector μ w G hG‖ * ‖weightedHalfVector μ w F hF‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ = _ := by ring

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
