/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.PhysicalHarmonicBoxNormalization
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Exact mass of the literal harmonic box

The normalized product of the physical intervals is just the
restriction of the original harmonic Lebesgue measure divided by
its strictly positive finite box mass.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset MeasureTheory Set
open scoped ENNReal
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {ι : Type*} [Fintype ι]

theorem normalizedBox_mass (T : ι→ℝ) (hT : ∀ i, 0<T i) :
    (volume : Measure (ι→ℝ)).restrict (Set.pi Set.univ (fun i ↦ Ico 0 (T i))) =
      volume (Set.pi Set.univ (fun i ↦ Ico 0 (T i))) •
        Measure.pi (fun i ↦ normalizedInterval (T i)) := by
  rw [volume_pi,Measure.restrict_pi_pi,Measure.pi_pi]
  simp only [Real.volume_Ico,sub_zero]
  have (i : ι) : IsProbabilityMeasure (normalizedInterval (T i)) := normalizedInterval_probability _ (hT i)
  have hμ (i : ι) : (volume : Measure ℝ).restrict (Ico 0 (T i)) =
      ENNReal.ofReal (T i) • normalizedInterval (T i) := by
    unfold normalizedInterval
    rw [smul_smul,← ENNReal.ofReal_mul (hT i).le,mul_inv_cancel₀ (hT i).ne',ENNReal.ofReal_one,one_smul]
  have h := Measure.pi_eq (μ := fun i ↦ (volume : Measure ℝ).restrict (Ico 0 (T i)))
    (μ' := (∏ i, ENNReal.ofReal (T i)) • Measure.pi (fun i ↦ normalizedInterval (T i)))
  apply h
  intro s hs
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp_rw [hμ,Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
