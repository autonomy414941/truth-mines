module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTimeCyclic
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer.ComplexTimeSpecification
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Supported complex time for the actual Wilson transfer

The construction starts with the physical transfer and the observable spectral
measure of an even-periodic Wilson law. The positive integer matrix coefficients
are the original gauge-field integrals. At zero the missing mass is identified,
not silently discarded by setting the formal expression zero-to-the-zero to one.
-/

@[expose] public section

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime

private theorem kernel_nat_pos (n : ℕ) (t : unitInterval) :
    kernel ((n+1:ℕ):ℂ) t = ((t.val^(n+1):ℝ):ℂ) := by
  induction n with
  | zero => simpa using kernel_one t
  | succ n ih =>
    rw [Nat.cast_succ, kernel_add, kernel_one, ih, pow_succ t.val (n+1), Complex.ofReal_mul]

private theorem zero_heat_mass (ν : Measure unitInterval) [IsFiniteMeasure ν] :
    (∫ t, kernel 0 t ∂ν) + ((ν {(0:unitInterval)}).toReal : ℂ) = (ν.real Set.univ : ℂ) := by
  have hzero : kernel 0 = ({(0:unitInterval)}ᶜ : Set unitInterval).indicator (fun _ => (1:ℂ)) := by
    ext t
    by_cases ht : (t:ℝ) = 0
    · have h : t = 0 := Subtype.ext ht
      simp [h, kernel_zero]
    · have h : t ≠ 0 := fun e => ht (congrArg Subtype.val e)
      simp [ht, h, kernel_zero]
  rw [hzero, integral_indicator_const _ (measurableSet_singleton (0:unitInterval)).compl,
    Complex.real_smul, mul_one]
  change (ν.real _ : ℂ) + (ν.real _ : ℂ) = (ν.real Set.univ : ℂ)
  rw [← Complex.ofReal_add, add_comm, measureReal_add_measureReal_compl (measurableSet_singleton _)]

/-- Each actual Wilson observable has holomorphic contraction evolution, real-time unitary
boundary on its exact supported physical sector, and positive integer Wilson coefficients.
A transfer atom at zero gives precisely the stated zero-time discrepancy. -/
theorem wilson_cyclic_complex_time_continuation : WilsonCyclicComplexTimeContinuation := by
  intro N β μ hμ hβ F
  let ν := observableTimeMeasure hμ hβ F
  refine ⟨cyclic_continuation (measureStep hμ).forward.transfer (wilson_transfer_positive hμ hβ)
    (measureStep hμ).forward.norm_transfer_le_one (localQ hμ F), ?_, ?_⟩
  · intro n
    calc
      _ = ∫ t, ((t.val^(n+1):ℝ):ℂ) ∂ν := integral_congr_ae (.of_forall (kernel_nat_pos n))
      _ = ((∫ t, t.val^(n+1) ∂ν : ℝ):ℂ) := integral_ofReal
      _ = _ := wilson_observable_time_moment hμ hβ F (n+1)
  · rw [zero_heat_mass]
    simpa only [pow_zero, integral_const, smul_eq_mul, mul_one, Nat.cast_zero, translate_zero] using
      wilson_observable_time_moment hμ hβ F 0

end TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
