/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.CompactKernelDerivative
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Differentiation of a compact Boltzmann integral

On a compact configuration space with finite reference measure, continuity
of the observable and potential gives a uniform local integrable bound for
the coupling derivative. Both the shifted and unshifted Wilson weights use
this one compact domination argument.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Probability.StatMech

open _root_.MeasureTheory Filter Set
open scoped Topology

/-- Differentiate a compact Boltzmann integral with a continuous potential. -/
theorem hasDerivAt_compact_exp_integral {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {F A : X → ℝ}
    (hF : Continuous F) (hA : Continuous A) (β : ℝ) :
    HasDerivAt (fun b : ℝ => ∫ x, F x * Real.exp (b * A x) ∂μ)
      (∫ x, (F x * A x) * Real.exp (β * A x) ∂μ) β := by
  have hFin : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := TruthMines.Core.MeasureTheory.integral_weightedKernel_hasDerivAt
    hFin
    (fun p : ℝ × X => Real.exp (p.1 * A p.2))
    (fun p : ℝ × X => A p.2 * Real.exp (p.1 * A p.2))
    (Real.continuous_exp.comp (continuous_fst.mul (hA.comp continuous_snd)))
    ((hA.comp continuous_snd).mul
      (Real.continuous_exp.comp (continuous_fst.mul (hA.comp continuous_snd))))
    (fun t x => by
      have hlin : HasDerivAt (fun s : ℝ => s * A x) (A x) t := by
        simpa using (hasDerivAt_id t).mul_const (A x)
      simpa only [mul_comm] using hlin.exp) β
  simpa only [mul_assoc] using h

end TruthMines.Core.Probability.StatMech
