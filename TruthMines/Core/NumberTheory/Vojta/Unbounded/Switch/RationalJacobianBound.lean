-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Include the joint radical deduction from LinearForms.Bounds.
module

public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.AsymptoticBounds
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.JointRadicalBound
import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.SeparatedJacobianBound
import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.SwitchPrinciple
import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.ElementaryInterpolation
import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.MonicInterpolation
import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.GeneratedJacobianBound
import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination
import TruthMines.Core.NumberTheory.Vojta.Unbounded.Switch.RationalCharts

/-!
# Rational Jacobian bound from the joint radical estimate

Interpolation for elementary and monic coordinate changes extends the
separated bound to generated charts. Valuative domination then gives the
estimate on arbitrary rational charts.
-/

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded
open Switch

public theorem LinearForms.jointRadicalBound : LinearForms.JointRadicalBound :=
  LinearForms.JointRadicalBound.of_forms LinearForms.uniformFormsBound

private theorem has_interpolation (s : Stage) : s.HasInterpolation := by
  intro ι _ _ x z d n hx hm
  by_cases h : n = 1
  · subst n
    exact interpolation_one hx hm
  · cases hm with
    | monic i p monic deg coeff => exact interpolation_monic i p monic deg coeff
    | _ => exact (h rfl).elim

/-- The joint radical estimate implies the Jacobian bound on rational targets. -/
public theorem rationalJacobianBound_of_jointRadical (hj : LinearForms.JointRadicalBound) :
    RationalJacobianBound :=
  rationalJacobianBound_of_generated valuativeDomination fun s hc =>
    Stage.generatedJacobianBound (separatedJacobianBound hj s hc) (s.canSwitch hc) (has_interpolation s)

end TruthMines.Core.NumberTheory.Vojta.Unbounded
