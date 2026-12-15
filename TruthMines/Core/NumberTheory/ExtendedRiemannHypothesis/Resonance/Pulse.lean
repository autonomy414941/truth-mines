-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.

module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Integration.Digits
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Construct.Pulse
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Low
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate.Probe
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Transfer
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.Proof
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance.Seed.Localize
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Fan.Theorem
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Main
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Reflection.Probes.Main
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Read.CostBounds
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem

/-!
# Pulse theorem

Put the ingredients together. The integer circuit construction, the
propagation/tangent/secant price lower bound, and their integration
give low digits and high seeds. We include one more geometric split
on the seeds to facilitate upgrading them to full digits downstream.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Reflection.Mirror

/-- Pulse theorem (low digits and high seeds). -/
theorem pulse : PulseTheorem := by
  intro K _ _ Q hq sa H J
  have reads : FiniteRead := finiteRead
  have masks : Mask.Law := Mask.law
  have hc : Construction := construct Fan.splitting
  have hs : PulseSaturation :=
    pulseSaturation probePropagation depthTransfer Probes.rulebook
  obtain ⟨low, high⟩ := digits mirrorBound hc lowPropagation hs Q hq sa H J
  exact ⟨low, high.toCanSeed Fan.splitting⟩

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Resonance
