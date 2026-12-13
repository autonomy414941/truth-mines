-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Theorem
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Law
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Law

import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Paired
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Proof
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Exchange.Envelope

/-!
# The phase and envelope laws

Unconditional proofs. The laws are classes so that applications can take
them as parameters instead of importing all the proofs at once.
-/

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LocalData

/-- Phase reduction along tag certificates. -/
public theorem phaseLaw : PhaseLaw :=
  @phaseLaw_of_paired Mask.law (@pairedLaw Mask.law)

/-- Asymptotic thermal-cold comparison via tag covers. -/
public theorem envelope : EnvelopeLaw :=
  @envelopeLaw Mask.law phaseLaw

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LocalData
