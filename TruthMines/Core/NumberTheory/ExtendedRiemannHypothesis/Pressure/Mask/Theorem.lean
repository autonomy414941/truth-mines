-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Bose.Proof
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Law

import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.Proof

/-!
# The mask law
-/

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Mask

/-- Lower and upper pressure bounds for masks. -/
public theorem law : Law := @law_of_bose Bose.law

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Mask
