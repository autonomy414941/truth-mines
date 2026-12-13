-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.MatchedScales
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Existence
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.Central.Transport
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Existence
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Obstruction
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Exclusion

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

public theorem listObstruction : ListObstruction :=
  combine Encoding.constantJetBound Central.shiftBound
    HorizontalPacket.robustPacketExistence TransportPrice.noTransport

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
