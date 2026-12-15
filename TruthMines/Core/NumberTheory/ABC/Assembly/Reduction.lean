-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
module

public import TruthMines.Core.NumberTheory.ABC.Assembly.Assemble
import TruthMines.Core.NumberTheory.ABC.Assembly.NetworkProof
import TruthMines.Core.NumberTheory.ABC.Polar
import TruthMines.Core.NumberTheory.ABC.Decoder.Main
import TruthMines.Core.NumberTheory.ABC.Transport.BoxMain
import TruthMines.Core.NumberTheory.ABC.Transport.ExpansionMain

/-!
# Conclusion of §8

Assembly is unconditional (`assembly`). Incompatibility of transport and
saving therefore implies the finite obstruction (`reduction`).
-/

public section

namespace TruthMines.Core.NumberTheory.ABC.Assembly

open Transport

/-- Assembly: forbidden probes give transport data. -/
theorem assembly : Spec :=
  assemble Polar.signs Polar.polar Decoder.decoder boxTheorems
    (networksExist boxTheorems Expansion.proved)

/-- Reduce the finite obstruction to price-theoretic incompatibility. -/
theorem reduction : Cost.NoTransport → FiniteObstruction :=
  obstruct assembly

end TruthMines.Core.NumberTheory.ABC.Assembly
